"""Copy the proofs repository's issues, pull requests, reviews, comments, releases, labels, and milestones from GitHub into a checkout of the archive repository, as JSON files that git can diff.

Run hourly by .github/workflows/archive.yml. Each run asks GitHub only for what changed since the last run (the issues API's `since`, which covers pull requests too), rewrites those items' files, and downloads release assets it does not have yet. The archive's git history then records every change.

Layout of the archive:
  repo.json, labels.json, milestones.json
  issues/<n>.json      the issue and its comments
  pulls/<n>.json       the pull request, its comments, review comments, reviews, commits, and changed files with their patches
  releases/<tag>/release.json, releases/<tag>/<asset>
  state.json           where the next run starts: when the last complete run started, or the last item an interrupted run copied

Environment: GITHUB_REPOSITORY (owner/name), GITHUB_TOKEN. Usage: python3 .github/archive.py <archive checkout>
"""

import datetime
import json
import os
import re
import sys
import urllib.parse
import urllib.request
from pathlib import Path

API = "https://api.github.com"
REPO = os.environ["GITHUB_REPOSITORY"]
TOKEN = os.environ["GITHUB_TOKEN"]
MAX_ASSET_BYTES = 200 * 1024 * 1024


def request(url: str, accept: str = "application/vnd.github+json"):
    req = urllib.request.Request(url, headers={"authorization": f"Bearer {TOKEN}", "accept": accept, "x-github-api-version": "2022-11-28", "user-agent": "repository-archive/1.0"})
    return urllib.request.urlopen(req, timeout=120)


def pages(path: str, params: dict | None = None):
    url = f"{API}{path}?{urllib.parse.urlencode({'per_page': 100, **(params or {})})}"
    while url:
        with request(url) as res:
            yield from json.load(res)
            links = res.headers.get("link") or ""
        m = re.search(r'<([^>]+)>;\s*rel="next"', links)
        url = m.group(1) if m else None


def get(path: str):
    with request(f"{API}{path}") as res:
        return json.load(res)


def write(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def main() -> None:
    out = Path(sys.argv[1])
    state_file = out / "state.json"
    state = json.loads(state_file.read_text()) if state_file.exists() else {}
    started = datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")
    base = f"/repos/{REPO}"

    write(out / "repo.json", get(base))
    write(out / "labels.json", list(pages(f"{base}/labels")))
    write(out / "milestones.json", list(pages(f"{base}/milestones", {"state": "all"})))

    params = {"state": "all", "sort": "updated", "direction": "asc"}
    if state.get("since"):
        params["since"] = state["since"]
    changed = 0
    for item in pages(f"{base}/issues", params):
        n = item["number"]
        comments = list(pages(f"{base}/issues/{n}/comments"))
        if "pull_request" in item:
            pull = get(f"{base}/pulls/{n}")
            write(out / "pulls" / f"{n}.json", {
                "pull": pull,
                "comments": comments,
                "review_comments": list(pages(f"{base}/pulls/{n}/comments")),
                "reviews": list(pages(f"{base}/pulls/{n}/reviews")),
                "commits": list(pages(f"{base}/pulls/{n}/commits")),
                "files": list(pages(f"{base}/pulls/{n}/files")),
            })
        else:
            write(out / "issues" / f"{n}.json", {"issue": item, "comments": comments})
        changed += 1
        # Items arrive oldest change first, so a run that stops here resumes from this item's time.
        write(state_file, {"since": item["updated_at"], "complete": False})

    for release in pages(f"{base}/releases"):
        folder = out / "releases" / re.sub(r"[^A-Za-z0-9._-]+", "_", release["tag_name"] or str(release["id"]))
        write(folder / "release.json", release)
        for asset in release.get("assets", []):
            target = folder / re.sub(r"[^A-Za-z0-9._-]+", "_", asset["name"])
            if target.exists() and target.stat().st_size == asset["size"]:
                continue
            if asset["size"] > MAX_ASSET_BYTES:
                print(f"archive: skipped {asset['name']} ({asset['size']} bytes), over the size limit")
                continue
            with request(asset["url"], accept="application/octet-stream") as res:
                target.write_bytes(res.read())

    write(state_file, {"since": started, "complete": True})
    print(f"archive: {changed} issues and pull requests changed since {state.get('since') or 'the beginning'}")


if __name__ == "__main__":
    main()
