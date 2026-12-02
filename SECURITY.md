# Security

The checker's whole purpose is that a false proof is never accepted. A way around it is the most serious problem this repository can have.

## Report privately

Report through GitHub's private vulnerability reporting: the **Security** tab of this repository, then **Report a vulnerability**. Do not open a public issue or pull request for:

- A way to get a proof accepted that Lean's kernel does not actually check, or that proves another statement than the one posted.
- A way to run code in the `check` workflow, to read its environment, or to forge or alter a verdict.
- A way to forge entries in the proof log or to make it accept a checkpoint its key did not sign.

Include what you did, what was accepted, and how to reproduce it. A report is acknowledged within a few days. A finding that holds is fixed before it is made public, and credited to you unless you ask otherwise.

## Out of scope

Bugs in Lean, Mathlib, or formal-conjectures themselves belong to those projects; tell us too if one lets a false proof through here.
