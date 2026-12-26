# Erdos Problem 450 — Exact Threshold

An explicit finite periodic threshold formula for the
integer-open-window version of Erdos Problem 450.

## Principal declaration

`Erdos450.erdos_450`

The solution uses periodic decomposition and exact
residue-wise solutions of linear inequalities to replace
an unbounded search over window lengths with a finite
formula.

## Local verification history

- Original V002: Lean exit 0, 7/7 clean axiom audits.
- Standalone reproduction: Lean exit 0, 7/7 audits.
- Upstream compatibility: Lean exit 0, 8/8 audits.

These were local checks performed by the maintainer.
Independent Palomar verification is requested.

Upstream commit:
573f52e92af7af89f2d5edb40592f00a0f971517

Original V002 source SHA-256:
90c7f9ed35642caace2613005c1aed90dd3c17160efbe509bf86bbbd4d9bd862

## Scope

The theorem targets the exact current Formal Conjectures
statement with natural-number endpoints. Related periodic
reductions and the fixed-epsilon linear-scale result are
credited in formalization.yaml.

The result does not establish novel sharp asymptotic
bounds or independently established research priority.

## Reproduction

    lake exe cache get
    lake build
    lake env lean Solution.lean

The intentional holes in Challenge.lean specify the
comparator task. Solution.lean supplies the proofs and
explicit definition values.

## Authorship

Humza Anwar — human-directed, AI-assisted mathematics
and formal proof development.

License: Apache-2.0.
