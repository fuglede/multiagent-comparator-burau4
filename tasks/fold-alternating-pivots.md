---
id: fold-alternating-pivots
title: Calculate both leading terms for alternating complementary pivots
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-third-pairing-path]
created: 2026-11-29
---

## Goal
Compute the extreme Laurent coefficients of the pairing on reduced
paths with alternating stable signs and complementary power labels.

## Context
The checked path criterion reduces the challenge to a Laurent
endpoint pairing. The alternating family has one active two-dimensional
block in each pivot.
[Expansion, coefficients, and replay](../notes/fold-alternating-pivots.md)

## Done when
- Derive a formula at both ends that holds for arbitrary length and powers.
- Identify and replay cases with cancellation at both degree bounds.

## Outcome
The paper expansion gives each extreme coefficient as a signed
count of maximum-weight independent subsets of the interior pivots.
It excludes all alternating paths of this form with odd exponents.
A separate quadratic formula detects more paths. One exact example
survives all three tests and has a nonzero pairing. The Python
Laurent replay passed 496 calibration cases and the example.

The arbitrary-length single-large-exponent argument finds
the first nonzero term when the sole interior \(u_j\ge2\)
equals two. Its loss in degree is exactly the distance to
the nearest boundary of the neighboring run of ones. Thus
any zero requires at least two interior exponents of each
eligible sign. Exact Laurent arithmetic checked the two
eigenvectors and 380 original Artin paths.

The subleading terms now exclude every alternating outside
path with at most eight pivots and unrestricted signed
exponents. There is also an arbitrary-length exclusion for
at most four eligible exponents with no matching unit
exponent. The exact replay checks another 7,640 profiles
and longer paths.

Three eligible positions and at most one matching unit
position also force a nonzero pairing at arbitrary length.
The replay includes 180 instances of this case.

A local valuation bound separates the contributions of arbitrarily
many runs of eligible exponents. With no positive interior units
it applies when each run has size at most four or a single constant
exponent. The exact replay checks the degree and coefficient
magnitude on 338 original Artin matrix products.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
