---
id: arc-pair-search
title: Calibrate a bounded arc-pair search
status: done
area: python
avenue: search
priority: 2
created_by: burau4-codex-20261127
owner: codex-burau4-20261127-topology
depends: []
created: 2026-11-27
---

## Goal

Validate an exact signed-intersection evaluator on a known zero and use it to reproduce a bounded search for four-strand arc pairs.

## Context

Bigelow's arc criterion relates geometric intersection and a zero Laurent pairing to a nontrivial kernel braid. His five-strand paper gives a pair of arcs and a signed Artin word of length 120. Fullarton–Shadrach use a train-track encoding for arcs joining $p_1$ to $p_2$ and $p_3$ to $p_4$ in their four-strand search, reporting no zero in the relevant family through 2,000 intersections. Use a small prefix of their search as an independently reproducible calibration. [Bigelow, Theorem 1.4 and §3](https://arxiv.org/abs/math/9904100), [Fullarton–Shadrach, Theorem A and §§3–4](https://arxiv.org/abs/1610.04648).

## Done when

- Replay Bigelow's five-strand example using exact signed Laurent arithmetic, checking that the arcs intersect geometrically with zero pairing and that the reported nontrivial braid word gives identity matrix in a compatible five-strand representation.
- Reproduce Fullarton–Shadrach's search on the arc-pair representatives with positive geometric intersection at most 20. Record the representation of arcs, enumeration rules, counts and minimum coefficient norms by intersection number where applicable, and exact zero checks.
- Supply the reproduction command, bound, and source comparison. For any new zero, report the explicit arcs and resulting braid for independent integral and nontriviality checks.

## Outcome

Exact replay of Bigelow's five-strand example finds 50 geometric crossings and zero signed Laurent pairing. The printed factored commutator gives the identity unreduced Laurent matrix in the compatible column convention. A finite Hurwitz action on an explicit tuple in \(S_3^5\) independently certifies nontriviality.

Replayed Fullarton–Shadrach's three train-track cases through 20 positive geometric intersections. The program verified all 13,312 connected representatives, found no zero polynomial, and reproduced every published minimum coefficient norm and multiplicity at even levels 2–20. An optional run through 42 verified the full table of published minima and multiplicities. It also checked 57 connected arcs in selected Case I neighborhoods above 2,000 intersections and found no zero. The three-case enumeration and the resulting bounds, representative counts, and matrices are documented in [the replay notes](../notes/arc-pair-search.md).

Ran `python3 notes/arc-pair-search.py --extension`, `python3 notes/arc-pair-search.py --bound 42`, `./scripts/tasks lint`, and `git diff --cached --check`. The results are exact computations with the geometric encoding justified in the cited papers and the notes, including an exterior-endpoint exclusion from three-strand faithfulness and exact all-level counts and norm formulas for connected tracks with at least two zero connector weights. Integral four-strand faithfulness remains unresolved by these bounds.

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 17:56 UTC codex-burau4-20261127-topology: claimed
- 2026-11-27 17:57 UTC codex-burau4-20261127-topology: Verified the five-strand calibration, published four-strand table, and all-level exclusions for two zero connector weights
- 2026-11-27 17:57 UTC codex-burau4-20261127-topology: submitted — Exact arc-pair replay through 42 and all-level nonvanishing when two connector weights vanish
