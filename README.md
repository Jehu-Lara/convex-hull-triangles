# Five problems on convex hulls of graphs of quadratic functions

[![check](https://github.com/Jehu-Lara/convex-hull-triangles/actions/workflows/check.yml/badge.svg)](https://github.com/Jehu-Lara/convex-hull-triangles/actions/workflows/check.yml)

Lean files and checking programs for the paper

> Reperta Laboratory and Jehu Lara, *Five problems on convex hulls of graphs of quadratic functions*, version 2.8, 25 December 2026 ([PDF](paper/Reperta-Mathematics-03-v2.8.pdf)).

**No person has checked the proofs.** The statements, proofs, programs and text were produced by AI systems under the direction of Jehu Lara.

Version 2.8 changes no theorem. It completes several arguments that another AI system (GPT-6.3 Astra) found incomplete in version 2.7, mainly in the sections on chordal graphs and on Proposition 11, withdraws an unproved claim of minimality, and shows that the added triangle inequalities close the gap of the graphs D_m at the point used in the proof for every m.

## Lean files

| File | Theorem | Content |
|---|---|---|
| `hubs/Mt23/Necesaria.lean` | `marginal_comun` | Theorem 4, both directions (complete proof, uses Mathlib) |
| | `un_vertice` | the case of one universal vertex, all marginals |
| `hubs/Mt23/Distintas.lean` | `no_basta` | Theorem 5 (complete proof, uses Mathlib) |
| `DosArboles.lean` | `problema5` | Theorem 7 for 2-trees, with the condition on `In` (complete proof, uses Mathlib) |
| | `siete`, `doce_falla`, `once_pasa` | the obstructions with 7 and 12 vertices |
| `Tercios2.lean` | `lista`, `punto`, `ley`, `condicion` | Theorem 14 (uses Mathlib) |
| `Obstruction.lean` | `obstruction` | the values 1 and 3/2 in Theorem 3 |
| `Steps.lean` | | single algebraic steps of Theorems 1 and 2 |

In `hubs` the statement is that every point of the relaxation over given marginals is matched by a law with the same marginals and no larger cost. The passage from this statement to the convex hull is written in Section 2 of the paper and is not in Lean. The complete proofs of Theorems 1, 2, 8 and 9 and of Proposition 11 are written proofs only.

The folder is a Lake project. Run `lake exe cache get` and then `lake build`. After that, `python check/axioms.py` lists the axioms, and `python check/altered.py` runs Lean on the altered files.

All files were checked with Lean 4.27.0. They contain no `sorry` and no `native_decide`, and use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The files in the folders `altered` contain a deliberate error, and Lean must reject them.

## Programs

- `check/hubs_exact.py` checks with exact numbers the bounds in Theorems 4 and 5 and the further graphs named in Section 8.
- `check/four_graphs.py` checks with fractions the four graphs on eight vertices of Section 12. It needs NumPy and SciPy, which only suggest the numbers.

## Use of artificial intelligence

The mathematics, the proofs, the programs and the text were produced by AI systems under the direction of Jehu Lara, as stated in the paper. No person has checked the proofs line by line.

## License

Apache License 2.0, see `LICENSE`.
