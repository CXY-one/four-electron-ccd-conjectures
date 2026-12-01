# Verification record

The release was checked on Windows with Python 3.10, Julia 1.11.9 and Lean 4.19.0, using the mathlib v4.19.0 manifest commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

| Check | Evidence |
|---|---|
| Lean 4.19.0 | `lake --wfail build` succeeded. All 194 declarations audited in the 25 Lean files passed the axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`), and source checks found no proof placeholders. |
| All 94 nilpotent normal forms | Integral pairing and Lie-action matrices recomputed over the rationals. The Lie-action ranks agree with Table 10 for every row. The only nilpotent equality row is #17, with rank 14 and orbit dimension 42. |
| All Cartan parameter patterns | 276 unordered multiplicity patterns. The parameter dimension bound is 1 for ranks 12–17, 2 for 18–21 and 3 for 22–23. At each of #14 and #17 the 28-dimensional kernel-wedge minor has determinant ±1. |
| Normality witness | The stored point has $`Q=0`$, full internal rank 35, injective 21-dimensional transverse map for the triple $`A`$, and full transverse Jacobian rank 35 for the six paired forms. |
| Track A | Eight distinct certified complex solutions in each of four Hamiltonians; 2, 4, 6 and 8 are certified real. Exact fold isolator and the counts 2, 3 and 4 reproduced. |
| Track C | The 132 squarefree minimal leading monomials for $`(3,6)`$ reproduced over both fields. The $`(3,10)`$ partial calculation reproduced over $`\mathbb Q`$ and $`\mathbb F_{32003}`$ through degree three. |
| Regeneration | Python generators for n=11 rank matrices, n=12 nilpotent ranks, Cartan matrices, integral slice and pCCD energy and fold certificates regenerate the checked sources. |

[Captured computations](computations.txt) · [Lean build](lean-build.log) · [Declaration-by-declaration axiom audit](axioms.txt)

The verification used the installed version-matched Python libraries and the checked-in Julia manifest. The Lean release check reused local dependency and compiled module caches from the identical source tree. The root runner also supports first-time dependency setup; an empty online mathlib installation was not exercised in this run.
