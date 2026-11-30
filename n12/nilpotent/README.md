# The nilpotent fiber of the rank strata in eight dimensions

Over `C`, the nonzero nilpotent four-vectors in `Λ⁴ C⁸` form 94 `SL₈` orbits. The appended Table 10 in Oeding's v3 provides a representative, characteristic, and affine orbit dimension for each. Table 2 of Antonyan lists 62 rows with certain reverse characteristics suppressed. Appendix I discusses that omission and corrections of the dimensions for entries 22, 36, 40, 43, 49 and 72. We use all 94 rows of Table 10, including both members of paired entries. In characteristic zero the orbit dimension is the rank of the infinitesimal action. A nilpotent characteristic gives `[h,τ]=2τ`, so adding the scalar direction to `sl₈` does not enlarge this orbit's tangent space. [Antonyan–Oeding v3, §§4 and 6, Table 10](https://arxiv.org/pdf/2205.09741v3)

For each representative, in increasing lexicographic pair and quadruple bases, the program forms two exact integer matrices. The pairing matrix has entries `vol(τ ∧ e_p ∧ e_q)` and shape 28 by 28. Column `(i,j)` of the second matrix of shape 70 by 64 is the derivative `Eᵢⱼ·τ`, obtained by replacing each occurrence of `j` by `i` and reordering the wedge. Integer ranks equal the ranks after extension of scalars to `C`. FLINT reproduces every published orbit dimension. The row with `3r=t` is orbit 17, of pairing rank 14 and dimension 42. Sixty-five rows have rank at most 23. The nilpotent orbit dimensions are not bounds for mixed families until the Cartan quotient parameters are taken into account.

| Pairing rank cutoff | 0–5 | 6–9 | 10–11 | 12–13 | 14–17 | 18–19 | 20–21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum dimension of a nilpotent orbit | 0 | 17 | 26 | 33 | 42 | 48 | 54 | 56 | 57 |

The zero orbit is included when taking these maxima. The geometric completeness of Table 10 uses the cited complex orbit classification. `nilpotent_ranks.json` lists the low- and high-rank orbits individually. `tableOrbitDimension` in Lean records the dimensions in Table 10. Their independent infinitesimal-action rank checks use FLINT. Lean's `allPairingRanks` concerns all 94 **actual wedge matrices**, using their basis entries and sparse, two-sided rank certificates over every characteristic-zero field; `table_rank_cutoff` combines those ranks with the published list of orbit dimensions. The source and code-generation outputs are finite rational or integral data.

From this directory, using Python 3.10 with `sympy` and `python-flint` installed:

```powershell
python nilpotent_ranks.py
python generate_forms.py
python generate_ranks.py
```

The `nilpotent_normal_forms.json` input uses one-based exterior coordinates matching the source table. `import_table.py` can re-create it from the v3 LaTeX without using OCR. The source member's SHA-256 is `bbebaf1b322dbda31eac9a3be0ef668e780376f16443407f439f0a5d88f37ab6` and the re-imported JSON's SHA-256 is `b26cfac7a3f21ad89ea305ee0e228ebddaa4e2133b9f2cd06079f5f3e5bb02b0`. The generated Lean definitions use zero-based indices.

Source for the normal forms: Luke Oeding, *A Translation of “Classification of four-vectors of an 8-dimensional space,” by Antonyan, L. V., with an appendix by the translator*, arXiv:2205.09741v3 (30 November 2023). [ArXiv source](https://arxiv.org/src/2205.09741v3)
