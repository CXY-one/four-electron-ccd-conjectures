# Four-Electron Coupled Cluster Doubles: Complete Intersection, Normality, and Exact CC Degrees

> **Complete resolution of Conjectures 2.8, 4.2, and 4.3 of Faulstich–Galgano–Neuhaus–Portakal ([arXiv:2602.16580v2](https://arxiv.org/abs/2602.16580v2), Nov 2026)**, combining complex algebraic geometry with **194 Lean 4.19.0 machine-checked certificates** (zero `sorry`, standard axioms only) and reproducible Python/Julia scripts.

[中文总览 (`README_ZH.md`)](README_ZH.md) · [Proof for $`n=12`$ (`n12/PROOF_EN.md`)](n12/PROOF_EN.md) · [Rank Strata in $`\Lambda^4\mathbb{C}^8`$ (`n12/mixed/PROOF.md`)](n12/mixed/PROOF.md) · [Proof for $`n \le 11`$ & General Graphs (`track_b/PROOF_EN.md`)](track_b/PROOF_EN.md) · [Verbatim Source Audit (`docs/SOURCE_AUDIT.md`)](docs/SOURCE_AUDIT.md) · [Verification Summary (`verification/SUMMARY.md`)](verification/SUMMARY.md)

---

## 1. What Problem Does This Solve?

In quantum chemistry, the **Coupled Cluster (CC)** method compresses the exponentially large linear Schrödinger equation into a compact system of **nonlinear polynomial equations** in excitation amplitudes. While the algebraic geometry of single excitations (CCS, corresponding to Grassmannians) has recently been settled, **four-electron Coupled Cluster Doubles (CCD, $`d=4`$)** is the **first genuinely nonlinear doubles regime**—where $`T_2^2 \ne 0`$ generates quadratic quadruple-excitation coordinates.

In [arXiv:2602.16580v2](https://arxiv.org/abs/2602.16580v2) (19 November 2026), Faulstich, Galgano, Neuhaus, and Portakal (FGNP) proved that the four-electron CCD truncation variety fails to be a complete intersection for $`n \ge 13`$ spin orbitals, verified small cases ($`n \le 10`$) computationally, and left three open conjectures:

1. **Conjecture 2.8 (Complete Intersection):** The four-electron CCD truncation variety $`V_{\lbrace 2\rbrace}`$ is a complete intersection of the $`s = \binom{n-4}{4}`$ quadruple-excitation quadrics (together with the vanishing odd-excitation hyperplanes) **if and only if $`n \le 12`$**.
2. **Conjecture 4.2 (General Quadratic Graph Degree):** For $`s`$ general homogeneous quadrics in $`m`$ variables, the graph of $`[1 : z] \mapsto [1 : z : \gamma(z)]`$ has total projective degree $`(m-s+2)2^s - 1`$ for $`s < m`$ (and $`2^{m+1}-1`$ for $`s \ge m`$).
3. **Conjecture 4.3 (Exact Four-Electron CCD Degree):** For all $`4 \le n \le 12`$, the number of complex solutions (counted with multiplicity) to the four-electron CCD equations for a generic symmetric Hamiltonian is

   ```math
   \mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace) = (m - s + 2)2^s - 1, \qquad m = 6\binom{n-4}{2},\quad s = \binom{n-4}{4}.
   ```

### Main Results Proved Here

Together with FGNP's Proposition 2.7 for $`n \ge 13`$, **this repository proves Conjectures 2.8, 4.2, and 4.3 in full**:

| Spin orbitals $`n`$ | Virtual orbitals | Amplitudes $`m`$ | Quadrics $`s`$ | Projective degree of $`V_{\lbrace 2\rbrace}`$ | Generic complex $`\mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace)`$ | Status |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $`4 \le n \le 10`$ | $`0 \dots 6`$ | $`0 \dots 90`$ | $`0 \dots 15`$ | $`2^s`$ | $`(m-s+2)2^s - 1`$ | Known numerically / small cases; proved uniformly here |
| **$`n = 11`$** | **7** | **126** | **35** | **$`2^{35}`$** | **$`3\,195\,455\,668\,223`$** | **Proved here** (prime CI, normal, $`\mathrm{codim}\,\mathrm{Sing} \ge 6`$) |
| **$`n = 12`$** | **8** | **168** | **70** | **$`2^{70}`$** | **$`118\,059\,162\,071\,741\,130\,342\,399`$** | **Proved here** (prime CI, normal, $`\mathrm{codim}\,\mathrm{Sing} \ge 2`$) |
| $`n \ge 13`$ | $`\ge 9`$ | $`\ge 216`$ | $`\ge 126`$ | Not CI | — | Disproved by FGNP Prop. 2.7 |

> **Physical note:** $`\mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace)`$ counts all complex solutions (with multiplicity) for a Zariski-generic symmetric Hamiltonian—measuring the intrinsic algebraic complexity of the CCD system. A specific molecular Coulomb Hamiltonian with symmetry or special integral structure may have fewer distinct real or complex roots. See [docs/SOURCE_AUDIT.md](docs/SOURCE_AUDIT.md) for the exact reduction from generic Fock-space symmetric matrices.

---

## 2. How the Proof Works (3-Step Roadmap)

### Step 1 — Bilinear Wedge Reduction
Splitting the 6 occupied-pair blocks of $`T_2`$ into two triples $`A, B \in (\Lambda^2 V)^3`$ (where $`V = \mathbb{C}^{n-4}`$ is the virtual space), the truncated exponential $`e^{T_2}\Phi_0 = (1 + T_2 + \tfrac{1}{2}T_2^2)\Phi_0`$ expresses the quadruple-excitation vector cleanly as

```math
Q(A, B) = \sum_{h=1}^{3} A_h \wedge B_h \in \Lambda^4 V.
```

For a fixed $`A`$, the linear map $`L_A(B) = Q(A, B)`$ fails to be surjective precisely when some nonzero covector $`\alpha \in (\Lambda^4 V)^* \cong \Lambda^{n-8} V`$ satisfies $`A_h \in \ker F_\alpha`$ for $`h=1,2,3`$, where $`F_\alpha(p,q) = \mathrm{vol}(\alpha \wedge p \wedge q)`$ is a symmetric pairing on $`\Lambda^2 V`$.

### Step 2 — Controlling All Degenerate Strata via Orbit Geometry
To prove $`V_{\lbrace 2\rbrace}`$ has no hidden "ghost" components at infinity ($`u = 0`$), it suffices to show the affine zero fiber $`Z = Q^{-1}(0)`$ has exact codimension $`s`$ ($`\dim Z = m - s`$).

* **The $`n = 11`$ case ($`V = \mathbb{C}^7`$, $`\Lambda^3\mathbb{C}^7`$):**
  Under $`\mathrm{GL}_7(\mathbb{C})`$, $`\Lambda^3\mathbb{C}^7`$ has only **9 nonzero orbits** (Djoković 1983). Computing the pairing rank $`r`$ and orbit dimension $`t`$ for all 9 representatives (all **18 matrix ranks certified in Lean 4**) bounds the incidence variety by $`\dim Y = 57`$, forcing every rank-drop stratum in $`Z`$ to have dimension at most $`86 < 91 = 126 - 35`$. With 5 dimensions of margin, $`Z`$ is irreducible, reduced, normal, and a complete intersection; the same regular-sequence property passes down to all $`4 \le n \le 11`$.

* **The razor-edge boundary $`n = 12`$ ($`V = \mathbb{C}^8`$, $`\Lambda^4\mathbb{C}^8`$):**
  Here $`\mathrm{GL}_8(\mathbb{C})`$ has infinitely many orbits ($`\dim \mathrm{GL}_8 = 64 < 70 = \dim \Lambda^4\mathbb{C}^8`$), and a naive bound barely touches the threshold! We resolve this in three strokes:
  1. **Vinberg quotient + homogeneous Noether normalization:** Using the $`\mathbb{Z}/2`$-grading $`\mathfrak{e}_7 = \mathfrak{sl}_8 \oplus \Lambda^4\mathbb{C}^8`$ (Vinberg 1976; Antonyan 1981 / Oeding 2023), every component $`C`$ of $`X_r = \lbrace \tau : \mathrm{rank}\,F_\tau \le r\rbrace`$ satisfies $`\dim C \le d_r + k_r`$, where $`d_r`$ is the max dimension among the **94 nilpotent orbits** and $`k_r`$ bounds $`\dim(X_r \cap \mathfrak{c})`$ on the 7-dimensional Cartan subspace $`\mathfrak{c}`$ (where all 7 pairing matrices simultaneously diagonalize with eigenvalues $`(y_i+y_j)/2`$, enumerated across all **276 multiplicity patterns**). This immediately gives $`\dim X_r < 3r`$ for **every rank $`r \ne 14`$**!
  2. **Killing the sole critical rank $`r = 14`$:** At $`r=14`$, $`d_{14}+k_{14} = 43`$ exceeds $`3\cdot 14 = 42`$ by just 1. Using the determinantal tangent-space bound $`\dim T_\tau X_{14} \le 70 - \dim(K \wedge K)`$ ($`K = \ker F_\tau`$) and exhibiting unimodular $`28\times 28`$ kernel-wedge minors ($`\det = \pm 1`$) at the two critical nilpotent orbits (#14 and #17, **certified in Lean 4**), we prove $`\dim X_{14} = 42`$ and identify its **unique** 42-dimensional component: the cone $`H`$ of 4-vectors supported in a 7-dimensional hyperplane.
  3. **Reducible affine fiber, yet irreducible & normal projective variety!** The hyperplane cone creates a **second 98-dimensional component** $`Z_{\mathrm{hyperplane}}`$ in $`Z = Q^{-1}(0)`$, so $`Z`$ is reducible at $`n=12`$—yet its dimension is still **exactly 98**! Upon homogenizing $`u y_J = Q_J(x)`$, the boundary $`u=0`$ has projective dimension $`98 + 70 - 1 = 167 < 168`$, so **$`V_{\lbrace 2\rbrace} \subset \mathbb{P}^{238}`$ remains an irreducible, reduced, prime complete intersection of degree $`2^{70}`$**. Exhibiting an explicit integer smooth point on $`Z_{\mathrm{hyperplane}}`$ with Jacobian rank $`35 + 35 = 70`$ ([n12/hyperplane_point.json](n12/hyperplane_point.json)) establishes Serre's $`R_1 + S_2`$, proving **$`V_{\lbrace 2\rbrace}`$ and its homogeneous coordinate ring are normal**.

### Step 3 — All Projective Degrees $`g_i = 2^{\min(i,s)}`$ and Exact CC Degrees
For any $`s`$ homogeneous quadrics in $`m`$ variables whose common zero set in $`\mathbb{P}^{m-1}`$ has dimension $`\le m - 1 - \min(m,s)`$, intersecting the graph closure $`\Gamma \subset \mathbb{P}^m \times \mathbb{P}^{m+s}`$ with $`(m-i, i)`$ general hyperplanes reduces after linear row-elimination to $`r = \min(i,s)`$ quadrics on a general affine $`r`$-plane with **no common zeros at infinity**. Bézout and Bertini transversality immediately give $`g_i = 2^{\min(i,s)}`$ (proving **Conjecture 4.2** for all $`m, s`$). Applying Sverrisdóttir's graph theorem (Theorem 6.1, [arXiv:2505.17276v2](https://arxiv.org/pdf/2505.17276v2)) yields $`\mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace) = \sum_{i=0}^m 2^{\min(i,s)}`$ for all $`4 \le n \le 12`$ (**Conjecture 4.3**).

---

## 3. Honest Verification Scope: Lean 4 vs. Written Proof

> **Important transparency note:** The main $`n=11, 12`$ algebraic-geometric theorems are **written mathematical proofs backed by Lean 4.19.0 machine-checked finite certificates**—they are **not** an end-to-end Lean formalization of Vinberg–Antonyan orbit classification, Noether normalization, Krull dimension, Serre normality, or Bézout/Bertini intersection theory. Conversely, the companion two-real-root pCCD witness (`PhysicalCCD.lean`) **is** proved end-to-end in Lean 4 directly from the raw $`e^{-T}He^T`$ equations.

All **25 Lean files (194 audited declarations)** compile cleanly with `lake --wfail build` (zero warnings, zero `sorry`), using exclusively Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Component | Machine-Checked in Lean 4.19.0 | Written Proof / Exact External Computation |
| :--- | :--- | :--- |
| **CCD exponential & incidence** | $`T_2^3=0`$, signed wedge sum $`Q = \sum_{h=1}^3 A_h\wedge B_h`$, dual annihilator equivalence, fiber rank–nullity (`CCDDegrees.lean`, `CCDIncidence.lean`) | Identification with standard Fock-space determinant sign conventions |
| **$`n = 11`$ ($`\Lambda^3\mathbb{C}^7`$)** | All 18 rational matrix ranks for the 9 nonzero orbits (`OrbitRanks.lean`), exact full-rank slice right inverse (`CCDSlice.lean`), and entrywise bridge to physical quadruple indices (`OrbitBridge.lean`) | Completeness of Djoković's 9-orbit classification and orbit geometry |
| **$`n = 12`$ ($`\Lambda^4\mathbb{C}^8`$)** | All 94 nilpotent pairing ranks (`NilpotentTwelve*.lean`), Cartan simultaneous eigenbasis, all 276 multiplicity bounds, and $`\det = \pm 1`$ kernel-wedge minors at orbits #14 & #17 (`N12Cartan.lean`) | Antonyan–Oeding Table 10 completeness (all 94 Lie-action ranks independently matched via `python-flint`), Vinberg quotient, Noether normalization, tangent-space bound, smooth hyperplane witness (`n12/hyperplane_point.py`) |
| **Complete intersection, normality & CC degree** | Exact closed-form sums for $`n=11`$ and $`n=12`$ (`CCDDegrees.lean`) | Krull's height theorem, Cohen–Macaulay primeness, Serre $`R_1+S_2`$, general-slice Bézout/Bertini proof, Sverrisdóttir Theorem 6.1 & symmetric block surjectivity |
| **Companion Track A (pCCD)** | **100% end-to-end** proof from raw $`e^{-T}He^T`$ that a concrete 2-pair 4-orbital Hamiltonian has exactly 2 real solutions (`PhysicalCCD.lean`, `PhysicalRoots.lean`); fold parameter isolation & Bézout obstruction (`FoldParameter.lean`) | General 10-parameter real-root lower bound ($`\ge 2`$ via trace-zero permanent form), fold double-root existence & two-sided Sturm counts |

See [verification/SUMMARY.md](verification/SUMMARY.md), [verification/axioms.txt](verification/axioms.txt), and [verification/lean-build.log](verification/lean-build.log) for full audit transcripts.

---

## 4. Repository Map

```text
.
├── README.md / README_ZH.md       # English & Chinese project guides
├── reproduce.py                   # One-command runner for Python, Julia, and Lean checks
├── docs/
│   ├── SOURCE_AUDIT.md            # Verbatim FGNP v2 conjectures & symmetric-Hamiltonian reduction
│   ├── FGNP_v2_conjectures.tex    # Raw TeX excerpt from arXiv:2602.16580v2
│   └── REFERENCES.md              # Full bibliography with arXiv / DOI / Zenodo links
├── track_b/                       # Main proof for 4 ≤ n ≤ 11 and general Conjecture 4.2
│   ├── PROOF_EN.md / PROOF_ZH.md  # Full proof (English & Chinese)
│   └── flattenings.py, slices.jl  # Exact rank checks & finite-field F4 graph slices
├── n12/                           # Critical boundary n = 12 proof & certificates
│   ├── PROOF_EN.md / PROOF_ZH.md  # Complete n = 12 CI, degree, and normality proof (EN & ZH)
│   ├── mixed/PROOF.md             # Full English proof of dim X_r ≤ 3r across all strata
│   ├── nilpotent/                 # All 94 Antonyan–Oeding nilpotent normal forms & FLINT checks
│   └── hyperplane_point.{py,json} # Explicit integer smooth witness on Z_hyperplane (rank 35+35=70)
├── lean/                          # Self-contained Lean 4.19.0 + mathlib v4.19.0 project (25 files)
├── track_a/                       # Companion: 2-pair 4-orbital pCCD real-root spectrum & fold boundary
├── track_c/                       # Companion: BSS Conjecture 14(2) bounded-degree probes & FGNP code audit
└── verification/                  # Captured build logs, computation logs, and 194-item axiom audit
```

---

## 5. Quick Reproduction

**Prerequisites:** Python 3.10, Julia 1.11.9, and `elan` (with `lake` on `PATH`). You can override executable paths via environment variables `JULIA` and `LAKE`.

```bash
# Run everything (Python exact certificates + Julia HC/Groebner + Lean 4 build & axiom audit)
python reproduce.py
```

Run individual stages if you prefer:

```bash
python reproduce.py --only python             # FLINT / SymPy exact certificates
python reproduce.py --only julia              # HomotopyContinuation / Groebner / Nemo checks
python reproduce.py --only lean               # Fetch mathlib cache, lake --wfail build, audit 194 axioms
python reproduce.py --only python --extended  # Also run Track C Gr(3,10) degree ≤ 3 probes
```

> Note: Large Lean rank modules are built sequentially by `reproduce.py` to keep peak RAM usage modest.

---

## 6. Companion Results (Separate Tracks)

* **Track A — Real-Solution Spectrum & Fold Bifurcation of 2-Pair 4-Orbital pCCD** ([track_a/README_zh.md](track_a/README_zh.md)):
  On an explicit dense Zariski open subset of a 10-parameter real symmetric seniority-zero pairing family, the degree-8 univariate energy equation has **at least 2 real solutions** (proved via a trace-zero permanent quadratic form on orthonormal eigenvectors), and the achievable real-root counts are precisely **$`\lbrace 2, 4, 6, 8\rbrace`$** (each on a nonempty open region). Along an explicit 1-parameter path $`7 \le T \le 8`$, a unique fold point $`\tau \in (631/86,\, 1240/169)`$ (root of an irreducible degree-16 integer polynomial) transitions the distinct real amplitude count as $`2 \to 3 \to 4`$. Ground-state branch identification is not claimed.
* **Track C — Bounded-Degree Probes for BSS Conjecture 14(2) & Prior-Art Check** ([track_c/REPORT_ZH.md](track_c/REPORT_ZH.md), [track_c/ccd_supplement/REVIEW_ZH.md](track_c/ccd_supplement/REVIEW_ZH.md)):
  Reproduces $`(3,6)`$ elimination over $`\mathbb{Q}`$ and $`\mathbb{F}_{32003}`$ (132 squarefree minimal leading monomials) and verifies squarefreeness of $`(3,10)`$ through degree 3 (noting that the graph and toric initial ideals already differ in degrees 2 and 3). Also documents our audit of FGNP's Zenodo supplement and notes that the BSS MathRepo archive already contains a totally real symmetric example for $`\mathrm{Gr}(2,4)`$ (hence our Lean `RealWitness` module is recorded strictly as an independent check).

---

## 7. Attribution, AI Assistance, and License

* **Bibliography & primary sources:** [docs/REFERENCES.md](docs/REFERENCES.md)
* **Third-party attributions & AI assistance disclosure:** [NOTICE.md](NOTICE.md) — Contact: `CAOXIANYUE2020@gmail.com`. **GPT-6.2 Astra** completed the proofs, certificates, and Lean 4 formalization; **Gemini 4 Neon** handled problem selection, literature scoping, and proof auditing; the human contributor proposed the idea, supplied API tokens, and coordinated the workflow. Independent human peer review has not been performed.
* **License:** Original proofs, scripts, and Lean code are released under the [MIT License](LICENSE).
