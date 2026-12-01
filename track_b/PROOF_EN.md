# Complete Intersection, Projective Degrees, and CC Degree for Four-Electron CCD ($`4 \le n \le 11`$) and General Quadratic Graphs

We work over $`\mathbb{C}`$. Fix a reference Slater determinant occupying the first $`d=4`$ spin orbitals out of $`n=11`$ total spin orbitals, keeping all double excitations (full CCD). The CC degree follows the algebraic convention of the literature, counting complex solutions (with multiplicity) for a Zariski-generic symmetric Hamiltonian matrix (as in Sverrisdóttir Section 6); no inference is made for a specific molecular integral Hamiltonian or a designated ground-state branch.

## Main Theorem

For four electrons in eleven spin orbitals ($`d=4, n=11`$), after projecting out the identically zero odd-excitation (level 1 and level 3) coordinates, the projective CCD truncation variety $`V_{\lbrace 2\rbrace} \subset \mathbb{P}^{161}`$ is a complete intersection of $`35`$ quadrics. Its dimension is $`126`$, its projective degree is $`2^{35} = 34\,359\,738\,368`$, its homogeneous coordinate ring is normal, and its singular locus has codimension at least $`6`$. The projective degrees of the truncated exponential graph are $`g_i = 2^{\min(i, 35)}`$ for $`0 \le i \le 126`$. Consequently,

```math
\mathrm{CCdeg}_{4,11}(\lbrace 2\rbrace) = \sum_{i=0}^{126} 2^{\min(i,35)} = (126 - 35 + 2)\,2^{35} - 1 = 3\,195\,455\,668\,223.
```

Conjectures 2.8 and 4.3 of Faulstich, Galgano, Neuhaus, and Portakal (FGNP, [arXiv:2602.16580v2](https://arxiv.org/abs/2602.16580v2), 19 November 2026) state this prediction explicitly: their Example 4.1 treats $`n=8,9,10`$, while the table following Conjecture 4.3 prints the predicted value for $`n=11`$ with a question mark in the actual CC degree column. Below we prove the general quadratic graph conjecture (Conjecture 4.2 for all parameters $`m, s`$) and the positive direction of Conjectures 2.8 and 4.3 for all $`4 \le n \le 11`$. The critical boundary case $`n = 12`$ is proved separately in [n12/PROOF_EN.md](../n12/PROOF_EN.md).

## 1. From the Truncated Exponential to 35 Bilinear Quadrics

Let $`O = \mathbb{C}^4`$ be the occupied space and $`V = \mathbb{C}^7`$ the virtual space. Grading by hole number and identifying the occupied volume form fixes excitation level $`r`$ as $`\Lambda^r O^* \otimes \Lambda^r V`$. Represent the doubles cluster operator by

```math
U = \sum_{1 \le i < j \le 4} (o^i \wedge o^j) \otimes D_{ij}, \qquad D_{ij} \in \Lambda^2 V.
```

Multiplying two double excitations takes the exterior product in both factors. Any repeated occupied or virtual index kills the product, and moving a second occupied 2-form past a virtual 2-form introduces the sign $`(-1)^{2 \cdot 2} = +1`$. Fixing $`o^1 \wedge o^2 \wedge o^3 \wedge o^4`$ as the occupied volume coordinate, $`U^3 = 0`$ on the reference determinant (since three double excitations require six distinct occupied indices), so $`e^U \Phi_0 = (1 + U + U^2/2)\Phi_0`$. The entire level-4 coordinate vector is therefore

```math
Q = D_{12} \wedge D_{34} - D_{13} \wedge D_{24} + D_{14} \wedge D_{23} = \sum_{h=1}^{3} A_h \wedge B_h,
```

where $`A = (D_{12}, D_{13}, D_{14}) \in (\Lambda^2 V)^3`$ and $`B = (D_{34}, -D_{24}, D_{23}) \in (\Lambda^2 V)^3`$. This invertible linear change of variables preserves dimension, ideal structure, and degree. Projecting onto the $`35`$ ordered basis directions of $`\Lambda^4 V`$ gives the homogeneous quadrics $`Q_J`$. Thus the affine truncated exponential map is $`(A, B) \mapsto (1, A, B, Q(A, B))`$, while all level-1 and level-3 coordinates vanish identically under intermediate normalization. Changing basis orderings only flips coordinate signs and leaves the ideal unchanged.

## 2. Codimension of the Quadratic Zero Fiber via $`\Lambda^3 \mathbb{C}^7`$ Orbits

Set $`E = \Lambda^2 V`$ ($`\dim E = b = 21`$) and $`F = \Lambda^4 V`$ ($`\dim F = s = 35`$). For each $`A \in E^3`$, define the linear map $`L_A : E^3 \to F`$ by $`B \mapsto \sum_{h=1}^{3} A_h \wedge B_h`$. For any nonzero covector $`\alpha \in F^*`$, let $`F_\alpha : E \to E^*`$ be the symmetric bilinear pairing $`(u, v) \mapsto \alpha(u \wedge v)`$ of rank $`r`$. Consider the closed incidence variety

```math
Y = \bigl\lbrace (A, [\alpha]) \in E^3 \times \mathbb{P}(F^*) : F_\alpha A_1 = F_\alpha A_2 = F_\alpha A_3 = 0\bigr\rbrace.
```

Fixing a volume form on $`V = \mathbb{C}^7`$, write $`\alpha(w) = \mathrm{vol}(\tau \wedge w)`$ with $`\tau \in \Lambda^3 V`$; rescaling the volume form leaves projective orbits and ranks unchanged. In Djoković's complex classification ([Canad. Math. Bull. 26 (1983), Table I, Remark 2, and Fig. 1](https://doi.org/10.4153/CMB-1983-014-8)), the trivectors with support dimension at most $`7`$ are precisely orbits I–X (I being the zero orbit). If two trivectors supported in a 7-dimensional hyperplane are $`\mathrm{GL}_8`$-equivalent, the isomorphism restricts to their unique minimal supports and extends to an automorphism of that 7-dimensional space; hence Table I supplies a complete list of all $`9`$ nonzero $`\mathrm{GL}_7(\mathbb{C})`$-orbits in $`\Lambda^3 \mathbb{C}^7`$ (the 8-dimensional orbit dimensions printed in Djoković's table are *not* used below; we compute the $`\mathrm{GL}_7`$-dimensions directly):

| Orbit | Representative ($`ijk = e_i \wedge e_j \wedge e_k`$) | Pairing rank $`r`$ | Affine $`\mathrm{GL}_7`$-orbit dim $`t`$ | Incidence dim $`t - 1 + 3(21 - r)`$ |
| :---: | :--- | :---: | :---: | :---: |
| II | $`123`$ | 6 | 13 | 57 |
| III | $`123 + 145`$ | 10 | 20 | 52 |
| IV | $`124 + 135 + 236`$ | 12 | 25 | 51 |
| V | $`123 + 456`$ | 12 | 26 | 52 |
| VI | $`123 + 145 + 167`$ | 15 | 21 | 38 |
| VII | $`125 + 136 + 147 + 234`$ | 15 | 28 | 45 |
| VIII | $`134 + 256 + 127`$ | 16 | 31 | 45 |
| IX | $`125 + 346 + 137 + 247`$ | 18 | 34 | 42 |
| X | $`123 + 456 + 147 + 257 + 367`$ | 21 | 35 | 34 |

Here $`r`$ is the exact rank of the $`21 \times 21`$ integer matrix $`(\mathrm{vol}(\tau \wedge e_p \wedge e_q))_{p,q}`$ over $`\mathbb{Q}`$ (equivalently over $`\mathbb{C}`$), and $`t`$ is the exact rank of the $`35 \times 49`$ integer infinitesimal-action matrix with columns $`E_{ij} \cdot \tau`$ (in characteristic zero, the image of the differential equals the orbit tangent space). All $`18`$ exact matrix ranks are computed in [`flattenings.py`](flattenings.py) and machine-verified in [`../lean/OrbitRanks.lean`](../lean/OrbitRanks.lean) and [`../lean/OrbitBridge.lean`](../lean/OrbitBridge.lean).

Every nonzero orbit is closed under scalar multiplication, so its projective dimension is $`t - 1`$. Over that orbit, the fiber of $`Y`$ has linear dimension $`3(b - r)`$, giving

```math
\dim Y = \max_{\tau \ne 0} \bigl\lbrace t - 1 + 3(21 - r)\bigr\rbrace = 57 \le 3b - 1 = 62.
```

For each $`d \ge 1`$, let $`S_d = \lbrace A \in E^3 : \mathrm{corank}\,L_A = d\rbrace`$ be the locally closed rank stratum. The fiber of $`Y \to E^3`$ over $`A \in S_d`$ is $`\mathbb{P}(\ker L_A^*) \cong \mathbb{P}^{d-1}`$ of dimension $`d - 1`$, hence

```math
\dim S_d \le 57 - (d - 1) = 58 - d.
```

In particular, $`S_0`$ is nonempty and Zariski-dense in $`E^3 = \mathbb{C}^{63}`$. Over $`S_0`$, the zero fiber $`Z = Q^{-1}(0) \subset \mathbb{C}^{126}`$ is a vector bundle of rank $`3b - s = 28`$, hence of dimension $`63 + 28 = 91`$. Over $`S_d`$ ($`d \ge 1`$), the fiber $`\ker L_A`$ has dimension $`28 + d`$, so the total dimension over all $`d \ge 1`$ strata is at most

```math
(58 - d) + (28 + d) = 86 < 91.
```

By Krull's principal ideal / height theorem, every irreducible component of $`Z = V(Q_1, \dots, Q_{35}) \subset \mathbb{C}^{126}`$ has dimension at least $`126 - 35 = 91`$. Hence no component can lie in the rank-drop locus: $`Z`$ is irreducible, equals the closure of the vector bundle over $`S_0`$, and has exact codimension $`35`$. Since $`\mathbb{C}[A, B]`$ is Cohen–Macaulay, the $`35`$ homogeneous quadrics $`Q_1, \dots, Q_{35}`$ form a regular sequence (using the graded system-of-parameters criterion at the homogeneous maximal ideal).

## 3. Defining Ideal, Degree, and Normality of $`V_{\lbrace 2\rbrace}`$

Set $`m = 126`$, $`x = (A, B)`$, let $`u`$ be the reference coordinate and $`y_J`$ the $`35`$ level-4 coordinates, and consider the $`s = 35`$ homogeneous equations $`u y_J = Q_J(x)`$ in $`\mathbb{P}^{m+s} = \mathbb{P}^{161}`$.

* On the open chart $`u \ne 0`$, the equations cut out the smooth, irreducible $`m`$-dimensional affine graph.
* On the boundary hyperplane $`u = 0`$, the equations reduce to $`Q_J(x) = 0`$ with $`y_J`$ free; the affine cone dimension is at most $`(m - s) + s = m`$, so the projective dimension is at most $`m - 1`$.

Every irreducible component of $`V(u y_J - Q_J(x)) \subset \mathbb{P}^{m+s}`$ has dimension at least $`m`$, so no extra component lies in $`u = 0`$. The homogeneous ideal has height $`s = 35`$, its $`35`$ generators form a regular sequence, and Cohen–Macaulayness rules out embedded primes. Since the unique minimal component is reduced on the dense open chart $`u \ne 0`$, the ideal is prime and coincides with the defining ideal of the projective truncation variety $`V_{\lbrace 2\rbrace}`$. Complete intersection Bézout / Hilbert series immediately gives $`\deg(V_{\lbrace 2\rbrace}) = 2^{35}`$.

**Normality and singular codimension.** On $`Z = Q^{-1}(0)`$, the partial Jacobian $`\partial Q / \partial B = L_A`$ has full rank $`35`$ on the open locus $`\pi^{-1}(S_0)`$, so $`\mathrm{Sing}(Z)`$ lies inside the rank-drop locus of dimension at most $`86`$ (codimension $`\ge 5`$ in $`Z`$). Similarly, on $`V_{\lbrace 2\rbrace} \subset \mathbb{P}^{161}`$, every point with $`u \ne 0`$ is smooth, and every point with $`u = 0`$ and $`A \in S_0`$ still has full Jacobian rank $`35`$ in the $`B`$-variables. The remaining points lie in an affine cone of dimension at most $`86 + 35 = 121`$, hence projective dimension at most $`120`$. Thus $`\mathrm{Sing}(V_{\lbrace 2\rbrace})`$ has codimension at least $`126 - 120 = 6`$ in $`V_{\lbrace 2\rbrace}`$. Since any complete intersection satisfies Serre's condition $`S_2`$, the codimension bound gives $`R_1`$, proving that $`V_{\lbrace 2\rbrace}`$ and its homogeneous coordinate ring (and $`Z`$) are normal.

## 4. All Projective Degrees of a Quadratic Graph (Proof of FGNP Conjecture 4.2)

**Theorem (Conjecture 4.2, general form).** *Let $`m \ge 1`$ and let $`q_1, \dots, q_s`$ be homogeneous quadrics in $`m`$ variables whose common zero locus in $`\mathbb{P}^{m-1}`$ has dimension at most $`m - 1 - c`$, where $`c = \min(m, s)`$ (dimension $`-1`$ denotes the empty set). Let $`\Gamma \subset \mathbb{P}^m \times \mathbb{P}^{m+s}`$ be the closure of the affine graph $`x \mapsto ([1 : x],\, [1 : x : q(x)])`$. Then the $`i`$-th projective degree of $`\Gamma`$ is $`g_i = 2^{\min(i, s)}`$ for every $`0 \le i \le m`$, and the total (unweighted) graph degree is*

```math
\sum_{i=0}^{m} 2^{\min(i, s)} = \begin{cases} (m - s + 2)\,2^s - 1, & s < m, \\ 2^{m+1} - 1, & s \ge m. \end{cases}
```

*(Remark: If the map is written in homogeneous coordinates $`[z_0 : x] \mapsto [z_0^2 : z_0 x : \gamma(z_0, x)]`$ as in FGNP Conjecture 4.2, all terms divisible by $`z_0`$ are absorbed into linear combinations of the reference and linear target coordinates, leaving the restriction $`q_j(x) = \gamma_j(0, x)`$ at infinity. For $`s`$ general quadrics, the codimension hypothesis holds because it holds at the specialization $`q_j = x_j^2`$ ($`1 \le j \le c`$) and fiber dimension is upper semicontinuous.)*

**Proof.** Intersect $`\Gamma`$ with $`m - i`$ general hyperplanes in $`\mathbb{P}^m`$ and $`i`$ general hyperplanes in $`\mathbb{P}^{m+s}`$. The boundary $`\partial\Gamma = \Gamma \setminus \Gamma^\circ`$ has dimension at most $`m - 1`$; fixing any point of $`\partial\Gamma`$ imposes $`(m - i) + i = m`$ independent linear conditions on the hyperplane parameter space, so an incidence dimension count shows that a general slice avoids $`\partial\Gamma`$ completely.

For $`i = 0`$, the intersection consists of a single point ($`g_0 = 1`$). For $`1 \le i \le m`$, we work on the affine open chart $`\Gamma^\circ \cong \mathbb{C}^m`$. Set $`r = \min(i, s) \le c`$. The quadratic coefficients of the $`i`$ target hyperplanes form a general $`i \times s`$ matrix $`M`$ of rank $`r`$. Fixing $`M`$ and applying invertible row operations to the $`i`$ target equations eliminates the quadratic terms from $`i - r`$ of them, leaving $`i - r`$ purely affine-linear equations in $`x`$ whose coefficients remain independent and general (since the linear and constant parts of the target hyperplanes are chosen independently of $`M`$). Together with the $`m - i`$ general source hyperplanes, these cut out a general affine $`r`$-plane $`L \subset \mathbb{C}^m`$ with direction space $`\mathbb{P}(L_0) \cong \mathbb{P}^{r-1} \subset \mathbb{P}^{m-1}`$.

The remaining $`r`$ equations on $`L`$ are general linear combinations of $`q_j|_L`$ plus affine-linear terms. Because $`r \le c`$ and $`\dim V(q_1, \dots, q_s) \le m - 1 - c`$, the general $`(r-1)`$-plane $`\mathbb{P}(L_0)`$ is disjoint from $`V(q_1, \dots, q_s)`$, so $`q = [q_1 : \dots : q_s] : \mathbb{P}(L_0) \to \mathbb{P}^{s-1}`$ is a morphism whose image has dimension at most $`r - 1`$:

* If $`i \le s`$ (so $`r = i`$ and $`i - r = 0`$), then $`L`$ depends solely on the source hyperplanes, completely independent of $`M`$; the $`r`$ homogenized leading terms pull back $`r`$ independent general hyperplanes in $`\mathbb{P}^{s-1}`$ onto the $`( \le r-1)`$-dimensional image $`q(\mathbb{P}(L_0))`$, yielding the empty set at infinity.
* If $`i > s`$ (so $`r = s`$), the $`s`$ remaining linear combinations span the full space $`\mathrm{span}(q_1, \dots, q_s)`$, whose common zeros already miss $`\mathbb{P}(L_0)`$.

In both cases, the $`r`$ homogenized quadratic equations on $`\overline{L} \cong \mathbb{P}^r`$ have **no common zeros on the hyperplane at infinity**. Since every positive-dimensional projective subvariety of $`\mathbb{P}^r`$ meets the hyperplane at infinity, the intersection is zero-dimensional and lies entirely in the affine chart $`L`$. By Bézout's theorem, the intersection number is $`2^r = 2^{\min(i, s)}`$; by Bertini / Kleiman transversality on the smooth affine chart $`\Gamma^\circ`$, the intersection is reduced for general slices. Summing $`2^{\min(i,s)}`$ over $`0 \le i \le m`$ yields the stated closed form. $`\square`$

## 5. Return to the Coupled Cluster Equations and Smaller Orbital Counts ($`4 \le n \le 11`$)

In the unlinked projected equations $`(H\psi)_I = \lambda \psi_I`$ ($`I`$ ranging over the reference and all doubles, $`\psi = e^{T_2}\Phi_0`$), triangularity of $`e^{-T_2}`$ yields $`(e^{-T_2} H \psi)_I = (H\psi)_I - x_I (H\psi)_0`$ on all doubles rows, with $`\lambda = (H\psi)_0`$. By Sverrisdóttir's graph degree theorem ([arXiv:2505.17276v2, Theorem 6.1](https://arxiv.org/pdf/2505.17276v2)), because the pure doubles Fock level $`\sigma = \lbrace (2,2)\rbrace`$ admits no even partition of length $`> 1`$, the CC degree for a generic symmetric Hamiltonian equals the unweighted sum of the projective degrees of the truncated exponential graph. The exact reduction from generic Fock-space symmetric matrices to the even-excitation coordinates is verified in [docs/SOURCE_AUDIT.md](../docs/SOURCE_AUDIT.md). Substituting $`m = 126, s = 35`$ yields $`\mathrm{CCdeg}_{4,11}(\lbrace 2\rbrace) = 3\,195\,455\,668\,223`$.

**Corollary for all $`4 \le n < 11`$.** Order the $`35`$ homogeneous generators $`Q_J`$ of the $`n=11`$ ring by placing first all $`\binom{n-4}{4}`$ quadruples supported in the first $`n - 4`$ virtual orbitals. Localized at the homogeneous maximal ideal, the polynomial ring is a Cohen–Macaulay local ring in which $`35`$ elements generating an ideal of height $`35`$ form part of a system of parameters, hence a regular sequence in **any** order. Thus every initial segment of $`k`$ generators has height $`k`$ (minimal primes of a homogeneous ideal lie in the homogeneous maximal ideal). Passing from the smaller polynomial ring (in the amplitudes supported on the first $`n - 4`$ virtual orbitals) to the $`n = 11`$ ring is a polynomial extension, which preserves ideal height. Hence for every $`4 \le n \le 11`$, the $`\binom{n-4}{4}`$ quadruple quadrics have the expected codimension, so Sections 3–5 apply directly and establish Conjectures 2.8 and 4.3 for all $`4 \le n \le 11`$ (including the linear-space cases $`s = 0`$ for $`n \le 7`$).

## 6. Lean 4 Formalization Scope and Written Boundaries

* [`../lean/CCDDegrees.lean`](../lean/CCDDegrees.lean): verifies $`T_2^3 = 0`$, the signed wedge sum $`Q = \sum_{h=1}^3 A_h \wedge B_h`$, the closed-form sum $`\sum_{i=0}^m 2^{\min(i,s)}`$, and the numerical evaluation at $`(126, 35)`$.
* [`../lean/CCDIncidence.lean`](../lean/CCDIncidence.lean): verifies the annihilator equivalence $`\forall B,\, \alpha Q(A,B) = 0 \iff \forall h,\, A_h \in \ker F_\alpha`$, fiber dimension $`3(b - \mathrm{rank}\,F_\alpha)`$, and rank–nullity for $`L_A`$.
* [`../lean/OrbitRanks.lean`](../lean/OrbitRanks.lean) & [`../lean/OrbitBridge.lean`](../lean/OrbitBridge.lean): verify all $`18`$ rational/characteristic-zero matrix ranks of the $`9`$ orbits and prove entrywise equality between the physical 35-quadruple `flattenMatrix` and the sparse exterior `flatten` matrix for every trivector.
* [`../lean/CCDSlice.lean`](../lean/CCDSlice.lean): certifies an explicit integer right inverse $`L_A R = I_{35}`$ over every commutative ring.

The completeness of Djoković's orbit classification, tangent-space interpretation of orbit dimensions, Krull/Cohen–Macaulay dimension and primeness arguments, Serre's normality criterion, Bézout/Bertini slicing, and Sverrisdóttir's Theorem 6.1 remain written mathematical arguments. Finite-field F4 slices in [`slices.jl`](slices.jl) serve only as exploratory sanity checks and are not used in the proof.
