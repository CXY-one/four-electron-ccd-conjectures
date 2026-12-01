# The Twelve-Orbital Boundary ($`n = 12`$): Complete Intersection, Exact CC Degree, and Normality

Let $`V = \mathbb{C}^8`$, $`E = \Lambda^2 V`$ ($`\dim E = 28`$), and $`U = \Lambda^4 V`$ ($`\dim U = 70`$). As derived in [track_b/PROOF_EN.md](../track_b/PROOF_EN.md), the quadruple-excitation coordinate vector of four-electron CCD on $`n = 12`$ spin orbitals is the bilinear wedge sum

```math
Q(A, B) = \sum_{h=1}^{3} A_h \wedge B_h \in U, \qquad A, B \in E^3 \cong \mathbb{C}^{84},
```

giving $`m = 168`$ double-excitation amplitudes and $`s = 70`$ homogeneous quadratic equations. All dimensions below are complex algebraic dimensions. Fixing a volume form $`\mathrm{vol}\,\in \Lambda^8 V^*`$ identifies $`U^*`$ with $`U`$ via $`w \mapsto \mathrm{vol}(\tau \wedge w)`$ ($`\mathrm{SL}(V)`$-equivariantly; scaling the volume form leaves all ranks unchanged).

## 1. Dimension Bound for All Rank Strata in $`\Lambda^4 \mathbb{C}^8`$

For $`\tau \in U`$, let $`F_\tau : E \to E^*`$ be the symmetric pairing $`(p, q) \mapsto \mathrm{vol}(\tau \wedge p \wedge q)`$, and set $`X_r = \lbrace \tau \in U : \mathrm{rank}\,F_\tau \le r\rbrace`$. The core geometric result—proved in full detail in [mixed/PROOF.md](mixed/PROOF.md)—is:

```math
\dim X_r \le 3r \qquad (0 \le r \le 28),
```

with strict inequality for every $`1 \le r \le 28`$ **except $`r = 14`$**. At $`r = 14`$, $`X_{14}`$ has dimension $`42`$ and a **unique** $`42`$-dimensional irreducible component: the closed cone $`H`$ of $`4`$-vectors supported in some $`7`$-dimensional hyperplane $`W \subset V`$.

We summarize the four-part proof (see [mixed/PROOF.md](mixed/PROOF.md) and [nilpotent/README.md](nilpotent/README.md) for full details and certificates):

1. **Graded Lie algebra quotient and 94 nilpotent orbits.** Using the $`\mathbb{Z}/2`$-grading $`\mathfrak{e}_7 = \mathfrak{sl}_8 \oplus \Lambda^4 V`$ and Vinberg's restriction theorem (Vinberg 1976; Antonyan 1981 / Oeding [arXiv:2205.09741v3](https://arxiv.org/abs/2205.09741v3), §§2–3 & Table 10), the categorical $`\mathrm{SL}_8`$-quotient is $`\pi : U \to \mathfrak{c}/W`$ for a $`7`$-dimensional Cartan subspace $`\mathfrak{c}`$ and finite Weyl group $`W`$. Its nullcone $`\mathcal{N} = \pi^{-1}(0)`$ consists of $`0`$ together with the $`94`$ nonzero nilpotent orbits of Table 10. For each representative, [`nilpotent/nilpotent_ranks.py`](nilpotent/nilpotent_ranks.py) constructs the exact integer $`28 \times 28`$ pairing matrix $`F_\tau`$ and $`70 \times 64`$ infinitesimal $`\mathfrak{gl}_8`$-action matrix; FLINT reproduces every published orbit dimension in Table 10, and all $`94`$ pairing ranks are machine-verified in Lean 4 (`NilpotentTwelve*.lean`). Denote by $`d_r = \max\lbrace \dim \mathcal{O} : \mathcal{O} \subset X_r \cap \mathcal{N}\rbrace`$ the maximum nilpotent orbit dimension at rank $`\le r`$.
2. **Simultaneous Cartan diagonalization ($`k_r`$).** On the $`7`$-dimensional Cartan subspace $`\mathfrak{c} = \mathrm{span}(p_1, \dots, p_7)`$, the seven pairing matrices $`F_{p_i}`$ simultaneously diagonalize in an integral orthogonal basis $`U`$ ($`U^T U = 4 I_{28}`$), yielding $`28`$ eigenvalues $`(y_h + y_j)/2`$ ($`1 \le h < j \le 8`$) where $`y = G\lambda`$ ranges over the entire trace-zero hyperplane $`\sum_{h=1}^8 y_h = 0`$. Enumerating all $`276`$ unordered multiplicity patterns of $`(y_1, \dots, y_8)`$ (certified in [`mixed/certify_mixed.py`](mixed/certify_mixed.py) and `N12Cartan.lean`) produces an exact upper bound $`k_r \ge \dim(X_r \cap \mathfrak{c}) = \dim \pi(X_r \cap \mathfrak{c})`$ covering every special parameter specialization and every mixed parameter family.
3. **Homogeneous Noether normalization ($`\dim C \le d_r + k_r`$).** Let $`C`$ be any irreducible component of $`X_r`$. Because $`X_r`$ is a closed $`\mathrm{SL}_8 \times \mathbb{C}^\times`$-invariant cone, $`0 \in C`$, and every point $`a \in C`$ has its semisimple part in $`\overline{\mathrm{SL}_8 \cdot a} \subset C`$, so $`D = \overline{\pi(C)}`$ is a positively graded affine cone of dimension $`k \le k_r`$. Homogeneous Noether normalization produces $`k`$ positive-degree functions on $`D`$ whose common zero locus is $`\lbrace 0\rbrace`$; pulling them back to $`C`$ cuts out $`C \cap \mathcal{N}`$ (nonempty since $`0 \in C`$). By Krull's height theorem, $`\dim(C \cap \mathcal{N}) \ge \dim C - k`$, whence $`\dim C \le d_r + k_r`$.

| $`r`$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | **14** | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $`d_r`$ | 17 | 17 | 17 | 17 | 26 | 26 | 33 | 33 | **42** | 42 | 42 | 42 | 48 | 48 | 54 | 54 | 56 | 57 |
| $`k_r`$ | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | **1** | 1 | 1 | 1 | 2 | 2 | 2 | 2 | 3 | 3 |

For $`r \le 5`$, $`d_r = k_r = 0`$; for $`r \ge 24`$, $`\dim X_r \le 70 < 72 \le 3r`$; and in the table above, $`d_r + k_r < 3r`$ holds for **every** $`r \ne 14`$.

4. **Eliminating the sole critical rank $`r = 14`$.** At $`r = 14`$, $`d_{14} + k_{14} = 43`$. At any point $`\tau`$ of exact rank $`14`$ with kernel $`K = \ker F_\tau`$ ($`\dim K = 14`$), first-order vanishing of the $`(15 \times 15)`$-minors of $`F_\tau`$ forces every tangent vector $`v \in T_\tau X_{14}`$ to satisfy $`F_v|_{K \times K} = 0`$, imposing at least $`\dim \mathrm{span}(K \wedge K)`$ linear constraints on $`\Lambda^4 V`$. Both nilpotent orbits in $`X_{14}`$ of dimension $`\ge 41`$ (namely #14 and #17) have explicit unimodular $`28 \times 28`$ kernel-wedge minors ($`\det = \pm 1`$, **certified in Lean 4** in `N12Cartan.lean`), proving $`\dim T_\tau X_{14} \le 70 - 28 = 42`$.
   * If a component $`C \subset X_{14}`$ had $`\dim C \ge 43`$, then $`\dim(C \cap \mathcal{N}) \ge 42`$, forcing $`C`$ to contain orbit #17 and contradicting $`\dim T_\tau X_{14} \le 42`$. Hence $`\dim X_{14} \le 42`$.
   * If $`\dim C = 42`$, then $`\dim(C \cap \mathcal{N}) \ge 41`$, forcing $`C`$ to contain #14 or #17. Both representatives lie in the closed irreducible $`42`$-dimensional hyperplane cone $`H = \lbrace \tau \in \Lambda^4 W : \dim W = 7\rbrace \subset X_{14}`$ (which contains the $`42`$-dimensional orbit #17). At #14 and #17, the reduced local ring of $`X_{14}`$ has local dimension $`42`$ and Zariski tangent dimension $`\le 42`$, so it is regular and has a unique irreducible branch; thus $`C = H`$.

## 2. Regular Sequence, Prime Complete Intersection, and Exact CC Degree

Consider the incidence variety $`Y = \lbrace (A, [\tau]) \in E^3 \times \mathbb{P}(U) : F_\tau A_h = 0,\ h=1,2,3\rbrace`$. Over any $`t`$-dimensional affine cone family of exact pairing rank $`r`$, $`Y`$ has dimension $`t - 1 + 3(28 - r) \le 83`$, with equality **only** over the dense open orbit #17 of the hyperplane cone $`H`$.

Let $`S_d = \lbrace A \in E^3 : \mathrm{corank}\,L_A = d\rbrace`$. For $`d \ge 1`$, the fiber of $`Y \to E^3`$ over $`S_d`$ is $`\mathbb{P}^{d-1}`$, so $`\dim S_d \le 83 - (d - 1) = 84 - d`$. Since $`\ker L_A`$ has dimension $`14 + d`$ over $`S_d`$, the zero fiber $`Z = Q^{-1}(0)`$ over $`S_d`$ has dimension at most $`(84 - d) + (14 + d) = 98`$. Meanwhile, $`S_0`$ is nonempty (since $`\dim \pi_A(Y) \le 83 < 84`$, and an explicit integer full-rank point is certified in [`hyperplane_point.json`](hyperplane_point.json)), and $`\pi^{-1}(S_0) \subset Z`$ has dimension $`84 + 14 = 98`$. Hence $`\dim Z = 98 = 168 - 70`$, so the $`70`$ homogeneous quadrics $`Q_1, \dots, Q_{70}`$ form a **regular sequence** in $`\mathbb{C}[A, B]`$ (even though $`Z`$ itself is reducible!).

Now pass to the projective equations $`u y_J = Q_J(x)`$ in $`\mathbb{P}^{168 + 70} = \mathbb{P}^{238}`$:
* On $`u \ne 0`$, the equations cut out the smooth, irreducible $`168`$-dimensional affine graph.
* On $`u = 0`$, the zero locus is $`Z \times \mathbb{C}^{70}`$ (affine cone dimension $`98 + 70 = 168`$), whose projective dimension is at most $`167 < 168`$.

By Krull's height theorem, every irreducible component has projective dimension $`\ge 168`$, so **no extra component lies in the boundary $`u = 0`$**. The homogeneous ideal has height $`70`$, is a Cohen–Macaulay complete intersection (no embedded primes), and is reduced at its unique generic point ($`u \ne 0`$); hence it is a **prime ideal** defining $`V_{\lbrace 2\rbrace} \subset \mathbb{P}^{238}`$, with projective degree $`2^{70}`$.

Applying the general quadratic graph theorem ([track_b/PROOF_EN.md, §4](../track_b/PROOF_EN.md#4-all-projective-degrees-of-a-quadratic-graph-proof-of-fgnp-conjecture-42)) to these $`70`$ fixed quadrics gives all projective degrees $`g_i = 2^{\min(i, 70)}`$ ($`0 \le i \le 168`$). By Sverrisdóttir's Theorem 6.1 and the symmetric-Hamiltonian block surjectivity verified in [docs/SOURCE_AUDIT.md](../docs/SOURCE_AUDIT.md),

```math
\mathrm{CCdeg}_{4,12}(\lbrace 2\rbrace) = \sum_{i=0}^{168} 2^{\min(i, 70)} = 100 \cdot 2^{70} - 1 = 118\,059\,162\,071\,741\,130\,342\,399.
```

Combined with the $`4 \le n \le 11`$ proof and FGNP Propositions 2.4 & 2.7 for $`n \ge 13`$, this establishes **both directions of Conjecture 2.8 and all admissible cases of Conjecture 4.3**.

## 3. Normality of $`V_{\lbrace 2\rbrace}`$ and Its Homogeneous Coordinate Ring at $`n = 12`$

Because the $`n = 12`$ rank-drop bound reaches equality ($`98 = 98`$), normality does not follow from a strict dimension drop as at $`n = 11`$; instead we classify the $`98`$-dimensional components of $`Z = Q^{-1}(0)`$ and verify generic smoothness on each.

Let $`C_Z`$ be any irreducible component of $`Z`$ (necessarily of dimension $`98`$).
* If $`C_Z`$ meets $`\pi^{-1}(S_0)`$, then $`d_B Q = L_A`$ has full rank $`70`$ at a general point of $`C_Z`$, so $`C_Z`$ is generically smooth.
* Otherwise, let $`d > 0`$ be the generic corank of $`L_A`$ on $`C_Z`$, and let $`T \subset S_d`$ be the dense locally closed image of $`C_Z \to E^3`$. Since the fiber lies in the $`(14 + d)`$-dimensional space $`\ker L_A`$, we must have $`\dim T = 84 - d`$. Attaching $`[\tau] \in \mathbb{P}(\ker L_A^*) \cong \mathbb{P}^{d-1}`$ over $`T`$ yields an irreducible $`83`$-dimensional subvariety of $`Y`$, whose closure must therefore be the **unique** $`83`$-dimensional irreducible component of $`Y`$ (lying over the hyperplane cone $`H`$).

To identify its image in $`E^3`$, define the closed irreducible variety

```math
D = \bigl\lbrace A \in E^3 : \exists W \in \mathrm{Gr}(7, 8),\ A_h \in \Lambda^2 W \text{ for } h = 1, 2, 3\bigr\rbrace.
```

For a fixed $`7`$-plane $`W`$, the open conditions that (i) $`L_A^W : (\Lambda^2 W)^3 \to \Lambda^4 W`$ has rank $`35`$, (ii) the transverse map $`W^3 \to \Lambda^3 W`$, $`(v_h) \mapsto \sum_h A_h \wedge v_h`$, is injective (rank $`21`$), and (iii) the joint support of $`A_1, A_2, A_3`$ spans all of $`W`$ are simultaneously satisfied by the explicit integer point in [`hyperplane_point.json`](hyperplane_point.json). On this dense open locus in $`D`$, $`L_A`$ has rank $`35 + 21 = 56`$ (corank $`d = 14`$), $`W`$ is uniquely determined by $`A`$, so $`\dim D = 7 + 63 = 70`$. Attaching $`[\tau] \in \mathbb{P}^{13}`$ gives an irreducible $`83`$-dimensional locus in $`Y`$, which must be dense in the unique top-dimensional component of $`Y`$.

Hence $`\overline{T} = D`$ and $`d = 14`$. Writing $`B_h = B_h^0 + e_8 \wedge v_h`$ ($`B_h^0 \in \Lambda^2 W`$, $`v_h \in W`$), injectivity of the transverse map forces $`v_h = 0`$, leaving $`B^0`$ in the $`28`$-dimensional kernel $`\ker L_A^W`$. Thus $`Z`$ has **exactly one** $`98`$-dimensional component inside the rank-drop locus, namely the hyperplane component $`Z_{\mathrm{hyperplane}}`$ whose general point is a pair $`(A, B) \in (\Lambda^2 W)^6`$ lying in the $`n = 11`$ zero fiber inside $`W`$. (It is distinct from $`\overline{\pi^{-1}(S_0)}`$ because general coranks are $`14`$ vs. $`0`$.)

To verify generic smoothness of $`Z_{\mathrm{hyperplane}}`$, differentiate $`Q`$ with respect to **all six** bivectors $`(A, B)`$ at the explicit integer point $`(A, B) \in Z_{\mathrm{hyperplane}}`$ recorded in [`hyperplane_point.json`](hyperplane_point.json) (checked by [`hyperplane_point.py`](hyperplane_point.py)):
1. Varying $`B`$ inside $`\Lambda^2 W`$ gives an image of full rank $`35`$ inside $`\Lambda^4 W`$.
2. Varying all six bivectors along $`e_8 \wedge W`$ gives the transverse derivative image $`\sum_{h=1}^{3} (A_h \wedge W + B_h \wedge W) \subset \Lambda^3 W`$, which also has exact rank **$`35`$**.

Because these two blocks land in the two direct summands of $`\Lambda^4 V = \Lambda^4 W \oplus (e_8 \wedge \Lambda^3 W)`$, the full Jacobian of $`Q`$ at this point has rank $`35 + 35 = \mathbf{70}`$. Therefore both $`98`$-dimensional components of $`Z`$ are generically smooth, so $`\dim \mathrm{Sing}(Z) \le 97`$.

Finally, on the projective truncation variety $`V_{\lbrace 2\rbrace} \subset \mathbb{P}^{238}`$, every point on $`u \ne 0`$ is smooth, and every point on $`u = 0`$ whose $`(A, B)`$ is smooth in $`Z`$ already has full Jacobian row-rank $`70`$ in the $`x`$-variables. Hence $`\dim \mathrm{Sing}(V_{\lbrace 2\rbrace}) \le 97 + 70 - 1 = 166`$, which has **codimension at least $`2`$** in the $`168`$-dimensional variety $`V_{\lbrace 2\rbrace}`$. Combining complete-intersection $`S_2`$ with $`R_1`$ proves that **$`V_{\lbrace 2\rbrace}`$ and its homogeneous coordinate ring are normal**.
