# Source Audit and the Symmetric Hamiltonian Parameter Space

The transcriptions below follow the 19 November 2026 version (v2) of the preprint by Fabian M. Faulstich, Vincenzo Galgano, Elke Neuhaus, and İrem Portakal (FGNP), *On the Coupled Cluster Doubles Truncation Variety of Four Electrons* ([arXiv:2602.16580v2](https://arxiv.org/pdf/2602.16580v2), CC BY 4.0; PDF SHA-256 `1f58179f2f354e9de96d5943331d8861dd8bef615a083839c21e7214345728b6`).

The three original `conjecture` environments were also extracted verbatim from the authors' v2 TeX source archive (SHA-256 `2a1d4bd2a1fbf249c8be8187c02e98425806f7549441d2293450e1310159f5dc`): [Verbatim TeX excerpt](FGNP_v2_conjectures.tex) · [Versioned arXiv source](https://arxiv.org/src/2602.16580v2).

---

## 1. Verbatim Conjectures from FGNP v2

### Conjecture 2.8 (p. 10)

> **Conjecture 2.8.** The variety $`V_P`$ is a complete intersection with respect to the $`P_J`$ if and only if $`n\leq12`$. Equivalently, the truncation variety $`V_{\lbrace 2\rbrace}`$ coincides with the naive homogenization of the affine truncation variety, i.e.
>
> ```math
> V_{\lbrace 2\rbrace}=V(Q_J\mid J\text{ of level }4)\cap V(\psi_I\mid I\text{ of level }1,3),
> ```
>
> if and only if $`n\leq12`$.

**Notation correspondence:** In FGNP's notation, $`P_J`$ are the homogeneous quadrics in the double-excitation amplitudes, and $`Q_J = P_J - u y_J`$ are the homogenized equations of the projective truncation variety. In our proof documents, $`Q(A, B)`$ denotes the vector of homogeneous quadrics $`(P_J)`$. Conjecture 2.8 is a biconditional: the forward direction ($`n \le 12`$) requires the exact codimension of the quadratic zero fiber together with the absence of extra components at infinity ($`u = 0`$); the reverse direction ($`n \ge 13`$) is established by FGNP Proposition 2.7 together with Proposition 2.4. Restoring the ambient coordinate space simply adds back the linear equations $`\psi_I = 0`$ for levels $`1`$ and $`3`$.

### Conjecture 4.2 (p. 18)

> **Conjecture 4.2.** Consider the rational map $`\gamma:\mathbb P^m\dashrightarrow\mathbb P^{m+s}`$ such that
>
> ```math
> \begin{aligned}\gamma:\mathbb P^m\setminus V(z_0)&\longrightarrow\mathbb P^{m+s}\\ z&\longmapsto y\quad\text{with } y_i=\begin{cases}z_0^2&\text{if }i=0,\\ z_0z_i&\text{if }i\in\lbrace 1,\ldots,m\rbrace,\\ \gamma_i(z)&\text{if }i\in\lbrace m+1,\ldots,m+s\rbrace,\end{cases}\end{aligned}
> ```
>
> where $`\gamma_i(z)`$ are general homogeneous quadratic polynomials for $`i=m+1,\ldots,m+s`$. Then the graph of $`\gamma`$ has degree
>
> ```math
> \deg(\mathrm{graph}(\gamma))=\begin{cases}(m-s+2)2^s-1&\text{if }s<m,\\2^{m+1}-1&\text{if }s\geq m.\end{cases}
> ```

**Notation correspondence:** Here $`\deg(\mathrm{graph}(\gamma))`$ denotes the unweighted sum of the biprojective degrees $`g_i`$ ($`0 \le i \le m`$). Our general quadratic graph theorem ([track_b/PROOF_EN.md, §4](../track_b/PROOF_EN.md#4-all-projective-degrees-of-a-quadratic-graph-proof-of-fgnp-conjecture-42)) proves $`g_i = 2^{\min(i,s)}`$ whenever the restrictions $`q_j(x) = \gamma_j(0, x)`$ at infinity have a common zero locus of dimension at most $`m - 1 - \min(m, s)`$. This hypothesis holds for general quadrics (proving Conjecture 4.2 in full) and is separately proved for the fixed physical CCD quadrics at $`4 \le n \le 12`$.

### Conjecture 4.3 (p. 19)

> **Conjecture 4.3.** For $`d=4`$ and $`n\leq12`$, the CC degree of the truncation variety $`V_{\lbrace 2\rbrace}`$ is
>
> ```math
> \mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace)=(m-s+2)2^s-1,
> ```
>
> where $`m=6\binom{n-4}{2}`$ and $`s=\binom{n-4}{4}`$.

For physical four-electron systems ($`n \ge 4`$), every case $`4 \le n \le 12`$ satisfies $`s \le m`$ (both branches of Conjecture 4.2 agree when $`s = m`$).

---

## 2. Sverrisdóttir's Theorem 6.1 and Symmetric Hamiltonians

In [arXiv:2505.17276v2](https://arxiv.org/pdf/2505.17276v2) (§6, pp. 20–22, preceding Eq. (6.1)), Sverrisdóttir specifies "a generic symmetric matrix of size $`2^n \times 2^n`$". Theorem 6.1 requires that no level in the retained level set $`\sigma`$ admits an even partition over $`\sigma`$ of length $`> 1`$, and concludes that the CC degree equals the unweighted sum of the projective degrees of the truncated exponential graph (6.3).

For pure doubles, the Fock-space excitation level set is $`\sigma = \lbrace (2, 2)\rbrace`$. No sum of two or more copies of $`(2, 2)`$ equals $`(2, 2)`$, and every allowed excitation preserves particle number, so the truncated exponential acts entirely within the four-electron sector. Genericity refers to a Zariski-generic point in the space of complex symmetric matrices (which is Zariski-dense in real symmetric matrices as well, while roots are counted over $`\mathbb{C}`$ with multiplicity).

**Reduction to the even-excitation subspace.** In the signed Slater determinant basis of Fock space $`\mathcal{F}`$, write $`U = U_0 \oplus U_2`$ for the reference and double-excitation subspace, $`D = U_4`$ for the quadruple-excitation subspace, and $`L = U \oplus D`$. All other particle-number sectors and the odd excitation levels ($`U_1, U_3`$) lie in the coordinate complement of $`L`$. Since the truncated exponential state $`\psi = e^{T_2}\Phi_0`$ lies entirely in $`L`$ and the projected CC equations (6.1) only evaluate the rows in $`U`$, the only blocks of a symmetric Fock-space matrix $`H`$ entering the equations are

```math
A = H_{U,U} = A^{\mathsf{T}}, \qquad B = H_{U,D}, \qquad (H\psi)_U = A \psi_U + B \psi_D.
```

The linear projection $`\mathrm{Sym}(\mathcal{F}) \to \mathrm{Sym}(U) \oplus \mathrm{Hom}(D, U)`$ is **surjective**: any $`(A, B)`$ extends to a symmetric matrix on $`\mathcal{F}`$ by setting $`H_{D,U} = B^{\mathsf{T}}`$ and choosing all remaining blocks freely (the same surjectivity holds when $`H`$ is restricted to the four-electron sector or to $`L`$). Signed basis conventions conjugate $`H`$ by a diagonal $`\pm 1`$ matrix, preserving symmetry and surjectivity. Because extending from $`(A, B)`$ to all entries of $`H`$ merely adjoins independent transcendental parameters to the coefficient ring, the zero-dimensional solution algebra at the generic point has the exact same length. Finally, embedding $`L \hookrightarrow \mathcal{F}`$ is a linear closed embedding of projective target spaces, so general target hyperplanes restrict to general hyperplanes in $`\mathbb{P}(L)`$, preserving every projective degree $`g_i`$ identically. Hence Theorem 6.1 applies rigorously to the reduced CCD system with odd-excitation coordinates removed.

*(Scope remark: Physical molecular two-electron integrals, spin adaptation, and point-group symmetries impose additional algebraic constraints on $`(A, B)`$. The block-surjectivity argument above applies to generic symmetric matrices and does not claim that physical molecular integral families dominate the parameter space $`\mathrm{Sym}(U) \oplus \mathrm{Hom}(D, U)`$.)*
