# All rank strata of four-vectors in eight dimensions

Use $`V=\mathbb C^8`$, $`E=\Lambda^2 V`$, and $`F_a(u,v)=\mathrm{vol}(a\wedge u\wedge v)`$ for $`a\in\Lambda^4 V`$. Write $`X_r=\lbrace a:\mathrm{rank}F_a\le r\rbrace`$. Then

```math
\dim X_r\le 3r\quad (0\le r\le28),
```

with strict inequality for $`1\le r\le28`$ except possibly $`r=14`$. In that case $`X_{14}`$ has dimension 42 and a unique 42-dimensional component, the hyperplane-supported four-vectors. All dimensions here are affine dimensions of complete algebraic families, including moduli.

## Cartan computation for every parameter value

Antonyan §2.1, §2.2 and §3.1 identify the categorical quotient for the $`\mathrm{SL}_8`$ action with $`\mathfrak c/W`$ for a finite group $`W`$. A Cartan subspace $`\mathfrak c`$ is spanned by $`p_i=e_{a_i b_i c_i d_i}+e_{h_i j_i k_i l_i}`$. The sequences $`a_i b_i c_i d_i h_i j_i k_i l_i`$ are `12345678`, `13576824`, `15628437`, `16834752`, `18457263`, `14762385`, `17283546`. The order inside a blade matters for its sign. For $`a=\sum\lambda_i p_i`$, the matrices $`F_{p_i}`$ have a simultaneous integral eigenbasis $`U`$, $`U^TU=4I_{28}`$. The 28 eigenvalues of $`2F_a`$ in this basis are

```math
y_h+y_j\quad(1\le h<j\le8),\qquad y=G\lambda,
```

where $`G`$ has signs shown by rows below. $`G^TG=8I_7`$, $`\mathbf 1^TG=0`$, hence $`y`$ ranges over the entire trace-zero hyperplane. The script forms each $`F_{p_i}`$ from the wedge and verifies $`2F_{p_i}U=U\mathrm{diag}(G_{hi}+G_{ji})`$ in integer arithmetic. [Antonyan's classification, Oeding's translation and explicit normal forms](https://arxiv.org/abs/2205.09741) · [Certificate and generator](certify_mixed.py)

```
- - - - - - -
- - + - + + +
- + - + + + -
- + + + - - +
+ - - + - + +
+ - + + + - -
+ + - - + - +
+ + + - - + -
```

Partition the eight $`y`$-entries into $`z`$ zero entries and $`q`$ distinct nonzero classes modulo the relation $`b=\pm a`$. After choosing a representative per class, class $`h`$ has size $`m_h\ge1`$ with minority-sign multiplicity $`0\le c_h\le m_h/2`$. Each pattern allows only finitely many label assignments. Its number of zero eigenvalues is $`\binom z2+\sum c_h(m_h-c_h)`$. Its dimension is at most $`q`$ if every class is balanced, and at most $`q-1`$ otherwise because the trace equation is a nonzero linear equation in the $`q`$ representatives. Even an unattainable label pattern can only enlarge an upper bound. Enumerating partitions of $`8-z`$ and the minority multiplicities gives 276 cases. Denote by $`k_r`$ the resulting upper bound for $`\dim(X_r\cap\mathfrak c)`$. It equals 0 for $`r\le11`$, 1 for $`12\le r\le17`$, 2 for $`18\le r\le21`$, 3 for $`22\le r\le23`$, 4 for $`24\le r\le25`$, 5 for $`r=26`$, 6 for $`r=27`$, and 7 for $`r=28`$. This computation tests every equality/opposition of parameters, including simultaneous specializations.

## Dimension reduction to the nilcone

Let $`C`$ be an irreducible component of $`X_r`$. It is a cone containing the origin. In particular the scaling action of the connected multiplicative group preserves each component of this homogeneous closed set. Write $`\pi`$ for the graded invariant quotient, $`D=\overline{\pi(C)}`$ and $`\mathcal N=\pi^{-1}(0)`$. For every $`a\in C`$ its semisimple part $`p`$ belongs to the closure of its $`\mathrm{SL}_8`$ orbit and has the same invariants. For example, for $`a=p+e`$ one can choose an adapted $`\mathfrak{sl}_2`$ triple for $`e`$ in the graded reductive centralizer of $`p`$ with grading element in degree zero. Its associated one-parameter subgroup fixes $`p`$ and contracts $`e`$. Since $`X_r`$ is invariant and closed, $`p\in X_r`$. Conjugate $`p`$ into $`\mathfrak c`$ and apply the Cartan calculation. The finite quotient implements no extra parameters, so $`\dim D\le k_r`$.

The coordinate ring of $`D`$ is positively graded with degree-zero part $`\mathbb C`$. For $`k=\dim D`$, homogeneous Noether normalization gives $`k`$ positive-degree functions defining a finite map $`D\to\mathbb A^k`$. Its fiber at the origin consists set-theoretically of the origin since a finite cone of points can only contain the vertex. Pull these functions back to $`C`$. Their simultaneous zero set is $`C\cap\mathcal N`$ and has dimension at least $`\dim C-k`$ by Krull's height theorem. This uses only the reduced nilcone and makes no reducedness or smoothness assumption on scheme fibers.

The complex nilcone consists of zero and the 94 orbits in Antonyan–Oeding's tables. Let $`d_r`$ be the maximum affine orbit dimension among nilpotents of flattening rank at most $`r`$. The exact flattenings, tangent action ranks, and source-specific corrections to normal forms are recorded with the nilpotent audit. For every component above, $`\dim C\le d_r+k_r`$.

|$`r`$|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|$`d_r`$|17|17|17|17|26|26|33|33|42|42|42|42|48|48|54|54|56|57|
|$`k_r`$|0|0|0|0|0|0|1|1|1|1|1|1|2|2|2|2|3|3|

For $`1\le r\le5`$ both bounds are zero. For $`r\ge24`$ the ambient dimension is 70. These estimates give $`\dim X_r<3r`$ everywhere in the specified range except $`r=14`$, where the immediate bound is 43. The estimate applies directly to any mixed family, including positive-dimensional parameter families and their distinguished subfamilies. It does not rely on complete mixed normal-form tables, which Antonyan presents for selected families only.

## Critical rank 14

At a point $`a`$ with rank exactly $`r`$, the tangent space to the rank-$`\le r`$ symmetric-matrix scheme consists of those symmetric forms vanishing on $`K\times K`$ for $`K=\ker F_a`$. In a basis with an invertible leading $`r`$-block one obtains this by differentiating the equations for the lower Schur complement. Pullback under the linear map $`a\mapsto F_a`$ imposes on a tangent vector $`v`$ the necessary equations $`\mathrm{vol}(v\wedge u\wedge w)=0`$ for all $`u,w\in K`$. Via the perfect top exterior pairing, at least $`\dim\mathrm{span}(K\wedge K)`$ independent linear conditions result on $`\Lambda^4V`$. This is an upper bound on the tangent dimension even if the pulled-back determinantal scheme is nonreduced.

Suppose a component $`C\subset X_{14}`$ has dimension 43. Its intersection with $`\mathcal N`$ has dimension at least 42. The only nilpotent orbit of dimension at least 42 and rank at most 14 is #17; finite union and closedness of $`C`$ imply that $`C`$ contains that orbit (or use the connected group action preserving $`C`$). At its representative, $`\dim K=14`$. The exact certificate exhibits 28 products between integer vectors of $`K`$ whose $`28\times28`$ minor, on selected four-index exterior coordinates, has determinant $`-1`$. Hence $`\dim T_a X_{14}\le70-28=42`$, contradicting $`\dim C=43`$. Thus $`\dim X_{14}\le42`$.

For the identification of equality, let $`H`$ be the image of the total space of $`\Lambda^4`$ of the tautological hyperplane over $`\mathbb P(V^*)`$. This total space is irreducible of dimension $`7+35=42`$. Its projection to $`\Lambda^4V`$ is proper since it is a closed incidence inside $`\mathbb P(V^*)\times\Lambda^4V`$. The image contains the 42-dimensional orbit #17, so $`H`$ is closed, irreducible, and has dimension exactly 42. If $`a\in\Lambda^4 W`$, then $`\Lambda^2 W`$ of dimension 21 is totally isotropic for its flattening on the 28-dimensional space. The form has rank at most $`2(28-21)=14`$. Hence $`H\subset X_{14}`$. Both representatives #14 and #17 have support in a seven-dimensional hyperplane. For any dimension 42 component $`C`$, $`\dim(C\cap\mathcal N)\ge41`$, and the only possibilities in the finite orbit list are #14 and #17. At #14 the analogous $`28\times28`$ exterior product minor has determinant $`+1`$. Each of these points has local dimension 42 because it belongs to $`H`$, whereas its tangent dimension is at most 42. The reduced local ring is regular and has a single irreducible component there. Thus $`C=H`$.

`certify_mixed.py` derives the signed eigenbasis, all combinatorial bounds, two kernel matrices and unimodular minors. The Lean module verifies the simultaneous-eigenvector identities, enumerated multiplicity inequalities, membership of the displayed vectors in the kernels, and the inverses of both wedge minors. The surrounding invariant quotient, Noether normalization, determinantal tangent-space argument, and exhaustiveness of the orbit classification are used in the written proof.
