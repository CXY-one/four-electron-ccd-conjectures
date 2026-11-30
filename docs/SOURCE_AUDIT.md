# Source audit and the Hamiltonian parameter space

The following transcriptions use the 19 November 2026 version of the FGNP preprint. English words, quantifiers and the two branches of the displayed formula follow the PDF. The mathematical typography is transcribed to TeX. The source PDF has SHA-256 `1f58179f2f354e9de96d5943331d8861dd8bef615a083839c21e7214345728b6`. FGNP is Fabian M. Faulstich, Vincenzo Galgano, Elke Neuhaus and Irem Portakal. [FGNP v2](https://arxiv.org/pdf/2602.16580v2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The three original `conjecture` environments were also extracted directly from the authors’ v2 TeX archive (SHA-256 `2a1d4bd2a1fbf249c8be8187c02e98425806f7549441d2293450e1310159f5dc`). [Verbatim TeX source excerpt](FGNP_v2_conjectures.tex) · [Versioned source](https://arxiv.org/src/2602.16580v2)

### Conjecture 2.8, p. 10

> **Conjecture 2.8.** The variety $V_P$ is a complete intersection with respect to the $P_J$ if and only if $n\leq12$. Equivalently, the truncation variety $V_{\{2\}}$ coincides with the naive homogenization of the affine truncation variety, i.e.
>
> $$V_{\{2\}}=V(Q_J\mid J\text{ of level }4)\cap V(\psi_I\mid I\text{ of level }1,3),$$
>
> if and only if $n\leq12$.

FGNP 的 $P_J$ 是双激发振幅的齐次二次型；他们的 $Q_J=P_J-u y_J$ 是射影截断簇的方程。本项目用 $Q(A,B)$ 表示上述 $P_J$ 组成的**向量**。原文有两个“if and only if”。正向需要零纤维的正确余维及图在无穷远没有额外分支。反向是 FGNP 命题 2.7 配合命题 2.4。把一级、三级坐标还原时，把其线性消失方程加回理想。

### Conjecture 4.2, p. 18

> **Conjecture 4.2.** Consider the rational map $\gamma:\mathbb P^m\dashrightarrow\mathbb P^{m+s}$ such that
>
> $$\begin{aligned}\gamma:\mathbb P^m\setminus V(z_0)&\longrightarrow\mathbb P^{m+s}\\z&\longmapsto y\quad\text{with } y_i=\begin{cases}z_0^2&\text{if }i=0,\\z_0z_i&\text{if }i\in\{1,\ldots,m\},\\\gamma_i(z)&\text{if }i\in\{m+1,\ldots,m+s\},\end{cases}\end{aligned}$$
>
> where $\gamma_i(z)$ are general homogeneous quadratic polynomials for $i=m+1,\ldots,m+s$. Then the graph of $\gamma$ has degree
>
> $$\deg(\operatorname{graph}(\gamma))=\begin{cases}(m-s+2)2^s-1&\text{if }s<m,\\2^{m+1}-1&\text{if }s\geq m.\end{cases}$$

这里的图次数是双射影次数的**未加权和**。在一般二次图定理中，限制到无穷远的二次型具有期望公共零集余维即可，包含原文的一般二次型。固定 CCD 二次型时，这个条件仍须另证。

### Conjecture 4.3, p. 19

> **Conjecture 4.3.** For $d=4$ and $n\leq12$, the CC degree of the truncation variety $V_{\{2\}}$ is
>
> $$\operatorname{CCdeg}_{4,n}(\{2\})=(m-s+2)2^s-1,$$
>
> where $m=6\binom{n-4}{2}$ and $s=\binom{n-4}{4}$.

物理的指标范围另有 $n\ge4$。一般二次图的两个分支在这里适用；对 $4\le n\le12$ 有 $s\le m$，等号时两个表达式相同。

## Theorem 6.1 and symmetric Hamiltonians

Sverrisdóttir 的 v2 PDF 第 6 节在 (6.1) 前规定 “a generic symmetric matrix of size $2^n\times 2^n$”。第 22 页定理 6.1 对保留等级要求不存在长度大于一的 even partition over $\sigma$，并断言 CC degree 等于 (6.3) 截断指数图的总次数。纯 doubles 取 **Fock 等级** $\sigma=\{(2,2)\}$。两份以上 $(2,2)$ 之和无法成为 $(2,2)$，而任意允许项都保持粒子数，故定理的指数作用在四电子扇区。一般性指复对称矩阵参数空间中的 Zariski 一般点；该次数也适用于其一般实对称参数，但所计根在复数域。[Sverrisdóttir v2, §6, pp. 20–22](https://arxiv.org/pdf/2505.17276v2)

在带符号 Slater 基中令 $U=U_0\oplus U_2$ 为参考与双激发坐标空间，$D=U_4$ 为四激发空间，$L=U\oplus D$。所有不保留的粒子数扇区以及本粒子数扇区中的奇数级都在 $L$ 的坐标补空间内。截断指数的态完全在 $L$ 中。定理 (6.1) 左端仅用 $U$ 的行，于是任何 Fock 对称矩阵 $H$ 的全部相关参数恰为

$$A=H_{U,U}=A^{\mathsf T},\qquad B=H_{U,D},\qquad (H\psi)_U=A\psi_U+B\psi_D.$$

这些块可独立任选。映射 $\mathrm{Sym}(\mathcal F)\to \mathrm{Sym}(U)\oplus\mathrm{Hom}(D,U)$ 为线性满射：令另一个交叉块等于 $B^{\mathsf T}$、其余自由块任取即得延拓。限制到四电子空间的全部对称矩阵、或限制到 $L$ 的全部对称矩阵，所得参数映射同样满射。符号基变换使用对角 $\pm1$ 同时共轭，对称性与此满射均保持。方程的系数环通过同一块空间分解，扩展参数只添加独立变量；其泛点的零维解代数经纯超越扩域后长度相同。图嵌入 Fock 或缩减后的坐标空间是目标中的线性闭嵌入，一般超平面限制后仍为一般超平面，射影次数逐项保持。由此将定理 6.1 严格应用到删去恒零坐标后的 CCD 方程。

真实分子二体积分、固定自旋或空间对称性进一步约束 $(A,B)$。上述满射论证针对任意对称矩阵，未断言这些物理子族对块参数空间占稠密像。各数为一般复解的代数计数，含重数。
