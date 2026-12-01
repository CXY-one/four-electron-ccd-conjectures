# FGNP 四电子 CCD 论文的作者附件核对

2026-11-30 对照论文 v1 与 v2 的作者书目及附件。两版 HTML 引用同一 Zenodo DOI，作者补充代码在 v1 为参考文献 [12]、v2 为 [14]。论文中的 GitHub 链接指向 arXiv HTML 反馈或 LaTeXML。这个 DOI 在 DataCite 的关联项是 `IsVersionOf 10.5281/zenodo.17912499`。Zenodo 的 versions API 返回一条版本记录 `17912500`，标注出版日期 2025-12-12；API 中该记录的 `updated` 时间为 2026-02-18。研究工作区读取四个作者文件时逐个核验了 API 登记的 MD5；原件可从下列 Zenodo 存档取得。 [v1](https://arxiv.org/html/2602.16580v1) · [v2](https://arxiv.org/html/2602.16580v2) · [作者存档](https://zenodo.org/records/17912500) · [版本查询](https://zenodo.org/api/records/17912500/versions) · [DataCite](https://api.datacite.org/dois/10.5281/zenodo.17912500)

|文件|实际参数、输出和适用范围|
|---|---|
|`CC degree.m2`|`m=3;s=2; K=ZZ/31991`。随机取两个一般二次型，在双坐标中做 $`2\times2`$ 子式理想、对 $`z_0`$ 饱和，输出一次 `degree I` 和两种预测值。脚本没有对所有 $`m,s`$ 的证明，也没有代入四电子十一轨道的物理二次型。|
|`Verify saturation of Q_Js.m2`|默认 $`n=8`$，构造原创物理双激发的 $`Q_J`$，以 Macaulay2 比较齐次化、直接齐次方程和饱和。代码里没有 $`n=11`$ 的运行结果、首项证书、轨道估计或高度证明。|
|`Numerical theorem for n=12.jl`|仅 $`n=12`$，随机切片 500 次。用 `iterator_only=true` 取成功、有限、非奇异的首条路径；残差低于 `1e-9` 后计算复浮点 Jacobian 秩。|
|`Numerical theorem for n=13.jl`|仅 $`n=13`$，随机切片 300 次，每次取首个成功有限根并计算复浮点 Jacobian 秩。|

$`v2`$ 的猜想 2.8、4.2、4.3 的数学地位与这份代码一致。附件中没有覆盖 $`n=11`$ 的严格完全交或 CC degree 证明，也没有覆盖一般 $`m,s`$ 的严格图次数证明。为查找另行发布的代码，GitHub repository API 检索了题名中特有的片段、`"Truncation Variety"` 及 `"Coupled Cluster"` 联合 Faulstich、Neuhaus、Portakal 三个姓氏，均返回零项；该接口检索仓库元数据，无法排除通用仓名里的代码或未索引材料。该检索只覆盖仓库元数据。作者在两版原文可核对的有版本附件由上述 Zenodo 存档给出。[Zenodo 记录与文件清单](https://zenodo.org/api/records/17912500)

对另一项历史比对，BSS 论文作者在 MathRepo 的 “Hamiltonians providing real and non-degenerate solutions” 段落已给出 `Gr(2,4)` 的全实对称实例。`RealWitness` 和 `RealBoundary` 的九实根证书是该已知可达性的独立精确形式化。[BSS 作者补充材料](https://mathrepo.mis.mpg.de/CCdegreeGrassmannian/)
