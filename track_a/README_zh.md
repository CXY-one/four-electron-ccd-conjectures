# 两对四轨道 pCCD 的实根数及其下界

## 问题与范围

四个空间轨道容纳两对电子。取固定参考行列式 `12`。使用实对称、保持 seniority zero 的两体模型，允许任意轨道间配对跃迁积分以及任意对占据间的密度相互作用。这里的参数族允许有符号跃迁，包含任意四位点配对转移模型，可以用实对称的有限维二体算符实现。尚未证明每组参数都来自固定原子核、真实空间轨道和库仑电子排斥积分。

在这个参数族的一个**显式、非空、Zariski 稠密开集**上，原始 pCCD 投影恰有八个不同的复解，实解数的全部可能值是 **2、4、6、8**。每个值占据非空的欧氏开区域。这个结论计数所有实振幅解。要追踪弱耦合物理基态，还需给定耦合路径和对应分支，本文没有赋予这些实根基态标签。一般 M、奇异参数以及固定库仑哈密顿量的实解保证仍待处理。

## 从指数簇到一元方程

取配对行列式基 `(12,23,24,13,14,34)`，四个振幅按 `1→3,1→4,2→3,2→4` 记为 `x₁,x₂,x₃,x₄`。双占轨道间的配对转移算符彼此交换于不相交的轨道，重复占据使相应项为零。作用于参考态时，`T³=0`。逐项展开 `exp(T)|12⟩` 得系数 `(1,x,q(x))`，其中 `q(x)=x₁x₄+x₂x₃`。因 `T²/2` 产生两种配对分配，永久式中的两项均取正号。参考和四个转移行上的左乘 `exp(−T)`，分别保留参考行并将每个转移行减去 `xᵢ` 倍参考行。因此相似变换 pCCD 投影等价于六维波函数前五行的归一化投影特征方程。

平移参考能为零。记占据与虚轨道间的耦合为 `b=(b₁,b₂,b₃,b₄)`，两占据轨道间与两虚轨道间的跃迁积分依次为 `o,v`。设 `Jb=(b₄,b₃,b₂,b₁)`。以 `dᵢ` 表示单次配对转移行与参考行的对角能差。密度相互作用可独立赋值给每种双对占据构型，因而这些能差可独立变化。写作

```text
      [ 0  bᵀ ]         [d₁ v  o  0 ]       [ 0 ]
M  =  [ b  A  ],    A = [ v d₂ 0  o ],  g = [Jb ].
                         [ o  0 d₃ v ]
                         [ 0  o  v d₄]
```

原始投影等价于 `(EI−M)(1,x)ᵀ = g q(x)`，其中 `E=bᵀx`。设 `D=det(EI−M)`、`Y=adj(EI−M)g=(r,y₁,…,y₄)ᵀ`、`F=rD−q(y)`。定义开集 U 的条件如下，均为矩阵参数实多项式的不为零条件。

1. `q(b) ≠ 0`、`disc(D) ≠ 0`、`disc(F) ≠ 0`。
2. `Res(F,D) ≠ 0`、`Res(F,r) ≠ 0`。

`D` 首一五次。`Y=E⁴g+E³(M−tr(M)I)g+…` 给出 `r=2q(b)E³+…` 和 `q(y)=q(b)E⁸+…`，故 `F` 的八次项系数为 `q(b)`。

对任一投影解，若 `D=0`，则 E 为 M 的单特征值 λ。由 `Res(D,F)≠0` 知 `F(λ)=−q(y(λ))≠0`。单特征值处 `adj(λI−M)` 为非零秩一矩阵，其像是实单位特征向量 u 张成的空间，因此 `Y(λ)` 是 u 的非零倍数，且 `uᵀg≠0`。将 u 左乘原始方程，得到 `q(x)=0`，故 `(1,x)` 须为 u 的倍数。这又迫使 `q(y(λ))=0`，矛盾。这个论证对复振幅同样有效，因为实对称 M 的所有特征值与特征空间都有实基。

现在 `D≠0`，Cramer 法则给出 `(1,x)=Y q(x)/D`。其首坐标说明 `r≠0`、`q(x)=D/r`、`x=y/r`，从而 `F(E)=0`。反之，F 的任一根均满足 `Dr≠0`，且 `q(y/r)=D/r`，恢复原始方程。故能量与振幅解一一对应，且该对应尊重复共轭。局部地可以用可逆线性消元并消去 `q` 的辅助变量建立投影系统的局部坐标环与 `ℂ[E]/(F)` 的对应，具体地在 `Dr` 可逆处，方程等价于 `x=y/r` 和 `F=0`。单根给出非退化的孤立振幅解。共计八个。

## 实根数下界

取 M 的实正交单位特征基 `uⱼ`，特征值 `λⱼ` 两两不同。各 `uⱼ` 的编号 0 分量对应参考态，`uⱼ,exc` 表示其余四分量。由谱分解，

```text
Y(λⱼ) = D′(λⱼ) ⟨uⱼ,g⟩ uⱼ,
F(λⱼ) = −D′(λⱼ)² ⟨uⱼ,g⟩² q(uⱼ,exc).
```

条件 `Res(D,F)≠0` 保证五个乘积均非零。设 `Q=diag(0,J/2)`，即参考分量补零的永久式二次型。Q 的迹为零。在正交特征基上计算迹，得到 `Σⱼ q(uⱼ,exc)=tr(Q)=0`。五项全非零就必有正有负。因而 `F(λⱼ)` 有两种符号。F 次数为八，两端极限的符号均为 `sign(q(b))`。选取一个 `F(λⱼ)` 与该符号相反的特征值，介值定理在其左右两侧各给出一个实零点。八个单根中非实根按复共轭成对出现。U 上实根可能的数量仅为 2、4、6、8。

`exact_certificates.py` 在四个整数参数点分别以有理数行列式、GCD 和 Sturm 序列验证 U 的全部条件与四种根数。一个参数点就足以说明 U 为非空 Zariski 开集；参数空间是实仿射十维空间，U 因此稠密。F 首项系数、判别式与两个结式在参数点附近保持非零，实简单根由隐函数定理延续，有限个共轭非实根保持非实。四种根数都有非空实开区域，下界 2 是紧的。

在 U 内，Sturm 符号变化差为充要计数判据。在 U 外出现的 `disc(F)=0`、图坐标消失、谱点相遇或最高次系数消失均需另作分析。例如单纯的重根出现并不足以保证实根数发生变化。此处没有把整个退化零集等同于物理实根碰撞边界。

## 配对模型内一个精确的二实根至四实根折叠边界

固定 `b=(−3,4,−4,−1)`、`o=4`、`v=2` 和 `(d₂,d₃,d₄)=(−5,7,3)`，令 `d₁=T` 从 7 增加到 8。唯一边界参数 `τ` 是 `fold_boundary.json` 内整系数不可约十六次多项式 `simple_degree16` 在 `(631/86,1240/169)` 的唯一零点。以互异振幅计数，区间 `7≤T<τ` 恰有 **2** 个实解，`T=τ` 有 **3** 个，`τ<T≤8` 有 **4** 个。在 τ 处恰有一个实二重根，右侧一对实解向左通过 τ 时合并并变为复共轭。这是一条指定配对哈密顿量参数路径上的实振幅边界，尚未将发生变化的根识别为基态分支。

在这条路径上，F 的首项系数恒为 −13。`python fold_boundary.py` 在 `ℚ[T,E]` 中由原始矩阵重新求 D、Y、F，验证 `disc_E(F)` 等于非零常数乘以一个四次因子的平方和上述十六次因子两者的乘积。Sturm 计数证明四次因子在 `[7,8]` 无根，十六次因子只有这一个单根。`Res_E(F,r)`、`Res_E(F,D)`、`disc_E(D)` 在整段均非零，因而所有有限消元根包括折叠点都对应归一化的 pCCD 振幅。在 7、8 两个端点的八次多项式用 Sturm 精确计数分别给出 2、4；连续参数且无判别式零点的每个子区间内实单根数保持不变。

对 F 和 `F_E` 做子结式计算。常数子结式模十六次因子为零。一次子结式在商域内为 `A(T)E+B(T)` 且 `A(τ)≠0`，所以仅有一个重根 `E*=−B(τ)/A(τ)`。两系数实，故 E* 为实数。证书将 F、`F_E`、`F_EE`、`F_T` 同时在此代数点准确求值，前两项为零，后两项非零。隐函数定理给出 `T(E)`，并有 `T′(E*)=0`、`T″(E*)=−F_EE/F_T≠0`。结合两侧根数，τ 是局部极小值。这是二次折叠；其他六个复根单且在局部延续，另外两个实根得以保留。参数处的退化属于振幅解，因为归一化函数 `x=y/r` 在这里正则，能量也由振幅唯一决定。该结果通过有理子结式及 Sturm 脚本复核，属于书面证明范围。

`../lean/FoldParameter.lean` 单独核验参数必要条件。显式验证十六次因子在 `[7,15/2]` 上严格递减，在 `[15/2,8]` 为负，四次因子在整个 `[7,8]` 为正。由介值定理和上述符号可得 τ 的存在、唯一性及隔离区间。`energy_slope_coefficient` 在指定八次消元多项式上核验沿 E 的精确一次项。`energy_bezout` 以整系数二元多项式证书核验 `U F+V F_E=c·quartic²·Delta`；`collision_parameter_unique` 因而将 `[7,8]` 内所有实临界能量的参数锁定在 τ。F 从变参矩阵行列式的生成、τ 处临界能量的实际存在、二阶非退化以及两侧根数的证明见 `fold_boundary.py`。复现 Lean 必要性证书可运行 `python generate_lean_fold.py`。

## 检查和复现

从本目录运行 `python probe_energy.py`、`python probe_energy.py --samples 180000 --out scan_extended.json`、`python exact_certificates.py` 及 `julia --startup-file=no verify_hc.jl`。Python 探针使用固定随机种子 1904，整数采样区间在源码内，矩阵维数和取值范围使 int64 运算保有足够余量。扩展扫描对降次、数值根间距小的点进行过滤，剩余 163625 个参数点的数值分布是 `2:19508, 4:37691, 6:77024, 8:29402`。数值分布不用于普适下界证明。

四个明确整数见 `scan.json`。`verify_hc.jl` 从原始四个振幅残差运行总次数同伦及 `certify`，各点均得到八个互异认证解，实与非实分类均成功。`Groebner.jl` 对每个四元有理系统给出十个基元素（七个二次、三个三次）。`Nemo.jl` 行列式与 GCD 独立验证八次消元。`exact_certificates.json` 保存精确消元系数、无穷端的 Sturm 符号和有理隔离区间。四种实根数中，达到下界的 2 实根例子已完成原始振幅投影到根计数的独立 Lean 证明。

## 物理 pCCD 紧性见证的 Lean 覆盖

`../lean/PhysicalCCD.lean` 以 `pairExcite` 给出六个配对行列式上的簇激发，证明 `excite_cubed` 在所有输入态为零。`Original` 取 `exp(−T) H exp(T)` 作用在参考态上的能量行与四个配对转移行。经 `ket_formula` 与 `original_iff` 推出非线性归一化投影，再通过 Bézout 和 Cramer 等式在核内给出 `original_solution_iff`。`../lean/PhysicalRoots.lean` 使用确切有理 Bernstein 系数符号和导数单调性，证明该八次消元式只有两个实根，隔离区间分别为 `(-1/4,-1/5)` 与 `(26/5,21/4)`。`physical_two_real` 从原始变换哈密顿量方程出发，证明恰有两个互异实能量–振幅组且该模型所有复解的显式一阶投影方程核为零。`physical_homogeneous_boundary_zero` 在参考坐标为零的齐次有限能量方程上排除非零代表元。`python generate_lean_physical.py` 从原矩阵重新生成消元、边界和切向证书；编译及公理日志见 `physical_audit.log`。族的一致下界、其余三个根数及折叠存在性由书面证明与精确脚本支持；下文的 FoldParameter 模块还验证边界参数隔离及必要性。

## 与对称哈密顿量 CCS 问题的关系

BSS《Coupled Cluster Degree of the Grassmannian》的定理 2 给出 `Gr(2,4)` 的 CC degree 为 9。其备注 6 希望在一般情形找出使所有解实而非退化的对称哈密顿量。作者自己在 2023 年 MathRepo 补充材料的 “Hamiltonians providing real and non-degenerate solutions” 节明确给出了 `(2,4)` 的对称整数矩阵及求解代码。因此**这个有限参数存在命题已知**。本项目使用另一个矩阵作独立形式化验证，可以作为 Lean 方法学的辅助例子。[作者项目页](https://mathrepo.mis.mpg.de/CCdegreeGrassmannian/) [作者原代码](https://mathrepo.mis.mpg.de/_downloads/d1ebca2a60809441d699098409e2a482/9real_sols.jl)

本项目的矩阵从上面的 8 实根例子出发，在参考与双配对转移构型间加入实对称矩阵元 `1/2`，得到 `g₀=1/2`。这项跨四电子的直接矩阵元超出了上面的两体 pCCD 模型。取 Plücker 坐标 `W=(p₁₂,p₂₃,p₂₄,p₁₃,−p₁₄,p₃₄)`，则关系为 `W₀W₅=W₁W₄+W₂W₃`。在 W 中使用先前矩阵并将 `g₀` 改为 `1/2`，在无符号 Plücker 坐标中相应地作一次对角符号共轭。全部矩阵元列在 `exact_certificates.json`。

消元式 2F 自高次至常数系数为 `[1,16,−296,−4589,24776,360666,−515036,−7456845,−2206789,−56688]`。首一九次，全部九个根实且简单，两处结式均非零。每一个根由有理符号端点隔离，恢复为一个非退化实振幅解。项目化截断方程不能凭 Cramer 归一化无条件排除参考坐标零的额外点。若前五坐标非零且参考坐标为零，`D=0` 被同样的谱点论证排除，`D≠0` 则公共参考零蕴含 `r=F=0`，被结式排除。若前五坐标全零（纯双转移坐标），无有限 E 能满足投影特征方程，因为 `g≠0`。仅在前五坐标全零时，裸矩阵二乘二子式会恒零；裸子式的这个固定基点不计作归一化 CC 解。更高维、整个图退化构造以及全部轨道数上的对称全实问题仍需证明。

## 先行工作核对

检索记录保存于 `author_arxiv_index.json` 和 `literature_search.json`。以下区分了已经做过的模型、方法、定理与本目录的结果。

- Borovik、Sturmfels、Sverrisdóttir，定理 2、例 8、备注 6 及作者项目页。复次数和 `(2,4)` 对称哈密顿量达到九个非退化实根均为已有结论。作者代码可从下列 MathRepo 补充材料获取。本项目的 Lean 辅助证书不能用于声称解决一个此前未解的 Grassmannian 特例。[论文](https://arxiv.org/abs/2310.15474) [补充材料](https://mathrepo.mis.mpg.de/CCdegreeGrassmannian/)
- Faulstich、Sturmfels、Sverrisdóttir，《Algebraic Varieties in Quantum Chemistry》，例 6.6 已为 `Gr(2,4)` 的对称低秩矩阵使用 Cramer 法则计数，并给出泛型秩依赖的复根个数。本文的一元消元沿用这一方法。迹论证、两体结构化族八次降阶和四种实根数才是本目录中的不同内容。[arXiv:2308.05258](https://arxiv.org/abs/2308.05258)
- Kossoski 等，固定 HF 轨道的直线 H₄。正文 Fig. 3–4 附近明确给出两组实 pCCD 解分别在约 1.7 和 3.3 bohr 合并成复共轭对。本文没有把这项现象作为发现。出版商对补充 PDF 的直接请求返回 403，其正文与本目录证明的量词不同。[arXiv:2104.03746](https://arxiv.org/abs/2104.03746) [DOI](https://doi.org/10.1021/acs.jctc.1c00348)
- Henderson 等已研究吸引配对强耦合时 pCCD 出现复能量；《Pair extended coupled cluster doubles》使用 40 位点半填充模型。获得的根和物理分支的失稳不同于这里四轨道的全根计数。[arXiv:1403.6818](https://arxiv.org/abs/1403.6818) [arXiv:1503.04878](https://arxiv.org/abs/1503.04878)
- Csirik、Laestadius 通过 Brouwer 度及 Kowalski–Piecuch 同伦分析截断 CC 的条件存在性。Hassan、Maday、Wang 研究连续和离散 CC 解及局部适定性，其中离散秩截断的结果使用谱与小量条件。上述工作与十参数的全根计数所用条件不同。[arXiv:2303.15106](https://arxiv.org/abs/2303.15106) [arXiv:2311.00637](https://arxiv.org/abs/2311.00637)
- 2023 年 Faulstich 等文讨论 CC 的同伦跟踪。2024 年 Faulstich、Sverrisdóttir 对 LiH 等分析 CC 根数及判别式穿越。2026 年《On the Coupled Cluster Doubles Truncation Variety of Four Electrons》处理完整四电子 CCD，表 1 区分实振幅及实能量，且不同 Be+H₂ 几何报告不同实根数。2026 年 spin-adapted CC 工作中的 RCCD 与这里 seniority-zero 成对转移截断的参数空间不同。[arXiv:2306.13299](https://arxiv.org/abs/2306.13299) [arXiv:2405.12238](https://arxiv.org/abs/2405.12238) [arXiv:2602.16580](https://arxiv.org/abs/2602.16580) [arXiv:2601.16646](https://arxiv.org/abs/2601.16646)

Feigin 的截断 Grassmannian 工作讨论图与多面体几何。Kossoski 的历史文献链还指向 Živković、Monkhorst、Jankowski、Kowalski 和 Piecuch 的早期论文。本目录尚未逐篇完成历史全文和补充资料比对，因此十参数 pCCD 的紧下界和单参数折叠只能主张数学上的书面证明，其优先权和独立发表价值有待核实。公共资料已直接排除把本目录的 CCS 九实根存在命题列为新定理。

## 九实根例子的 Lean 验证

上述十参数 pCCD 族的迹下界及四种实根数属于书面证明。对称 CCS 实例另有 Lean 4.19.0 端到端证明，见 `../lean/RealWitnessAlgebra.lean`、`RealPolynomial.lean`、`RealRoots.lean`、`RealWitness.lean` 和 `RealBoundary.lean`。`ProjectedMatrix` 用原始实对称整数矩阵 `twiceH=2H`、固定在 1 的参考坐标、Plücker 二次式和矩阵行的有限求和定义输入。显式证明 `twiceH_symmetric`。定理 `symmetric_all_real_nondegenerate` 从这些定义出发给出 `Fin 9` 到实解的单射，证明其像恰好覆盖全部复解，并证明每一个雅可比的核仅含零向量。`odd_residual_is_linear` 与 `tangent_iff_kernel` 直接验证六个实际残差沿任意直线的奇次部分，使显式切向方程与原始残差的一阶系数相接。证明中对每个实能量通过有理数端点与介值定理定根，再用根多重集的九次上界排除所有额外复根。

`RealBoundary.lean` 处理参考坐标为零的齐次有限能量投影，证明只有零代表元。定理 `graph_projection_has_no_boundary` 还从图参数化的消失理想定义排除了 BSS 图上的整个边界。若所有保留坐标都为零，则 `W₅≠0`。在二次数 `(1,1)` 上，图恒有 `ξ₀ W₅=ξ₁ W₄+ξ₂ W₃`，因为它在归一化图及其两个独立标量倍数上由 Plücker 式成立，代入消失理想定义即得。故此点必须有 `ξ₀=0`，而 `(HW)₀=W₅/2≠0`，不可能与 ξ 成比例。其他保留坐标非零的边界只能给出齐次有限能量投影，已由 `homogeneous_projection_has_no_boundary` 排除。

`python generate_lean_witness.py` 可重新生成精确消元与雅可比证书模块。`lake --wfail build RealWitness` 的实际审计见 `lean_witness_audit.log`；主定理及中间命题仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。
