# 四电子耦合簇双激发（CCD）：完全交、正规性与精确 CC Degree

> **完整证明 Faulstich–Galgano–Neuhaus–Portakal（[arXiv:2602.16580v2](https://arxiv.org/abs/2602.16580v2)，2026 年 11 月 19 日）提出的猜想 2.8、4.2 与 4.3 全部情形。**
> 结合复代数几何书面证明、**194 项 Lean 4.19.0 机器认证证书**（零 `sorry`，仅用标准三公理）及一键可复现的 Python / Julia 验证脚本。

[English Main Guide (`README.md`)](README.md) · [十二轨道完整证明 (`n12/PROOF_ZH.md`)](n12/PROOF_ZH.md) · [八维全部秩层证明 (`n12/mixed/PROOF.md`)](n12/mixed/PROOF.md) · [十一轨道与一般图证明 (`track_b/PROOF_ZH.md`)](track_b/PROOF_ZH.md) · [原文逐字核对 (`docs/SOURCE_AUDIT.md`)](docs/SOURCE_AUDIT.md) · [构建与审计记录 (`verification/SUMMARY.md`)](verification/SUMMARY.md)

---

## 一、这个问题在研究什么？（通俗导读）

在量子化学中，**耦合簇方法（Coupled Cluster, CC）** 把维度指数爆炸的线性薛定谔方程，压缩成一组变量少得多、但变成高次多元多项式方程组的非线性方程。其中只保留双激发的 **CCD** 是核心骨架之一，而 **4 个电子（ $`d=4`$ ）** 则是 CCD 第一次真正出现非线性（ $`T_2^2 \ne 0`$ 产生二次四激发项）的最小非平凡世界。

在 2026 年 11 月 19 日更新的预印本 [arXiv:2602.16580v2](https://arxiv.org/abs/2602.16580v2)（简称 FGNP）中，作者证明了当自旋轨道数 $`n \ge 13`$ 时四电子 CCD 截断簇不再是完全交，对小规模情形（ $`n \le 10`$ ）做了数值验证，并明确留下了三条公开猜想：

1. **猜想 2.8（完全交判定）**：四电子 CCD 截断簇 $`V_{\lbrace 2\rbrace}`$ 由 $`s = \binom{n-4}{4}`$ 个四激发二次方程（以及恒零的奇激发线性方程）构成完全交，**当且仅当 $`n \le 12`$**；
2. **猜想 4.2（一般二次映射图次数）**：对 $`m`$ 变元上 $`s`$ 个一般齐次二次型，有理映射 $`[1:z] \mapsto [1:z:\gamma(z)]`$ 的图的总射影次数为 $`(m-s+2)2^s - 1`$（ $`s < m`$ ）或 $`2^{m+1} - 1`$（ $`s \ge m`$ ）；
3. **猜想 4.3（精确复解数 CC degree）**：对所有 $`4 \le n \le 12`$，一般对称哈密顿量下四电子 CCD 方程的复数解总数（含重数）恰好为

   ```math
   \mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace) = (m - s + 2)2^s - 1, \qquad m = 6\binom{n-4}{2},\quad s = \binom{n-4}{4}.
   ```

### 本仓库证明的主结果

结合 FGNP 命题 2.7 对 $`n \ge 13`$ 的反向定理，**本项目完整覆盖并证明了猜想 2.8、4.2 与 4.3 的全部适用范围**：

| 自旋轨道数 $`n`$ | 虚轨道数 | 双激发变量 $`m`$ | 四激发二次方程 $`s`$ | 射影截断簇次数 | 一般对称哈密顿量复解数 $`\mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace)`$ | 证明状态 |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $`4 \le n \le 10`$ | $`0 \dots 6`$ | $`0 \dots 90`$ | $`0 \dots 15`$ | $`2^s`$ | $`(m-s+2)2^s - 1`$ | 原文验证小情形；本项目统一严格证明 |
| **$`n = 11`$** | **7** | **126** | **35** | **$`2^{35}`$** | **$`3\,195\,455\,668\,223`$** | **本仓库证明**（素理想完全交、正规、奇异集余维 $`\ge 6`$ ） |
| **$`n = 12`$** | **8** | **168** | **70** | **$`2^{70}`$** | **$`118\,059\,162\,071\,741\,130\,342\,399`$** | **本仓库证明**（素理想完全交、正规、奇异集余维 $`\ge 2`$ ） |
| $`n \ge 13`$ | $`\ge 9`$ | $`\ge 216`$ | $`\ge 126`$ | 非完全交 | — | 原文命题 2.7 已证否定方向 |

> **适用口径说明**：$`\mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace)`$ 计数的是 Zariski 一般对称哈密顿量下的复数解总数（含重数），衡量 CCD 多项式方程组的内在代数复杂度。具体分子的真实库仑积分哈密顿量因受对称性和积分结构约束，实际解数可能不同。关于从完整 Fock 空间对称矩阵约化到偶激发块的严格说明，见 [docs/SOURCE_AUDIT.md](docs/SOURCE_AUDIT.md)。

---

## 二、证明是如何做出来的？（三步核心思路）

### 第 1 步：把四激发化为双线性外积和
记虚轨道空间 $`V = \mathbb{C}^{n-4}`$，把六个占据双激发块拆成两组三元组 $`A, B \in (\Lambda^2 V)^3`$。由 $`e^{T_2}\Phi_0 = (1 + T_2 + \tfrac{1}{2}T_2^2)\Phi_0`$ 直接导出四激发向量为

```math
Q(A, B) = \sum_{h=1}^{3} A_h \wedge B_h \in \Lambda^4 V.
```

固定 $`A`$ 时，线性映射 $`L_A(B) = Q(A, B)`$ 降秩当且仅当存在非零余向量 $`\alpha \in (\Lambda^4 V)^* \cong \Lambda^{n-8} V`$ 满足 $`A_1, A_2, A_3 \in \ker F_\alpha`$，其中 $`F_\alpha(p,q) = \mathrm{vol}(\alpha \wedge p \wedge q)`$ 是 $`\Lambda^2 V`$ 上的对称配对。

### 第 2 步：用群轨道几何封杀无穷远处的“隐藏分支”
要排除 $`V_{\lbrace 2\rbrace}`$ 在无穷远（ $`u=0`$ ）藏有额外分支，核心是证明仿射零纤维 $`Z = Q^{-1}(0)`$ 具有精确余维 $`s`$（即 $`\dim Z = m - s`$ ）：

* **$`n = 11`$（ $`V = \mathbb{C}^7`$，$`\Lambda^3\mathbb{C}^7`$ 的有限轨道）**：
  $`\mathrm{GL}_7(\mathbb{C})`$ 在 $`\Lambda^3\mathbb{C}^7`$ 上仅有 **9 条非零轨道**（Djoković 1983）。逐条计算配对秩 $`r`$ 与轨道维数 $`t`$（全部 **18 个矩阵秩已由 Lean 4 认证**），得到关联集维数 $`\dim Y = 57`$，从而所有降秩层上的零纤维维数至多 $`86 < 91 = 126 - 35`$（足足有 5 维余量！）。这直接给出 $`Z`$ 不可约、正则序列、素理想与正规性，并通过局部化参数系传递到所有 $`4 \le n \le 11`$。

* **$`n = 12`$（ $`V = \mathbb{C}^8`$，$`\Lambda^4\mathbb{C}^8`$ 的临界刀刃）**：
  此时 $`\mathrm{GL}_8(\mathbb{C})`$ 有无穷多条轨道（ $`\dim \mathrm{GL}_8 = 64 < 70`$ ），必须把所有连续模参数与特殊参数降秩一并压住：
  1. **Vinberg 商映射 + 齐次 Noether 正规化**：利用 $`\mathbb{Z}/2`$-分次李代数 $`\mathfrak{e}_7 = \mathfrak{sl}_8 \oplus \Lambda^4\mathbb{C}^8`$（Vinberg 1976；Antonyan 1981 / Oeding 2023），证明秩层 $`X_r = \lbrace \tau : \mathrm{rank}\,F_\tau \le r\rbrace`$ 的任意不可约分支 $`C`$ 都满足 $`\dim C \le d_r + k_r`$。其中 $`d_r`$ 取自全部 **94 个幂零轨道**，$`k_r`$ 由 7 维 Cartan 子空间上 7 个矩阵的同时对角化与 **276 种重数模式**枚举给出（均已在 Lean 4 认证）。这一步瞬间证明了**所有 $`r \ne 14`$ 都严格满足 $`\dim X_r < 3r`$**！
  2. **攻克唯一临界秩 $`r = 14`$**：在 $`r=14`$ 处初步上界为 $`42+1=43`$，比 $`3 \times 14 = 42`$ 仅多 1 维。利用对称行列式簇切空间上界 $`\dim T_\tau X_{14} \le 70 - \dim(K \wedge K)`$，在两个临界幂零轨道（#14 与 #17）处构造了行列式为 $`\pm 1`$ 的 $`28 \times 28`$ 核外积子式（**已在 Lean 4 认证**），把切维数死死压在 $`\le 42`$，从而证明 $`\dim X_{14} = 42`$，且唯一 42 维分支就是支撑在某七维超平面内的四向量锥 $`H`$。
  3. **仿射零纤维分裂为两支，射影截断簇却依然不可约且正规！** 超平面锥确实在仿射零纤维 $`Z = Q^{-1}(0)`$ 中制造了**第二个 98 维分支** $`Z_{\mathrm{hyperplane}}`$，但 $`Z`$ 的总维数依然恰为 **98**！齐次化到 $`u y_J = Q_J(x)`$ 后，边界 $`u=0`$ 的射影维数至多 $`98 + 70 - 1 = 167 < 168`$，**依然藏不下任何额外分支**，因此 $`V_{\lbrace 2\rbrace} \subset \mathbb{P}^{238}`$ 仍是不可约、约化的素理想完全交（次数 $`2^{70}`$ ）。进一步在 $`Z_{\mathrm{hyperplane}}`$ 上给出显式整系数光滑点（内向与横向 Jacobian 各满秩 35、合计满秩 70，见 [n12/hyperplane_point.json](n12/hyperplane_point.json)），由 Serre 判据 $`R_1 + S_2`$ 证明 **$`V_{\lbrace 2\rbrace}`$ 及其齐次坐标环均正规**。

### 第 3 步：推出一般二次图的全部射影次数 $`g_i = 2^{\min(i,s)}`$
对任意 $`m`$ 变元上满足期望公共零集余维的 $`s`$ 个齐次二次型，用 $`(m-i, i)`$ 个一般超平面切其图闭包，经线性行化简后化为一般仿射 $`r`$-平面（ $`r=\min(i,s)`$ ）上的 $`r`$ 个在无穷远无公共零点的二次方程，由 Bézout 与 Bertini 横截性即得 $`g_i = 2^{\min(i,s)}`$（证明 **猜想 4.2**）。结合 Sverrisdóttir 定理 6.1（[arXiv:2505.17276v2](https://arxiv.org/pdf/2505.17276v2)），求和即得 $`4 \le n \le 12`$ 的全部 $`\mathrm{CCdeg}_{4,n}(\lbrace 2\rbrace)`$（证明 **猜想 4.3**）。

---

## 三、诚实核验边界：Lean 4 证明了什么 vs 书面证明承担了什么？

> **重要说明**：$`n=11, 12`$ 的主代数几何定理是**“高阶代数几何书面证明 + Lean 4.19.0 机器认证有限证书”**的组合，**不是**把轨道分类穷尽性、Noether 正规化、Krull 维数、Serre 正规性或 Bézout 定理全部端到端形式化进了 Lean 4。相对地，赛道 A 中两对四轨道 pCCD 的两实根见证（`PhysicalCCD.lean`）则是从原始 $`e^{-T}He^T`$ 方程出发的 **100% 端到端 Lean 4 证明**。

整个 Lean 工程包含 **25 个 `.lean` 文件、194 项经审计的声明**，在 `Lean 4.19.0` + `mathlib v4.19.0` 下以 `lake --wfail build` 零警告、零 `sorry` 通过，仅依赖三个标准公理（`propext`, `Classical.choice`, `Quot.sound`）。

| 环节 | Lean 4.19.0 已机器核验 | 书面证明或外部精确计算 |
| :--- | :--- | :--- |
| **截断指数与对偶关联** | $`T_2^3=0`$、四激发带符号外积和 $`Q=\sum_{h=1}^3 A_h\wedge B_h`$、对偶湮灭等价性、纤维秩零化度（`CCDDegrees.lean`、`CCDIncidence.lean`） | 与标准 Slater 行列式外代数符号约定的等同 |
| **$`n = 11`$（七维虚轨道）** | 9 条非零轨道的全部 18 个矩阵秩（`OrbitRanks.lean`）、整系数满秩右逆切片（`CCDSlice.lean`），以及物理四激发有序索引表到配对矩阵的逐项桥接（`OrbitBridge.lean`） | Djoković 轨道分类的穷尽性与轨道几何 |
| **$`n = 12`$（八维虚轨道）** | 全部 94 个幂零标准型的配对矩阵秩（`NilpotentTwelve*.lean`）、Cartan 同时对角化、276 种参数重数上界，以及 #14 / #17 处 $`\det=\pm 1`$ 核外积子式（`N12Cartan.lean`） | Antonyan–Oeding 表 10 完备性（全部 94 个微分轨道维数由 `python-flint` 独立复现）、Vinberg 商映射、齐次 Noether 正规化、切空间估计、超平面光滑点（`n12/hyperplane_point.py`） |
| **完全交、正规性与 CC degree** | $`n=11, 12`$ 的整数求和闭式（`CCDDegrees.lean`） | 主理想/高度定理、Cohen–Macaulay 素理想、Serre $`R_1+S_2`$、Bézout/Bertini 切片、Sverrisdóttir 定理 6.1 与对称块满射 |
| **伴随赛道 A（pCCD 实解）** | 从原始 $`e^{-T}He^T`$ 投影到恰有两个实能量–振幅解的 **100% 端到端证明**（`PhysicalCCD.lean`、`PhysicalRoots.lean`）；折叠参数唯一隔离与 Bézout 必要条件（`FoldParameter.lean`） | 十参数一般实根下界（ $`\ge 2`$ ）、折叠处二重根存在性与两侧 Sturm 实根计数 |

详细日志见 [verification/SUMMARY.md](verification/SUMMARY.md)、[verification/axioms.txt](verification/axioms.txt) 和 [verification/lean-build.log](verification/lean-build.log)。

---

## 四、目录导航与一键复现

* `n12/`：十二轨道临界边界完整证明（[英文版 PROOF_EN.md](n12/PROOF_EN.md) · [中文版 PROOF_ZH.md](n12/PROOF_ZH.md)）、八维全部秩层英文证明（[mixed/PROOF.md](n12/mixed/PROOF.md)）、94 个幂零轨道及正规性光滑点证书；
* `track_b/`：十一轨道及 $`4 \le n \le 11`$、一般二次图（猜想 4.2）完整证明（[英文版 PROOF_EN.md](track_b/PROOF_EN.md) · [中文版 PROOF_ZH.md](track_b/PROOF_ZH.md)）；
* `docs/`：FGNP v2 三条猜想逐字 TeX 摘录与对称哈密顿量约化说明（[SOURCE_AUDIT.md](docs/SOURCE_AUDIT.md)）、完整参考文献（[REFERENCES.md](docs/REFERENCES.md)）；
* `lean/`：自包含的 Lean 4.19.0 形式化工程（25 个源文件）；
* `track_a/` 与 `track_c/`：伴随研究结果（见下文）。

**一键复现**（需安装 Python 3.10、Julia 1.11.9 与 `elan`/`lake`）：

```bash
python reproduce.py                  # 依次复现 Python、Julia 与 Lean 4 全部检查
python reproduce.py --only python    # 仅跑 Python (FLINT/SymPy) 精确证书
python reproduce.py --only julia     # 仅跑 Julia (HomotopyContinuation/Groebner/Nemo)
python reproduce.py --only lean      # 仅编译 Lean 4 工程并运行 194 项公理审计
```

---

## 五、伴随赛道成果（独立于主定理）

* **赛道 A · 两对四轨道 pCCD 实解谱与折叠边界**（[track_a/README_zh.md](track_a/README_zh.md)）：
  在十参数实对称 seniority-zero 配对模型的显式稠密 Zariski 开集上，利用永久式二次型迹为零证明 8 个复解中**至少有 2 个实解**，且可达实解数恰为 **$`\lbrace 2, 4, 6, 8\rbrace`$**；并给出一条 $`7 \le T \le 8`$ 单参数路径上由 16 次不可约整系数多项式锁定的精确二次折叠点（不同实振幅解数 $`2 \to 3 \to 4`$，未区分碰撞分支是否为物理基态）。
* **赛道 C · BSS 猜想 14(2) 有限次数探针与原文附件核查**（[track_c/REPORT_ZH.md](track_c/REPORT_ZH.md)、[track_c/ccd_supplement/REVIEW_ZH.md](track_c/ccd_supplement/REVIEW_ZH.md)）：
  复现 $`(3,6)`$ 在 $`\mathbb{Q}`$ 与 $`\mathbb{F}_{32003}`$ 的完整无平方首项（132 个最小生成元），并在 $`(3,10)`$ 扫至 3 次确认全部最小首项无平方（同时观察到图理想与 toric 理想在 2、3 次已出现首项对称差）。另已核查 FGNP Zenodo 附件，并确认 BSS 作者补充材料早已给出 $`\mathrm{Gr}(2,4)`$ 的九实根对称例（本项目 `RealWitness` 仅作独立对照）。

---

## 六、参考文献、AI 辅助声明与许可证

* 参考文献与原始代码链接：[docs/REFERENCES.md](docs/REFERENCES.md)
* 第三方数据归属与 AI 辅助声明：[NOTICE.md](NOTICE.md)（联系邮箱：`CAOXIANYUE2020@gmail.com`；**GPT-6.2 Astra** 完成了完整证明推导、证书生成与 Lean 4 形式化；**Gemini 4 Neon** 负责选题调查、文献核查与证明独立复核；人类仅负责提出想法、提供 API token 与协调工作；本项目尚未经过独立同行评议）
* 许可证：本项目原创证明、代码与 Lean 文件采用 [MIT License](LICENSE) 开源。
