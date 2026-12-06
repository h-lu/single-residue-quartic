# Lean 动力系统资料库

更新：2026-12-05（北京时间）。覆盖正式发表论文、公开预印本、代码仓库与经验证的其他证明器范例。收录 48 项（目录 v2）。CSV 用于按主题、类型、核查级别筛选；本页供阅读和搜索。

**使用原则：**“本地编译通过”仅说明相应 Lean 声明在固定环境中可消解，不等于已经在我们的定理里用上。“已核源码”不等于全库编译或公理审计；论文自述和检索索引单列。现有 RK、水滴与两篇 Liénard 核对过的 Lean 版本为 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。不为搬单个引理贸然升级工具链。

## 按问题找入口

- **实际轨道、参数依赖和截面：**先看自己的水滴、两篇 Liénard 和 RK 旧工作，再用 Mathlib ODE、隐函数和区间积分补缺。
- **双留数的真实零点：**Mathlib 的复 Jensen 计数可以直接检验接口，Sturm 可以参考来核实多项式窗口。把复零点界转成所选实返回支的界，仍是研究本身。
- **RK 阶条件与有限区间证书：**ButcherOrder 和 SSPLean 分别负责树阶代数与有非负限制的系数界。Isabelle AFP 是真实 Poincaré 截面和变分传播的对照；Lean 数值先用已带的 LeanCert。
- **空间 PDE：**优先看 BlowupZoo 怎样把解析估计、谱与有限证书接到完整 PDE 陈述；不要把其模型或有限维结论搬成我们原入口的结果。

## 快慢系统与 ODE

- **Mathlib 隐函数定理** (Lean 基础库；本地编译通过)。[源码/项目](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean)
  **可看：**ContDiffAt.contDiffAt_implicitFunction；阶段方程的局部光滑解。**边界：**必须证明相应导数可逆，并匹配论文所用的解支；点态结果不是全参数一致估计。
- **Mathlib 区间积分** (Lean 基础库；本地编译通过)。[源码/项目](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean)
  **可看：**intervalIntegral.integral_eq_sub_of_hasDerivAt；两点差与线段积分。**边界：**需证明整段可用及导数可积；不代替实际导数界。
- **Mathlib 离散 Grönwall** (Lean 基础库；本地编译通过)。[源码/项目](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/DiscreteGronwall.lean)
  **可看：**discrete_gronwall_prod_general；逐步误差的变系数乘积估计。**边界：**仍需具体乘积衰减、停步和高斯加权求和。
- **Yin–Kudryashov：Banach 流形上的积分曲线与流** (arXiv + Lean；已核论文与库入口)。[论文/文档](https://arxiv.org/abs/2602.13247) · [源码/项目](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE)
  **可看：**PicardLindelof、ExistUnique、Gronwall；流存在唯一及比较。**边界：**不是现成的任意高阶参数变分、穿越或慢流形证明。
- **Prytula：actor–critic 快慢约化** (arXiv + Lean；论文给出源码入口)。[论文/文档](https://arxiv.org/html/2604.13259v1#S1) · [源码/项目](https://codeberg.org/VladP/actor-crit-in-recsys)
  **可看：**不变图、路径跟踪、一致余量、吸引子极限。**边界：**基于收缩，不能搬到非正常双曲折点；Codeberg API 已确认仓库存在，本轮未本地复跑。
- **Hadamard–Perron 形式化题** (Lean 基准题；范围已核)。[论文/文档](https://lean-lang.org/eval/problems/stable_unstable_manifolds/)
  **可看：**局部稳定/不稳定集合，与光滑流形陈述的区别。**边界：**不是一套已完成的 C¹ 稳定流形或 Fenichel 库。
- **Tau Ceti** (Lean 扩展库；固定依赖已核)。[论文/文档](https://taucetiproject.org/) · [源码/项目](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f)
  **可看：**水滴已用；查参数微分、隐/逆函数和分析模块。**边界：**此处只核过水滴依赖版本；按声明查接口，不整体升级 RK。
- **DLN 动力学** (Lean 项目；已核项目说明)。[论文/文档](https://github.com/formalisation/dln-dynamics-formalisation/blob/main/PROGRESS.md) · [源码/项目](https://github.com/formalisation/dln-dynamics-formalisation)
  **可看：**矩阵多项式向量场、连续流唯一性、模型专用不变性。**边界：**存在依赖所选模型的假设；不是一般图变换库。

## 极限环、返回映射与零点

- **我们的单曲边水滴** (既有 Lean；已核声明)。[源码/项目](https://github.com/h-lu/hilbert-numbers-single-edge-quartic-lower-bound)
  **可看：**CompactFlights、ReturnVariation.uniform_first_variation；真实首次命中与归一化返回差。**边界：**与 RK 使用同一锁定 Mathlib；只抽通用部分，不照搬水滴能量几何。
- **我们的稀疏 Liénard** (既有 Lean；已核声明)。[源码/项目](https://github.com/h-lu/sparse-lienard-limit-cycles-public)
  **可看：**PhysicalParameterFlow、AnalyticReturn、CompactBrackets；参数变分和横截命中。**边界：**场的仿射多项式依赖和实际截面需重新对齐。
- **我们的经典 Liénard** (既有 Lean（自有）；已核声明)。
  **可看：**ClassicalLienard.Returns：Windows.root、Windows.persist_family。**边界：**同一锁定 Mathlib；不把 Liénard 特定假设视作一般 ODE 定理。
- **我们的双边四次构造** (既有 Lean；已核项目依赖)。[源码/项目](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound)
  **可看：**formalization/lean；水滴的依赖；对照复积分和显式构造。**边界：**尚未确认可直接用于一般折点的声明。
- **我们已有的 RK 形式化** (既有 Lean（自有）；已核声明)。
  **可看：**CircleFlowSecant、SectionVariation、A02 同一输出点递推。**边界：**固定算例或有条件代数式，不冒称定理 A 已形式化。
- **OpenAI：五次 Liénard 两环上界** (公开预印本 + Lean；已核实际证明入口)。[论文/文档](https://github.com/openai/math/blob/main/lean/docs/143.md) · [源码/项目](https://github.com/openai/math/blob/main/lean/OAI/Analysis/LienardCycles/Main.lean)
  **可看：**实际证明入口 main；周期轨隔离、上界和达到性。**边界：**仅五次及以下；ComparatorChallenges 是对照题面，不是实际证明。
- **Caby：Rössler 同宿切触** (Hexagon + 部分 Lean；已核 §7.2 的形式陈述)。[论文/文档](https://hexagonmath.org/2610.00676v1) · [源码/项目](https://hexagonmath.org/src/2610.00676v1/files)
  **可看：**tangency_criterion 与 Taylor 余项；凹性、端点导数、参数单调推出唯一二次切触。**边界：**§7.2 只核判据及余项；没有核 Poincaré 构造、图变换、CAPD/Kv，论文 §7.3 完整复现库仍留占位。
- **Mathlib：复 Jensen 零点计数** (Lean 基础库；本地编译通过)。[源码/项目](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/JensenFormula.lean)
  **可看：**AnalyticOnNhd.sum_divisor_le、circleAverage_log_norm；从增长界控制按重数计的复零点。**边界：**要有圆盘解析性、中心非零、边界模上界；双留数仍须接真实分支与诊断点的下界。
- **Marín：Sturm 与 Budan–Fourier** (Lean 项目；已核声明与项目说明)。[源码/项目](https://github.com/karlesmarin/formalizations)
  **可看：**搜索 Sturm.sturm、BudanFourier.budan_fourier；有理隔离窗口复核。**边界：**前者对平方自由实多项式计不同根；非多项式返回差仍需误差与传递证明。

## 数值离散与证书

- **Gottlieb 等：RK 非负系数、稳定性阶障碍和 SSP** (arXiv + Lean；已核论文到源码的对照)。[论文/文档](https://arxiv.org/html/2611.07981v1#S6) · [源码/项目](https://github.com/RKProofs/Lean-Files/tree/arXiv/SSPLean)
  **可看：**MainRevised.lean；neumann_square_series、ssp_bound_of_invMat、order3_bound_of_invMat。**边界：**代数系数界有价值；非负假设不能带进允许有符号权重的一般 RK 定理。
- **Marín：Butcher 树阶条件** (Zenodo + Lean；已核实际源码)。[论文/文档](https://doi.org/10.5281/zenodo.20787666) · [源码/项目](https://github.com/karlesmarin/runge-kutta-order-conditions-lean/blob/main/ButcherOrder.lean)
  **可看：**树阶、密度、基本权重和具体 tableau 证书；有更新移植版。**边界：**有限树条件的核验不自动给实际隐式步、余项和慢流形；未在 RK 环境复跑。
- **ATLAS：显式 RK** (Lean 项目；已核固定源码入口)。[论文/文档](https://trough.jackmccarthy.org/roadmap/atlas/analysis-probability/analysis/numerical-analysis/index.html) · [源码/项目](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Analysis/ODE/RungeKutta.lean)
  **可看：**stageRow_eq_of_lt、OrderTwo、OrderThree、OrderFour。**边界：**显式递归阶段和形式阶条件；别当隐式步适定性或全局误差定理。
- **LeanCert** (Lean 数值库；本项目固定依赖已核)。[论文/文档](https://docs.leancert.io/) · [源码/项目](https://github.com/alerad/leancert/tree/9a8e32901dc4606b6cfc5769fc35a6801a5662a6)
  **可看：**区间界、根、Taylor/残差证书；先试一个真实参数盒。**边界：**检查具体证明模式、公理与算力；有限算例不替代一般解析论证。
- **SymLean / FloatLib** (Lean 数值与符号库；已核项目文档)。[论文/文档](https://lean-dojo.github.io/SymLean/docs/guide/library.html) · [源码/项目](https://github.com/lean-dojo/SymLean)
  **可看：**符号微分、积分、残差、区间；底层 FloatLib 见 PDE 部分。**边界：**看固定提交的示例、版本和公理；避免与 LeanCert 重复铺设。
- **Tomar：四体中央构型的形式化核验** (Hexagon + Lean；已核论文与仓库入口)。[论文/文档](https://hexagonmath.org/2611.00392v2) · [源码/项目](https://github.com/tejasvi/lean4body)
  **可看：**区间细分搜索生成证书、Lean 内核回放、独立内核复核。**边界：**中央构型，不是周期轨；不要把 Hexagon 编号当 arXiv 编号。
- **Immler–Hölzl：Ordinary Differential Equations** (Isabelle/HOL；已核官方库)。[论文/文档](https://isa-afp.org/entries/Ordinary_Differential_Equations.html)
  **可看：**RK 严格包围、初值依赖、Poincaré 映射与变分、Lorenz 计算的空间划分。**边界：**不同证明器，不能直接 import；适合对照理论和计算的分层。
- **CAPD DynSys** (C++ 严格数值库；已核官方文档)。[论文/文档](https://capd.sourceforge.net/capdDynSys/docs/html/)
  **可看：**C^r 轨道、截面 Poincaré 导数及区间包围。**边界：**外部数值库，不是 Lean 内核证明；可作独立重算或证书生产。

## 稳定性、控制和耗散

- **Doll–Shames：Machine-Checked Control Theory** (arXiv + Lean；已核论文与库入口)。[论文/文档](https://arxiv.org/abs/2607.19727) · [源码/项目](https://github.com/mcdoll/DynamicalSystems)
  **可看：**Lyapunov 稳定性、small-gain；点和集合，连续/离散/混合系统。**边界：**泛用基础，不能当一般 Fenichel 或分岔已有定理。
- **Box Lyapunov Certificates** (Lean 项目；已核项目说明)。[源码/项目](https://github.com/guilhermesilveira/box-lyapunov)
  **可看：**TheoremA.lean；离散映射的不变盒和压缩证书。**边界：**先核实际证书和所用范数；只把经过证明的盒映射结论拿来。
- **Lv 等：质量作用 ODE 全局收敛** (arXiv + Lean；论文给出版本与复跑命令)。[论文/文档](https://arxiv.org/html/2610.30808v1#S4) · [源码/项目](https://github.com/BitMiracle-AI/detailed-balance-gac/tree/v1.0)
  **可看：**详细平衡下的屏障、持久性与熵耗散；Audit.lean。**边界：**Lean 4.34.1；仅对应明示模型条件，不是一般平面周期轨库。
- **LeanForControl** (Lean 项目；已核项目说明)。[源码/项目](https://github.com/AnandGokhale/LeanForControl)
  **可看：**比较函数、Gronwall、稳定性、输入到状态稳定性。**边界：**README 披露部分结果依赖自定义公理；按声明审计。
- **Kuramoto 有限网络同步** (Lean 项目；已核项目说明)。[源码/项目](https://github.com/velvetmonkey/kuramoto-lean)
  **可看：**floor_coupling_convergence_to_synchrony、梯度恒等式和 Lyapunov 下降。**边界：**对称耦合、耦合下界与初始相位限制；未独立复跑。

## PDE、谱与精确运算

- **George 等：Leray–Hopf 非唯一性** (arXiv + Lean；已核论文和固定版本入口)。[论文/文档](https://arxiv.org/html/2612.04720v1) · [源码/项目](https://github.com/lean-dojo/BlowupZoo/tree/5fc473b5a)
  **可看：**NavierStokesNonuniqueness；解析谱、残差、区间证书如何拼接。**边界：**论文特定 PDE，不是我们的原固定入口二穿；按论文钉四库。
- **PDEAtlas** (Lean PDE 库；已核项目文档)。[论文/文档](https://lean-dojo.github.io/PDEAtlas/) · [源码/项目](https://github.com/lean-dojo/PDEAtlas/tree/c11d50e04)
  **可看：**Sobolev、弱解、谱与流体基础；按空间截断或能量估计查模块。**边界：**不能用弱解或 Galerkin 结果自动替代完整 PDE 的原轨迹证明。
- **FloatLib** (Lean 数值基础库；已核论文与固定提交来源)。[论文/文档](https://arxiv.org/abs/2609.19352) · [源码/项目](https://github.com/lean-dojo/FloatLib/tree/977034049)
  **可看：**任意精度浮点与区间运算；SymLean/PDEAtlas 配套。**边界：**入口采用非唯一性论文配套提交；仍要核具体精度与信任边界。

## 遍历论、测度和长期统计

- **van Doorn 等：多重遍历平均的范数变差** (arXiv + Lean；已核 arXiv 与仓库)。[论文/文档](https://arxiv.org/abs/2608.27321) · [源码/项目](https://github.com/roos-j/lean-nct)
  **可看：**多重遍历平均、Tao 范数收敛；论文到 Lean 的蓝图。**边界：**离散保测系统，非 ODE 轨道数值；适合长期统计或大型形式化工程。
- **Freer 等：de Finetti 三种证明** (会议论文 + Lean；已核出版社页和项目)。[论文/文档](https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/html/LIPIcs.ITP.2026.34/LIPIcs.ITP.2026.34.html) · [源码/项目](https://github.com/cameronfreer/exchangeability)
  **可看：**Koopman 算子、均值遍历、反向鞅；随机动力系统背景。**边界：**不是随机分岔或路径首达定理。
- **Lean4-Ergodic-Theory** (Lean 项目；待独立审计)。[源码/项目](https://github.com/marcmorningstar/lean4-ergodic-theory)
  **可看：**Oseledets、Lyapunov 指数、熵与 Livšic 的源码线索。**边界：**覆盖范围以项目自述为起点，逐条看陈述与公理；不默认一般定理完整可用。

## 检索与独立核验

- **Loogle / Reservoir** (检索入口；已核文档)。[论文/文档](https://reservoir.lean-lang.org/) · [源码/项目](https://loogle.lean-lang.org/)
  **可看：**按类型搜 Mathlib 定理；按包搜独立库。**边界：**检索结果不是证明，保存精确版本再做小测试。
- **Palomar** (核验记录入口；已核官方说明)。[论文/文档](https://palomar-registry.org/about) · [源码/项目](https://palomar-registry.org/)
  **可看：**找固定提交、机器核验记录、公理和比较陈述。**边界：**核验特定形式陈述，不意味论文所有结论都完成了。

## 新增一条时记什么

记录原始论文、代码路径、固定提交与许可证；写出具体 Lean 声明及其适用假设；先做一个最小试编与公理检查，再标记为可用于当前项目。正式稿引用论文版本，重现链接固定到代码版本。不要把蓝图、题面、作者声明或非 Lean 数值输出当成完整 Lean 证明。

## 2026 年 9 月至 12 月 4 日定向补查

增补 10 条：7 篇有代码、源码归档或核验记录的 arXiv 论文，2 篇配套代码的其他公开预印本，以及 1 篇形式陈述审计参考。检索覆盖 arXiv 动力系统、ODE/PDE、数值分析及交叉领域，回到公开仓库、作者档案或 Palomar。没有把搜索结果数量当作领域论文总数；外部整库未重编。

- **Tomar：平面五体中央构型有限性**（arXiv 2610.13100 v2，2026-10）。[论文](https://arxiv.org/html/2610.13100v2#S12.SS4) · [源码/核验记录](https://zenodo.org/records/23202861)
  **可看：**lean_full 提交 52858e1；多项式消元、区间排除、分支定界的证书由内核回放。**边界：**实际核到了 Zenodo 源码压缩包，但未重编；中央构型不是极限环。

- **Arias：Risk-derived 元胞自动机**（arXiv 2611.34784，2026-11-25）。[论文](https://arxiv.org/abs/2611.34784) · [源码/核验记录](https://github.com/MaTeArNog/RiskAutomata)
  **可看：**局部规则的半径、不可逆性和无增长时冻结；适合离散动力学复用。**边界：**Lean 条目与模拟统计分开；不把格点相图、Lyapunov 速度等全部当作形式定理。

- **Zhu：神经切线核的梯度流**（arXiv 2611.27487，2026-11-20）。[论文](https://arxiv.org/html/2611.27487v1#A4) · [源码/核验记录](https://github.com/allenhaozhu/NTK-Lean)
  **可看：**ODE 适定性、谱扰动、bootstrap、Grönwall 指数衰减；VERIFY.sh。**边界：**主结论依赖成对初始化、冻结偏置、宽度等条件，Lean 4.27.0-rc1；不是一般快慢流。

- **Bedrossian：非线性 Landau 阻尼**（arXiv 2609.16801，2026-09-15）。[论文](https://arxiv.org/abs/2609.16801) · [源码/核验记录](https://github.com/Jacob24876/LandauDamping-Public)
  **可看：**Fourier/Gevrey、Volterra 响应、正则化与散射；还可看 AnalysisBase 依赖。**边界：**公开库 README 明说总装定理比原文多一些假设和参数限制；Lean 4.29.1。

- **Cârstea–Oksanen：各向异性 Calderón 唯一性**（arXiv 2611.10537，2026-11-07）。[论文](https://arxiv.org/html/2611.10537v1) · [源码/核验记录](https://github.com/catalin-carstea/anisotropic-calderon-lean/tree/9ed3291f0d89)
  **可看：**椭圆 PDE 特例、搬用 Tau Ceti、明确比较题面与解答分离。**边界：**只覆盖三维单位球等论文给出的特殊情形，不能当一般各向异性逆问题。

- **Alpöge–Buckmaster：Navier–Stokes 爆破预印本**（GitHub 预印本，2026-11-20）。[论文](https://github.com/tristanbuckmaster/navier-stokes) · [源码/核验记录](https://github.com/tristanbuckmaster/navier-stokes/blob/main/lean/README.md)
  **可看：**从满足条件的证书数据到弱轮廓和爆破结论；观察怎样陈述缺的桥接。**边界：**作者说明实际证书数据及其区间算术检验不在 Lean 包内；不是无条件的全链检验，不在此评判爆破主张。

- **Crmarić–Kovač–Rupčić：自卷积不等式尖锐性**（arXiv 2611.12685 v2，2026-11-23 增加 Lean）。[论文](https://arxiv.org/html/2611.12685v2) · [源码/核验记录](https://palomar-registry.org/entry?id=PALOMAR-2026-11-14-000021&version=1)
  **可看：**阶梯函数、自卷积与非负多项式编码；由显式构造达到尖锐常数。**边界：**形式化是定理 1；适合借积分与构造分解，不是流的定理。

- **Temur：圆锥与椭圆二次曲面的平方函数估计**（arXiv 2611.07085，2026-11-04）。[论文](https://arxiv.org/abs/2611.07085) · [源码/核验记录](https://github.com/faruk7221-wq/The-square-function-estimates-for-cones-in-arbitrary-dimensions-and-elliptic-quadrics)
  **可看：**平方函数估计如何在精确仿射截面间转移；看 Adsfc4_Lean_checked_source_2026-11-04.zip。**边界：**结论按论文从上游局部平滑与能量陈述推导；未独立核掉这些依赖。

- **Burton：Bernoulli 位移的有限编码**（Hexagon，2026-11）。[论文](https://hexagonmath.org/2611.01333v1) · [源码/核验记录](https://github.com/peterburton1728/bernoulli-iso-1/tree/80241ef9354deaa4e787431f5e0692d8d757308e)
  **可看：**等变编码、测度同构、熵与群的作用；固定提交链接对应初期 Palomar 记录。**边界：**固定链接不是后续“两套开发”一并验证的宣称；对照论文附录及较新主分支。

- **Bastounis–Circelli–Hansen：Navier–Stokes 论文与形式陈述的差异**（arXiv 2610.08144，2026-10-06）。[论文](https://arxiv.org/abs/2610.08144)
  **可看：**比较公式、量词、辅助命题和放宽后的形式陈述。**边界：**审计论文，单列，不计作一篇新带 Lean 代码的定理实例。
