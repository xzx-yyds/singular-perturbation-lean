# 数学出处与 Lean 实现

本库交付的是项目的 Lean 定义、证明和消费示例。Lean 和 mathlib 提供语言、策略及已命名的基础定理；它们按版本锁导入，不随本库再分发其源码。完成某个形式化证明不等于最早提出其方程、模型、方法或数学定理。`DECLARATIONS.tsv` 的 `source_id` 和 `original_line` 标识 **Lean 实现**，`SOURCES.tsv` 给出对应整源指纹；两者都不是文献作者字段，也不授予额外的许可。

## 教材与课程来源

下列定位来自实现时记录的数学来源。课程资料有明确的主题、讲次、节、公式或例号，但未核到完整公开题录时只给这些定位，不指定作者、出版社、年份或 DOI。表中列的是该模块所用的相应方法或问题，不是声称其中每一条辅助引理逐字见于教材。模块路径均位于 `SingularPerturbation/Branches/`。

| 模块 | 数学出处及本库所做的事 |
|---|---|
| `LVOneDim`、`LVBoundaryLayer`、`LVFirstDecay`、`LVFirstOrder`、`LVVariableResidual`、`UniformLVEstimate` | Lyusternik–Vishik 的边界层方法。原始实现的出处标注为倪明康的教材资料（2020，§8.1）；书名、出版版本未获得足够的公开题录核验，不补猜。这里的常系数一维验证、变系数残量代数和带明确输入的四阶估计是特定 Lean 命题，不能归为作者已证明本库所有这些版本。 |
| `LinearBVPPositive`、`MaxPrincipleNonneg`、`UpperLower` | 微分不等式教材，第 2 章 §1（Chaplygin 比较与上下解）、§2（线性边值问题、引理 1）。本库分别构造正系数线性解，对非负系数给扰动证明，并按各自假设处理序比较。标量 Nagumo 模块还需要验证解算子障碍条件，见 [Nagumo](Nagumo.md)。 |
| `TikhonovCondition1`、`LinearSingularCauchy`、`NonlinearExample` | 摄动理论课程：相平面的平衡点/线性化与能量积分（§§1–4），奇异 Cauchy 问题第 3 讲式 (1)、(8) 与第 4 讲的 Tikhonov 条件 1–3、式 (25)。本库区分陈述、给定数据的验证和一般线性积分因子估计；非线性算例是标量特例。 |
| `VasilievaBoundaryFunctions`、`NonlinearRecursion`、`RemainderTheorem` | Vasil’eva 的边界函数方法；直接来源为摄动理论课程第 4 讲 §4，式 (26)–(34)。对应一般系数递推、合成初值与指数估计。余项模块用带显式假设的误差方程和比较估计，不能把课程里的形式构造当成余项证明。 |
| `AdjointStability`、`NonlinearErrorEquation`、`StretchedCoordinate` | 摄动理论课程第 3 讲 §2 的 Lyapunov 第一近似判据与伸缩变量，第 4 讲第 6 页稳定平衡及影响域条件。这里核验标量衰减、微分不等式和链式求导。 |
| `DGFormula`、`ImproperIntegrals`、`WronskianReduction` | 奇异摄动课程第 10–11 讲 §§6、6.1：式 (20) 的线性化层方程和式 (21) 附近的匹配积分。这里分别核验代数表示、半轴积分收敛与降阶，不是对任何未给定数据的无条件可解性。 |
| `CellCondition` | 同课程第 10–11 讲 §6.1 的一阶修正关系。公开接口保留一般可微函数横截零点的局部唯一性和标量线性修正的代数解。 |
| `CROS_and_counterexample` | 直接计算动机来自项目数值程序对三点差分残量的符号 Jacobian 检查。本模块只保留定义和通用的左右邻点导数恒等式，用 Lean 对线性系数重新验算，不输出原程序、诊断样本或课程材料。 |

**可查的方法文献**：A. B. Vasil’eva、V. F. Butuzov、L. V. Kalachev，*The Boundary Function Method for Singular Perturbation Problems*，SIAM，1995，书 DOI `10.1137/1.9781611970784`；第 3 章 *Singularly Perturbed Partial Differential Equations*，DOI `10.1137/1.9781611970784.ch3`。这是方法背景，不把该书当作上表课程材料的同一版本，亦不以题录证明一个具体 Lean 命题。

## 项目方程与阶段结论

`Archive`、`FirstOrder`、`SecondOrder` 和周期传输模块来自对分段反应–对流–扩散边值问题的项目形式化，问题的两个论文级目标与已证阶段结论分开。半轴内层、边界匹配、比较原理、热核、变分方程等方法是既有数学；项目在源码中指定物理域、单侧导数、合法采样窗口、相位和定量余项，证明相应的精确声明。应按每个声明的实际量词引用，而不是将方法文献、简化模型或目标结构视为完整论文定理的依据。

## 公开调用接口

`API01` 和 `API02` 分别标识本仓 [`ConstantBarriers`](../SingularPerturbation/Nagumo/ConstantBarriers.lean) 和 [`CornerBarriers`](../SingularPerturbation/Nagumo/CornerBarriers.lean) 的完整发布源码，`original_line` 即该文件行号；数学输入、结论和证明来源见[新旧签名对照](TwoPointBVP.md)。`API03` 记录只导入现有引理的 [`ExponentialTails`](../SingularPerturbation/Estimates/ExponentialTails.lean)，无新的显式声明。接口和用例不计为新增数学成果。
