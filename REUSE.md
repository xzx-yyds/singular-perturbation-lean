# 可导入的数学工具和阶段结果

[数学出处与 Lean 实现](docs/MathematicalSources.md)列出有关教材、课程定位与可核方法题录；下表指向本库的具体命题和用例。

`import SingularPerturbation.Reuse` 一次导入以下结果；也可按表中的路径加 `SingularPerturbation.` 前缀逐模块导入。`examples/` 给可执行的参数实例或字段消费。各声明的全部量词、假设、结论和证明在对应 Lean 文件中，不能用名称中的 `Target`、`complete`、`uniform` 或 `exists` 代替其类型。

## 通用接口 · Общие интерфейсы · Generic interfaces

- [`SingularPerturbation.ParametricAnalysis`](docs/Parametric/README.md#banach-analysis)：实 Banach 空间分析 · Анализ в вещественных банаховых пространствах · Analysis in real Banach spaces.
- [`SingularPerturbation.ReactionDiffusion`](docs/ReactionDiffusion/README.md)：移动界面上的反应–扩散–对流 · Реакция–диффузия–конвекция с подвижной границей раздела · Reaction–diffusion–advection with a moving interface.

## 其他模块 · Другие модули · Other modules

| 模块/模块族 | 可以用来做什么 | 使用边界 |
|---|---|---|
| `Archive.Equations`、`Archive.Engines` | 原区间与拉伸坐标、实际残量恒等式和归约；全线热核、卷积解、紧正时间导数界、初值极限、周期 Theta 核；有条件稳定引擎。常初值 `f=3` 的热方程见 `examples/ArchiveHeat.lean`。 | 全空间卷积不是移动界面上的 Dirichlet 解；零系数模型和归约不产生任意系数的障碍。旧的 `paperG` 系列仅可按其原类型辨认兼容接口；物理残量取 `G2`/`Un2`。 |
| `Archive.OuterExpansion`、`Archive.PhysicalRegularity`、`Archive.Matching` | 选根、相积分、有符号半轴剖面、变分方程、闭侧联合正则性、有限区间参数导数、统一衰减与 `DiplomPhysical.Pullback.FirstMatch.physical_first_order`。`examples/FirstOrderMatch.lean` 从 `Inputs` 取出同一对零阶剖面及一阶匹配族。 | 只在所给闭侧、合法层半轴、物理值域和相应周期输入上使用：不自动延拓到全空间。匹配不是全 PDE 的误差定理。 |
| `Branches` | 独立归档的标量奇异 Cauchy/BVP、边值函数、部分耗散/多区、系数递推、一般余项、极值/障碍比较、层结构、LV 边界层、精确算例和反例。具体导入例如 `Branches.UniformLVEstimate`、`Branches.GeneralResidual`、`Branches.TikhonovCondition1`。 | 每条 LV 估计保留自己的系数、边值、区域及一致性输入；`uniform_fourth_constant_model` 是明确的常系数模型。`Branches.JumpNagumo` 只补充主体 Nagumo 模块未定义的声明，主体通过 `Nagumo.*` 导入。 |
| `FirstOrder` 下的 `R*` / `A1*` | 参数积分、端点换导、左/右实际层响应及指数尾界；`examples/PrototypeGap.lean` 将周期一致负间隙定理用于常值 −2。 | 原型名称保持原限定名；此处重新从源导入，不将原历史原型改记为正式归档块。 |
| `FirstOrder.Rev125BothSidesResidual` | `both_sides_residual_uniform_bound` 从 `Inputs`、同一 `Fixed`、双闭侧 `StrictSideMargin`，取同一 `ε₀,C>0`，所有相位、两边严格开侧的原未修正 `Un2` 绝对残量不超过 `Cε`；抽出右侧窗口见 `examples/ResidualWindow.lean`。 | 此处不能把绝对值估计当作上下障碍所需的符号估计，亦无截断态替换。 |
| `FirstOrder.Rev126CorrCenterPackage` | `corrected_center_uniform_package` 给冻结的 `CorrectedCenterTarget`；`examples/CorrectedCenter.lean` 消费它。 | 使用上述同一数据、剖面和余量。修正中心合法性与差界仍不是完整障碍。 |
| `SecondOrder.Rev128SecStagePackQ1Bar`、`SecondOrder.Rev128SecFinalNearJets` | C⁴ 数据、固定剖面及相应严格余量下的阶段包、真实源商极限、二阶族与边界迹、中心三次匹配、同窗的上下斜率跳、近射线外障碍值 jet。`examples/SecondOrderStages.lean` 检查同一代表、两号、半轴端点的真导数、单侧 `Tendsto` 和同窗两号跳量。 | 半轴射流只在冻结的参数窗口内；不从 `limUnder` 反推真实极限。`SecondOrderBarrierConstruction` / `SecondOrderBarrierTargetC4` 是目标类型；不声称有完整构造的实例。近区外障碍值 jet 并非整个非线性余项或三区残量。 |
| `TransmissionApplications` | 把 D2、D3、D4 的既有定理放在同一命名空间，`d3_exists_trapped_of_barriers` 直接接受一对有序障碍、梯度界及固定 ε 的 `SideSmoothInputs`，返回被夹住的周期解。 | 不从原始方程数据实产有序障碍。D2 的闭带线性唯一性不是 D3 非线性唯一性。 |
| `Historical.*` | 可独立使用的旧分支和片段：闭端值空间、重启律下的周期映射、阻尼模态、观测反演，以及原来整文件失败但能独立源编的系数/导数引理。见 `examples/LegacyBranches.lean`。 | 旧证明备选若有错误不随邻接的有效引理进入库；同数学内容的早期名称不作为新数学结论计数。 |

完整工具不能消除仍需要的假设。由原始数据构造同一有序障碍对和梯度预算、完整近区/三区残量以及任意初相位的同解稳定吸引仍须另证。
