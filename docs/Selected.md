# 139 条精选声明

按组点击限定名，直接打开发布源码的声明行。源码中的全部量词、假设和结论是调用合同；例子见[按领域目录](Topics.md)。另可运行 `lake env lean checks/Selected.lean` 显示这些限定名的类型与传递公理。

## A 通用分析与标量ODE工具

- [`SingPertToolbox.exp_neg_div_le_pow`](../SingularPerturbation/FiniteZones.lean#L5)：指数小量转幂次小量。
- [`SingPertToolbox.lv_max_principle`](../SingularPerturbation/Branches/ApplicationPack.lean#L279)：一维LV型算子的极值原理，不是一般抛物传输比较原理。
- [`SingPertToolbox.lvCutoff_deriv_bounded`](../SingularPerturbation/Branches/ApplicationPack.lean#L694)：固定光滑截断的一阶导数界。
- [`SingPertToolbox.gronwall_decay_on`](../SingularPerturbation/Branches/ApplicationPack.lean#L1062)：标量区间衰减工具，导数符号与区间假设不可省略。
- [`DiplomEngine.FirstOrderGeneral.integral_hasDerivAt_of_continuous_partial`](../SingularPerturbation/Archive/OuterExpansion.lean#L481)：有限区间参数积分求导。
- [`DiplomEngine.FirstOrderGeneral.linSol_differentiableAt_time`](../SingularPerturbation/Archive/OuterExpansion.lean#L520)：a,w,h联合C¹且a不为零的积分因子解时间可微。
- [`DiplomEngine.FirstOrderGeneral.Phase.phase_ratio_bounds`](../SingularPerturbation/Archive/OuterExpansion.lean#L689)：端态符号与第一积分正性给出紧振幅区间比值界。
- [`DiplomEngine.FirstOrderGeneral.RootRegularity.unique_root_contDiffAt_of_partial_ne_zero`](../SingularPerturbation/Archive/OuterExpansion.lean#L1693)：实际方程光滑、区间根唯一和非退化偏导推出所选根光滑。
- [`DiplomEngine.FirstOrderGeneral.RootRegularity.pointwise_unique_of_periodic_selection_unique`](../SingularPerturbation/Archive/OuterExpansion.lean#L1716)：量化所有周期选择（含不连续选择）的唯一性推出逐点唯一，不能改成仅光滑根唯一。
- [`DiplomEngine.FirstOrderGeneral.ClassicalBootstrap.classical_reduced_contDiff`](../SingularPerturbation/Archive/OuterExpansion.lean#L2418)：经典空间ODE与非零系数给出固定时间的空间正则性，不是联合正则性。
- [`DiplomEngine.FirstOrderGeneral.ClassicalJoint.tube_gronwall_bound`](../SingularPerturbation/Archive/OuterExpansion.lean#L2607)：管内增长界及初值/终值小性推出整段留管与一致界。
- [`DiplomEngine.FirstOrderGeneral.ClassicalJoint.classical_reduced_estimate_left`](../SingularPerturbation/Archive/OuterExpansion.lean#L2650)：C¹数据、全轴经典空间解、沿图非零及连续边值给出紧空间区间的参数一致连续依赖。
- [`DiplomEngine.FirstOrderGeneral.VariationalPrep.varSol_hasDerivAt`](../SingularPerturbation/Archive/OuterExpansion.lean#L3031)：全局连续α、β下的显式变分IVP解。
- [`DiplomEngine.FirstOrderGeneral.VariationalPrep.Gred_sub_split_of_tube`](../SingularPerturbation/Archive/OuterExpansion.lean#L2984)：G=-f/A的状态/参数FTC分解。

## B 热方程基础（非传输问题存在性）

- [`DiplomEngine.heatKernel_heat_equation`](../SingularPerturbation/Archive/Engines.lean#L246)：正时间一维全空间热核PDE。
- [`DiplomEngine.heatSolution_heat_equation`](../SingularPerturbation/Archive/Engines.lean#L1128)：连续有界初值的全空间卷积满足PDE。
- [`DiplomEngine.heatSolution_abs_le`](../SingularPerturbation/Archive/Engines.lean#L1140)：热卷积L∞界，实际连续/有界假设见签名。
- [`DiplomEngine.heatSolution_tendsto_initial`](../SingularPerturbation/Archive/Engines.lean#L1411)：可积初值在连续点的正时间初值极限。
- [`DiplomEngine.thetaKernel_heat_equation`](../SingularPerturbation/Archive/Engines.lean#L1568)：空间周期Theta核PDE及级数求导交换。

## C 原方程与经典接口组件

- [`DiplomEngine.FirstOrderGeneral.regularCancel_of_data`](../SingularPerturbation/Archive/OuterExpansion.lean#L655)：原ε(u_xx-u_t)方程的正则零/一阶消去。
- [`DiplomEngine.FirstOrderGeneral.Phase.periodicMatchedProfiles_of_conditions`](../SingularPerturbation/Archive/OuterExpansion.lean#L1201)：旧Conditions下周期零阶半轴层与匹配。
- [`DiplomEngine.FirstOrderGeneral.PhysicalSide.G2_zero_of_leftProfile`](../SingularPerturbation/Archive/OuterExpansion.lean#L1628)：真实左Profile给正确开半轴G2(0)=0。
- [`DiplomEngine.FirstOrderGeneral.PhysicalSide.Un2_residual_bound_on_sides`](../SingularPerturbation/Archive/OuterExpansion.lean#L1554)：左右实际残量界合成物理Un2界。
- [`Diplom.conditionsC_witnesses_jointContinuous`](../SingularPerturbation/Archive/OuterExpansion.lean#L2869)：现行ConditionsC的同一包获得联合C⁰与端态连续。
- [`DiplomEngine.FirstOrderGeneral.VariationalPrep.diffQuot_ode`](../SingularPerturbation/Archive/OuterExpansion.lean#L3064)：差商实际ODE。

## D 条件归约（不产生开放义务的证明）

- [`DiplomEngine.theorem1_engine`](../SingularPerturbation/Archive/Engines.lean#L57)：接收可解性、障碍和夹逼等完整义务才得到定理一候选目标。
- [`DiplomEngine.theorem2_engine_regular`](../SingularPerturbation/Archive/Engines.lean#L182)：旧接口下唯一性/正则初值收敛的条件归约。

## E 模型实例（仅校验接口非空）

- [`DiplomEngine.F01Model.model_certificate`](../SingularPerturbation/Archive/Engines.lean#L1882)：一组非平凡数据的FirstOrderConstruction。

## F 反例与接口诊断（禁止错误推广）

- [`DiplomEngine.FirstOrderGeneral.ExtensionAudit.no_full_line_G2_extension`](../SingularPerturbation/Archive/OuterExpansion.lean#L1407)：指定合法半轴层不能保值延拓为全ξ G2零阶消去。
- [`DiplomEngine.FirstOrderGeneral.WitnessAudit.witness_regularity_not_forced`](../SingularPerturbation/Archive/OuterExpansion.lean#L2060)：仅有 deriv等式允许不连续witness。
- [`DiplomEngine.FirstOrderGeneral.ClassicalInterfaceAudit.conditionsC_strictly_stronger`](../SingularPerturbation/Archive/OuterExpansion.lean#L2409)：新ConditionsC严格强于旧Conditions。
- [`DiplomPhysical.RangeAudit.exclude_lower`](../SingularPerturbation/Range.lean#L167)：闭状态区间下端触边且源项f⁻=ε>0时，任何合法解在严格内点不能取下端值stateLo。
- [`DiplomPhysical.RangeAudit.no_periodic_solution`](../SingularPerturbation/Range.lean#L222)：退化解触及闭状态区间端点（无内部缓冲δ>0）时，存在合法数据使周期解不存在。
- [`DiplomPhysical.RangeAudit.no_barriers`](../SingularPerturbation/Range.lean#L224)：同组零余量触边数据下不存在值域留在闭状态区间内的有序周期障碍对。

## G 历史独立分支与修复组件

- [`DiplomRepair.weakMP_closed_zero`](../SingularPerturbation/Branches/ClosedMaximum.lean#L3260)：闭区域连续、内部满足零阶非负系数抛物不等式时的弱极大值原理。
- [`DiplomP2s.pdComposite_limit`](../SingularPerturbation/FiniteZones.lean#L193)：标量部分耗散模型的有限多区合成极限。
- [`DiplomP2l.vector_tikhonov_convergence`](../SingularPerturbation/FiniteZones.lean#L106)：给定误差分解、稳定层等输入的向量Tikhonov条件结论。
- [`DiplomP2r.weightedFlux_decomposition`](../SingularPerturbation/FiniteZones.lean#L169)：通量跳的代数分解。

## H 参数导数任务的已证有限区间组件

- [`DiplomPhysical.FiniteInterval.recover_from_interior`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L254)：闭区间连续、内部实际导数=g、g连续⇒积分恢复。
- [`DiplomPhysical.FiniteInterval.variation_hasDerivWithinAt`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L289)：α、β仅在[0,1]连续⇒显式变分解在整个闭区间的实际within导数。
- [`DiplomPhysical.FiniteInterval.variation_unique`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L308)：闭区间连续+内部真实线性ODE+相同初值⇒按区间唯一。
- [`ParameterDerivativeContract.c1_variational_of_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L347)：H1–H6⇒变分解C1子结论（可积/正性/连续/初值/端点within导数/唯一）。

## I 相对管内C0与实际留管

- [`ParameterDerivativeContract.Continuity.c0_of_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L554)：H1–H6⇒同一φ在[0,1]上对t于t0一致连续。
- [`ParameterDerivativeContract.Continuity.nearby_segments_in_tube`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L635)：实际推出共同双侧参数窗口内所有状态/时间段采样点合法且半径严格<ρ。
- [`DiplomPhysical.FiniteInterval.gronwall_from_interior`](../SingularPerturbation/HalfLine.lean#L28)：闭区间连续的f及右端g、内部真实f'=g⇒先导出端点within导数，再应用Mathlib Gronwall。

## J 完整有限区间参数导数定理（限定H1–H6）

- [`ParameterDerivativeContract.Averages.segment_ftc`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L673)：真实within导数、路径映入与沿段导数连续⇒FTC平均恒等式。
- [`ParameterDerivativeContract.Averages.c3_of_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1084)：H1–H6下同一φ在每个s∈[0,1]的实际参数导数。
- [`ParameterDerivativeContract.Averages.target_proved`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1087)：完整Target（C0–C3）已证。

## M 物理闭侧上的分母相对非零管

- [`DiplomPhysical.Pullback.abs_lower_on_relativeTube`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1095)：只用基时刻空间切片连续、值域、沿图非零及紧盒上系数连续。
- [`DiplomPhysical.Pullback.left_denominator_tube`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1139)：左支退化系数：ε=0物理闭域连续和ReducedOnSides推出分母相对非零管。
- [`DiplomPhysical.Pullback.right_denominator_tube`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1150)：右支使用原负号及右侧坐标，得到绝对值下界。

## N 物理数据一阶导数实例

- [`DiplomPhysical.Pullback.FirstJet.left_physical_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1212)：物理闭侧C¹、外边界/界面C¹和退化解空间合同推出完整左支Hypotheses。
- [`DiplomPhysical.Pullback.FirstJet.right_physical_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1237)：右支有符号长度保留。
- [`DiplomPhysical.Pullback.FirstJet.interface_parameter`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1262)：取s=1从拉回参数导数得到移动界面端态导数。

## O 固定物理内点的时间导数

- [`DiplomPhysical.Pullback.TimeBridge.along_path`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1296)：用 H1–H6 下空间一致差商和空间导数沿可微内点路径求导，不预设联合 C¹。
- [`DiplomPhysical.Pullback.TimeBridge.left_fixed_x_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1323)：在左侧严格内点固定物理 x 求导，含逆坐标变化的修正项。
- [`DiplomPhysical.Pullback.TimeBridge.right_fixed_x_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1339)：右侧严格内点同式，使用负的有符号长度。

## P 拉回条带上的变分解联合连续性

- [`DiplomPhysical.Pullback.JointVariation.strip_primitive`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1398)：仅需被积函数在闭空间条带联合连续，得到变上限参数积分联合连续。
- [`DiplomPhysical.Pullback.JointVariation.variation_joint`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1412)：每基时刻同一族局部合同与连续边值导数给出变分解联合连续，不需各时刻共用管半径。
- [`DiplomPhysical.Pullback.JointVariation.actual_dt_joint`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1420)：用实际参数导数身份推出拉回 ψ_t 的联合连续性。

## Q 拉回及物理闭侧联合一阶

- [`DiplomPhysical.Pullback.JointCOne.pullback_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1450)：从局部合同族和连续边值导数得到拉回闭条带相对联合C¹。
- [`DiplomPhysical.Pullback.JointCOne.left_physical_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1492)：左退化解在对应原始物理闭侧的联合C¹，不含跨界面延拓。
- [`DiplomPhysical.Pullback.JointCOne.right_physical_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1501)：右退化解在物理闭侧相对联合C¹，负的有符号长度已处理。

## R 二阶数据沿图变分系数

- [`DiplomPhysical.Pullback.SecondCoefficients.direction_graph_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1530)：棱柱相对二阶导数沿C¹解图给出固定方向分量的联合C¹。
- [`DiplomPhysical.Pullback.SecondCoefficients.left_direction_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1541)：左支实际变分系数α、β的一阶闭域正则性。
- [`DiplomPhysical.Pullback.SecondCoefficients.right_direction_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1553)：右支同样由沿图符号推出可除，外边值只需C¹。

## S 拉回二阶时间导数

- [`DiplomPhysical.Pullback.VariationTime.primitive_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1585)：合法空间上限内积分保留实际时间导数及其联合连续性。
- [`DiplomPhysical.Pullback.VariationTime.left_second_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1642)：左侧在二阶切片、二阶界面与边值输入下得到 ψ_tt，不是 φ 在固定物理坐标的二阶公式。
- [`DiplomPhysical.Pullback.VariationTime.right_second_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1650)：右侧真实 ψ_tt 含空间端点且联合连续。

## T 闭域联合二阶

- [`DiplomPhysical.Pullback.JointCTwo.strip_step`](../SingularPerturbation/Archive/Matching.lean#L22)：给出内点偏导身份及闭域Cⁿ代表，将连续函数组装为相对Cⁿ⁺¹。
- [`DiplomPhysical.Pullback.JointCTwo.left_physical_c2`](../SingularPerturbation/Archive/Matching.lean#L86)：显式二阶物理数据下左退化解在原始移动闭侧上联合C²。
- [`DiplomPhysical.Pullback.JointCTwo.right_physical_c2`](../SingularPerturbation/Archive/Matching.lean#L108)：右侧有符号逆坐标给相对联合C²，不断言跨界面光滑。

## U 三阶物理输入与沿图系数

- [`DiplomPhysical.Pullback.ThirdCoefficients.direction_graph_c2`](../SingularPerturbation/Archive/Matching.lean#L148)：在C²解图上取三阶场的真实相对方向微分，得沿图分量C²。
- [`DiplomPhysical.Pullback.ThirdCoefficients.left_direction_c2`](../SingularPerturbation/Archive/Matching.lean#L166)：左支实际变分系数联合C²。
- [`DiplomPhysical.Pullback.ThirdCoefficients.right_direction_c2`](../SingularPerturbation/Archive/Matching.lean#L179)：右支同样只由沿图符号排除分母为零。

## V 有限阶参数积分与变分解联合二阶

- [`DiplomPhysical.Pullback.VariationTwo.primitive_order`](../SingularPerturbation/Archive/Matching.lean#L225)：空间变上限积分保持 [0,1]×ℝ 上被积函数的有限阶联合正则性，不需域外条件。
- [`DiplomPhysical.Pullback.VariationTwo.left_dt_c2`](../SingularPerturbation/Archive/Matching.lean#L255)：三阶数据下左支实际拉回时间偏导联合 C²。
- [`DiplomPhysical.Pullback.VariationTwo.right_dt_c2`](../SingularPerturbation/Archive/Matching.lean#L263)：右支实际拉回时间偏导联合 C²。

## W 物理闭侧三阶与端态

- [`DiplomPhysical.Pullback.JointCThree.left_physical_c3`](../SingularPerturbation/Archive/Matching.lean#L295)：物理三阶输入下左退化态在左闭侧联合 C³，不提供全轴延拓。
- [`DiplomPhysical.Pullback.JointCThree.right_physical_c3`](../SingularPerturbation/Archive/Matching.lean#L325)：对应右支，使用负的有符号区间长度，正则性限于右闭侧。
- [`DiplomPhysical.Pullback.JointCThree.left_trace_c3`](../SingularPerturbation/Archive/Matching.lean#L317)：界面左端态曲线为 C³。

## X 允许状态区间上的匹配积分

- [`DiplomPhysical.Pullback.MatchingIntegral.state_primitive`](../SingularPerturbation/Archive/Matching.lean#L359)：允许闭状态区间上的变上限原函数保留有限阶联合正则性。
- [`DiplomPhysical.Pullback.MatchingIntegral.moving_integral`](../SingularPerturbation/Archive/Matching.lean#L381)：三阶移动积分端点，允许正向、反向和零长度积分，无域外取样。
- [`DiplomPhysical.Pullback.MatchingIntegral.physical_H0_c3`](../SingularPerturbation/Archive/Matching.lean#L399)：实际 H₀ 在 ℝ×Iᵤ 联合 C³，输入为明确的物理三阶数据。

## Y 物理允许值域内的周期匹配根

- [`DiplomPhysical.Pullback.PhysicalRoot.periodic_on_states`](../SingularPerturbation/Archive/Matching.lean#L420)：从两侧合法界面样本的周期性导出允许状态的实际 H₀ 周期性。
- [`DiplomPhysical.Pullback.PhysicalRoot.unique_in_states`](../SingularPerturbation/Archive/Matching.lean#L429)：只在允许状态上有方程周期性，从全部周期根选择的唯一性得逐点唯一。
- [`DiplomPhysical.Pullback.PhysicalRoot.physical_root_c3`](../SingularPerturbation/Archive/Matching.lean#L443)：在三阶数据、界面取样周期和完整Transversality下，给定的匹配根C³，无预设根连续性。

## Z 周期相积分的统一比率

- [`DiplomPhysical.Pullback.PeriodicPhase.integral_eq_length_mean`](../SingularPerturbation/Archive/Matching.lean#L476)：有向第一积分等于段长乘平均，包含负长与零振幅。
- [`DiplomPhysical.Pullback.PeriodicPhase.mean_joint`](../SingularPerturbation/Archive/Matching.lean#L482)：仅用物理状态域内连续性，证明归一化振幅和时间上的平均连续。
- [`DiplomPhysical.Pullback.PeriodicPhase.uniform_ratio`](../SingularPerturbation/Archive/Matching.lean#L500)：非零相积分、端态系数非零和周期条件下绝对平均有共同正上下界。

## AA 物理相积分的共同上下界

- [`DiplomPhysical.Pullback.PhysicalPhase.positive_integral_bounds`](../SingularPerturbation/Archive/Matching.lean#L540)：周期平均界和相积分严格正性给有向第一积分本身的幅值线性界，含零长度。
- [`DiplomPhysical.Pullback.PhysicalPhase.physical_phase_bounds`](../SingularPerturbation/Archive/Matching.lean#L563)：条件3、三阶物理数据、条件4合同及合法样本周期性下，左右实际相积分共享同一对常数。

## AB 物理半轴剖面先验衰减

- [`DiplomPhysical.Pullback.HalfDecay.exp_left`](../SingularPerturbation/Archive/Matching.lean#L611)：给定真实导数下界 d≥c f，沿负半轴积分得具有指定速率的指数界。
- [`DiplomPhysical.Pullback.HalfDecay.physical_profile_decay`](../SingularPerturbation/Archive/Matching.lean#L634)：全 t、两侧及所有合法剖面共用 κ，系数可取允许状态区间长度。

## AC 物理周期零阶剖面构造

- [`DiplomPhysical.Pullback.PhysicalProfiles.FF_eq_on_interval`](../SingularPerturbation/Archive/Matching.lean#L675)：合法状态段上相等的系数给出同一有向第一积分。
- [`DiplomPhysical.Pullback.PhysicalProfiles.periodic_matched_decay`](../SingularPerturbation/Archive/Matching.lean#L692)：显式物理输入下构造同一对周期半轴剖面、匹配及统一指数衰减。

## AD 同一周期剖面对的完整物理半层接口

- [`DiplomPhysical.Pullback.PhysicalHalfLayer.second_order_on_open`](../SingularPerturbation/Archive/Matching.lean#L759)：在开集内沿合法状态轨道复合相对FTC，得到真实二阶导数，不要求全域系数连续。
- [`DiplomPhysical.Pullback.PhysicalHalfLayer.periodic_half_pairs`](../SingularPerturbation/Archive/Matching.lean#L796)：395的同一对周期剖面同时满足374完整半层合同和统一指数界，不提供时间正则性。

## AE 有限有符号层段时间正则性

- [`DiplomPhysical.Pullback.FiniteLayerTime.finite_segment_c1`](../SingularPerturbation/Archive/Matching.lean#L827)：总状态始终在允许区间的积分ODE，缩放至闭段后取得联合C¹，不先验假设时间连续。
- [`DiplomPhysical.Pullback.FiniteLayerTime.physical_segments_c1`](../SingularPerturbation/Archive/Matching.lean#L851)：任意合法物理左右剖面族在每个固定有限有符号层段联合C¹，不含时间导数的远端统一界。

## AF 层时间导数的有限段变分方程

- [`DiplomPhysical.Pullback.LayerTimeLaw.actual_variation_law`](../SingularPerturbation/Archive/Matching.lean#L891)：将有限区间变分解的空间ODE和初值转写为真实时间切片导数的ODE与初值。
- [`DiplomPhysical.Pullback.LayerTimeLaw.physical_time_laws`](../SingularPerturbation/Archive/Matching.lean#L957)：物理两支有限层段的 Q_t 方程及初值，以实际场在总状态和端态的系数差表达强迫项。

## AG 层函数：指数尾估计与固定层坐标的时间正则性

- [`SingPertToolbox.inv_pow_exp_le_pow`](../SingularPerturbation/Branches/ApplicationPack.lean#L100)：指数层尾吸收 ε 的负幂：固定 L, λ > 0 和自然数 n, N，对充分小的正 ε 有 (L/ε)^n exp(−λL/ε) ≤ L^n ε^N。
- [`DiplomPhysical.Pullback.FiniteLayerTime.endpoint_time_c1`](../SingularPerturbation/Archive/Matching.lean#L883)：固定层坐标 X：若 (s,t) ↦ Q(Xs,t) 在闭条带上联合 C¹，则取 s=1 得时间切片 t ↦ Q(X,t) 为 C¹。

## AH 零阶层时间导数全半轴共同指数衰减

- [`DiplomPhysical.Pullback.LayerTailSign.physical_tail_sign`](../SingularPerturbation/Archive/Matching.lean#L1183)：两物理层远区共享共同半径与左正右负严格符号余量。
- [`DiplomPhysical.Pullback.TailComparison.two_tails`](../SingularPerturbation/Archive/Matching.lean#L1332)：通用双半轴线性阻尼比较引理，将有限中段界与远端耗散余量拼成全半轴共同指数界。
- [`DiplomPhysical.Pullback.TailComparison.physical_dt_decay`](../SingularPerturbation/Archive/Matching.lean#L1392)：同一对周期零阶剖面的时间导数 ∂_t Q₀^∓ 在全时间与各自全半轴共享共同指数衰减。

## AI 有符号积分因子外一阶修正与已知层源指数衰减

- [`DiplomPhysical.Pullback.RegularSideSolver.solve_on_strip`](../SingularPerturbation/Archive/Matching.lean#L1690)：拉回闭条带上线性变系数一阶修正积分因子显式解，无需 A_u + f_u 定号假设。
- [`DiplomPhysical.Pullback.RegularSideSolver.trace_of_side_data`](../SingularPerturbation/Archive/Matching.lean#L1744)：一阶外解在移动界面侧的单侧迹连续且保持时间周期有界。
- [`DiplomPhysical.Pullback.SideJets.uniqueDiff_side`](../SingularPerturbation/Archive/Matching.lean#L1775)：若界面为 C¹、坐标分母处处非零，且正反坐标满足给定的区间条件，则 `UniqueDiffOn ℝ D` 成立：域内微分若存在即唯一；该结论不保证给定函数可微。
- [`DiplomPhysical.Pullback.SideJets.direction_shift`](../SingularPerturbation/Archive/Matching.lean#L1804)：固定物理偏导与随移动界面的相对方向导数换算恒等式。
- [`DiplomPhysical.Pullback.RegularData.correction_solves`](../SingularPerturbation/Archive/Matching.lean#L1904)：实际物理系数接入积分因子求解器，给出左右一阶外解 ū₁^∓ 满足退化线性化方程与外边界零值。
- [`DiplomPhysical.Pullback.WeightedSource.absorb_linear`](../SingularPerturbation/Archive/Matching.lean#L2021)：多项式–指数吸收引理：|ξ| exp(-κ|ξ|) 被稍慢指数率 exp(-κ'|ξ|) 一致控制。
- [`DiplomPhysical.Pullback.WeightedSource.physical_source_decay`](../SingularPerturbation/Archive/Matching.lean#L2178)：同一对周期零阶剖面与一阶外解组装出的左右一阶已知层源在全时间全半轴共享指数衰减界。

## AJ 标量半轴二阶线性边值求解器与衰减类唯一性

- [`DiplomPhysical.Pullback.HalfLineResponse.family_flux`](../SingularPerturbation/Archive/Matching.lean#L2261)：正特征因子 Φ 归一化后的尾积分通量存在、可微且指数衰减，绕开源衰减率 μ 与核率 k 的共振分母。
- [`DiplomPhysical.Pullback.HalfLineResponse.family_response`](../SingularPerturbation/Archive/Matching.lean#L2296)：正半轴一般变系数二阶线性层方程显式特解响应，满足原点指定初值。
- [`DiplomPhysical.Pullback.HalfLineResponse.convolution_bound`](../SingularPerturbation/Archive/Matching.lean#L2345)：双指数迭代积分核一致指数上界，自动选取安全中间衰减率而无需分情况排除共振。
- [`DiplomPhysical.Pullback.HalfLineResponse.response_bound`](../SingularPerturbation/Archive/Matching.lean#L2372)：正半轴显式响应及其导数的全半轴指数衰减估计。
- [`DiplomPhysical.Pullback.HalfLineResponse.outward_jet`](../SingularPerturbation/Archive/Matching.lean#L2405)：正半轴响应在 ξ=0 处的单侧一阶导数迹公式（连接外法向通量匹配）。
- [`DiplomPhysical.Pullback.HalfLineResponse.left_jet`](../SingularPerturbation/Archive/Matching.lean#L2452)：负半轴原坐标二阶层响应在 ξ=0⁻ 的单侧导数迹与开负半轴二阶方程。
- [`DiplomPhysical.Pullback.HalfLineResponse.left_decay`](../SingularPerturbation/Archive/Matching.lean#L2500)：负半轴层响应的全半轴指数衰减界。
- [`DiplomPhysical.Pullback.HalfLineResponse.decaying_response_unique`](../SingularPerturbation/HalfLine.lean#L93)：在给定初值、系数条件、右端项指数界和半轴微分方程下，若 `y` 与其导数 `v` 均在正无穷处趋于零，则二者在 `x≥0` 上等于显式响应及其导数；不要求解先验指数衰减。

## AK 物理一阶匹配：显式 p₁ 与左右 Q₁^∓ 构造

- [`DiplomPhysical.Pullback.FirstMatch.negative_denominator`](../SingularPerturbation/Archive/Matching.lean#L2818)：条件4横截负导数给出线性一阶匹配代数方程分母严格为负且全时间远离零。
- [`DiplomPhysical.Pullback.FirstMatch.coupled`](../SingularPerturbation/Archive/Matching.lean#L2890)：在两侧 `SideFacts`、正周期、源项共同指数界、远端系数符号和各相位界面分母非零的条件下，显式 `level` 与左右半轴响应满足 `Matched`：每个相位的界面值与总导数匹配，响应及其空间导数共同指数衰减。此条不比较其他匹配族。
- [`DiplomPhysical.Pullback.FirstMatch.physical_first_order`](../SingularPerturbation/Archive/Matching.lean#L2950)：显式物理输入下构造时间连续周期的 p₁ 及统一指数衰减的 Q₁^∓。

## AL 奇异摄动通用核心工具包

- [`SingPertCore.inv_pow_exp_away_le_pow`](../SingularPerturbation/Core.lean#L26)：离层距离满足 d ≤ |dist| (d>0) 时，ε⁻ᵐ exp(-κ|dist|/ε) ≤ εᴺ 的一致窗口。
- [`SingPertCore.exp_envelope_away_uniform`](../SingularPerturbation/Core.lean#L43)：带任意常数幅值 C ≥ 0 与任意导数放大阶 m 的离层指数层包络一致 O(εᴺ) 控制。
- [`SingPertCore.eventually_stateRangeOn_of_buffered_pow`](../SingularPerturbation/Core.lean#L62)：形式近似落在内部缓冲 [stateLo+δ, stateHi-δ] (δ>0) 且余项 O(εᵐ) 时，小正 ε 下总状态必留驻闭系数域。
- [`SingPertCore.jumpKillerProfile_deriv_zero`](../SingularPerturbation/Core.lean#L98)：跨界面精确 C¹ 消跳剖面 ξ exp(-γξ) 在 ξ=0 处值为 0、导数为 1，用于消除 O(εᴹ) 残余斜率跳而不扰动界面值匹配。
- [`SingPertCore.jumpKillerProfile_decay`](../SingularPerturbation/Core.lean#L112)：C¹ 消跳剖面 ξ exp(-γξ) 在正半轴被稍慢指数率 exp(-γ'ξ) 一致吸收。
- [`SingPertCore.nonlinear_advection_margin_dominates`](../SingularPerturbation/Core.lean#L130)：非线性对流/多尺度边界层障碍截断阶判据：当 M > σ（标准传输 σ=1 取 M≥2。

## AM 周期映射、成对指数衰减下的周期初值唯一性与常系数 RDA / 边界控制基准

- [`SingPertCore.periodMap_fixed_iff_periodic`](../SingularPerturbation/Core.lean#L159)：给定非负时间上的演化 `U` 和 `T≥0`，若 `U(0,x)=x` 且 `U(t+T,x)=U(t,U(T,x))`，则 `U(T,x)=x` 当且仅当 `t ↦ U(t,x)` 在 `t≥0` 上为 T-周期。
- [`SingPertCore.periodMap_existsUnique_of_contraction`](../SingularPerturbation/Core.lean#L169)：在非空完备度量空间上，若非负时间演化满足 `U(0,x)=x` 及上述重启律，且 `U(T,·)` 是压缩映射，则恰有一个初值的轨道在 `t≥0` 上为 T-周期。
- [`SingPertCore.periodMap_unique_in_set_of_exp_decay`](../SingularPerturbation/Core.lean#L179)：设 `T>0`、`λ>0`，且 `U(0,x)=x` 对 `x∈S` 成立。若对每一对 `x,y∈S` 及每个自然数 `n` 都有 `dist(U(nT,x),U(nT,y)) ≤ C exp(−λnT) dist(x,y)`，则 `S` 中任意两个在非负时间上有 T-周期轨道的初值相等；不主张存在。
- [`SingPertCore.extendPeriodicReal_periodic`](../SingularPerturbation/Core.lean#L313)：半开基本周期 [0,T) 数据向全实轴 ℝ 的精确 T-周期延拓。
- [`SingPertCore.completeSpace_dirichletZeroEnds`](../SingularPerturbation/Core.lean#L364)：任意完备空间值区间连续函数的零 Dirichlet 端点闭子空间完备性（周期映射不动点底空间）。
- [`SingPertCore.dampedRDAMode_pde`](../SingularPerturbation/Core.lean#L235)：常系数阻尼反应–对流–扩散算子 ε u_xx - A u_x - (λ+c)u - u_t = 0 的精确特征指数边界层解。
- [`SingPertCore.dampedRDAMode_away_bound`](../SingularPerturbation/Core.lean#L251)：显式 RDA 指数边界层模态在离边界闭子区 [0, 1-δ] 上的一致 O(εᴺ) 衰减界。
- [`SingPertCore.affineReducedObserve_eq_iff`](../SingularPerturbation/Core.lean#L289)：线性一阶退化外问题终端边界输入与内部指定位置观测值的显式充要反演公式（渐近边界控制核心逆）。

