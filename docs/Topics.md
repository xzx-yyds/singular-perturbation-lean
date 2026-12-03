# 按领域浏览模块

点击模块查看实际 Lean 文件；括号内是已索引、可外部调用的显式声明数。数字不计自动投影，也不是独立定理数。模块按主要内容分组，跨领域声明请用[限定名查询](../tools/find.py)。每组示例只消费有代表性的端点。

- [指数估计、缓冲与函数空间](#basic)
- [标量二点边值与折角障碍](#nagumo)
- [固定 ε 的传输、比较与周期存在](#linear)
- [物理域、热核、变分与一阶匹配](#physics)
- [全空间及空间周期热核](#heat)
- [标量 ODE、多区和渐近级数](#ode)
- [LV 边界层及残量估计](#lv)
- [参数积分、端点换导和半轴响应](#prototype)
- [一阶物理残量展开与修正中心](#residual)
- [二阶闭侧、系数与外围修正](#second)
- [二阶构造中的 Q₀ 与半轴剖面](#q0)
- [二阶构造中的 Q₁、参数射流及真实源商](#q1)
- [二阶构造中的 Q₂ 与外层 P₂](#q2)
- [二阶匹配、共同窗口与界面跳量](#finish)
- [独立历史工具与模型](#legacy)
- [汇总导入及依赖接口](#index)

- [含参分析 · Анализ с параметрами · Parametric analysis](#parametric)
- [一维反应–扩散–对流 · Одномерная реакция–диффузия–конвекция · One-dimensional reaction–diffusion–advection](#reaction-diffusion)

<a id="basic"></a>
## 指数估计、缓冲与函数空间

离层指数胜幂、缓冲留域、收缩周期映射、阻尼模态及零端值空间。 [实参示例](../examples/Use.lean)。

[`Estimates.ExponentialTails`](../SingularPerturbation/Estimates/ExponentialTails.lean) (0)：专题入口，复用 `Core` 的现名。[移动中心算例](../examples/ExponentialTails.lean)。

[`Core`](../SingularPerturbation/Core.lean) (37)


<a id="nagumo"></a>
## 标量二点边值与折角障碍

反序非线性与合法上下障碍给二点边值解；函数障碍允许在一处出现指定方向的斜率跳。 [实参示例](../examples/Nagumo.lean)。

[`Branches.JumpNagumo`](../SingularPerturbation/Branches/JumpNagumo.lean) (47) · [`Nagumo.FunctionBarriers`](../SingularPerturbation/Nagumo/FunctionBarriers.lean) (6) · [`Nagumo.JumpComparison`](../SingularPerturbation/Nagumo/JumpComparison.lean) (14) · [`Nagumo.JumpExistence`](../SingularPerturbation/Nagumo/JumpExistence.lean) (7) · [`Nagumo.Linear`](../SingularPerturbation/Nagumo/Linear.lean) (18)

[`Nagumo.ConstantBarriers`](../SingularPerturbation/Nagumo/ConstantBarriers.lean) (3) · [`Nagumo.CornerBarriers`](../SingularPerturbation/Nagumo/CornerBarriers.lean) (2)。[调用条件与实例](TwoPointBVP.md)。

[`Nagumo.Monotone`](../SingularPerturbation/Nagumo/Monotone.lean) (15)


<a id="linear"></a>
## 固定 ε 的传输、比较与周期存在

线性热核、漂移、阻尼问题上的不动点、比较及被指定上下障碍夹住的周期解。 [实参示例](../examples/Use.lean)。

[`NextBlockTarget_D4`](../SingularPerturbation/NextBlockTarget_D4.lean) (18) · [`Rev127D4Closure`](../SingularPerturbation/Rev127D4Closure.lean) (21) · [`Rev127D4Cmp`](../SingularPerturbation/Rev127D4Cmp.lean) (22) · [`Rev127D4ComparisonPackage`](../SingularPerturbation/Rev127D4ComparisonPackage.lean) (1) · [`Rev127D4Core`](../SingularPerturbation/Rev127D4Core.lean) (41)

[`Rev127D4Dev`](../SingularPerturbation/Rev127D4Dev.lean) (26) · [`Rev127D4Nonlin`](../SingularPerturbation/Rev127D4Nonlin.lean) (19) · [`Rev127D4Per`](../SingularPerturbation/Rev127D4Per.lean) (29) · [`Rev127D4Slab`](../SingularPerturbation/Rev127D4Slab.lean) (15) · [`Rev127D4Weight`](../SingularPerturbation/Rev127D4Weight.lean) (15)

[`Rev127D4Weighted`](../SingularPerturbation/Rev127D4Weighted.lean) (29) · [`Rev129D2Contract`](../SingularPerturbation/Rev129D2Contract.lean) (17) · [`Rev129D2FixedPoint`](../SingularPerturbation/Rev129D2FixedPoint.lean) (4) · [`Rev129D2Gaussian`](../SingularPerturbation/Rev129D2Gaussian.lean) (21) · [`Rev129D2GaussianBase`](../SingularPerturbation/Rev129D2GaussianBase.lean) (37)

[`Rev129D2InteriorBox`](../SingularPerturbation/Rev129D2InteriorBox.lean) (8) · [`Rev129D2InteriorJEps`](../SingularPerturbation/Rev129D2InteriorJEps.lean) (3) · [`Rev129D2InteriorLift`](../SingularPerturbation/Rev129D2InteriorLift.lean) (8) · [`Rev129D2Kernel`](../SingularPerturbation/Rev129D2Kernel.lean) (10) · [`Rev129D2LagCont`](../SingularPerturbation/Rev129D2LagCont.lean) (3)

[`Rev129D2LagFubini`](../SingularPerturbation/Rev129D2LagFubini.lean) (5) · [`Rev129D2LagMeasure`](../SingularPerturbation/Rev129D2LagMeasure.lean) (7) · [`Rev129D2LagTrunc`](../SingularPerturbation/Rev129D2LagTrunc.lean) (20) · [`Rev129D2LiftData`](../SingularPerturbation/Rev129D2LiftData.lean) (40) · [`Rev129D2LocalMoments`](../SingularPerturbation/Rev129D2LocalMoments.lean) (8)

[`Rev129D2Moduli`](../SingularPerturbation/Rev129D2Moduli.lean) (8) · [`Rev129D2Positivity`](../SingularPerturbation/Rev129D2Positivity.lean) (2) · [`Rev129D2PositivityPrep`](../SingularPerturbation/Rev129D2PositivityPrep.lean) (8) · [`Rev129D2Potential`](../SingularPerturbation/Rev129D2Potential.lean) (26) · [`Rev129D2Probes`](../SingularPerturbation/Rev129D2Probes.lean) (4)

[`Rev129D2SpatialC1`](../SingularPerturbation/Rev129D2SpatialC1.lean) (4) · [`Rev129D2Theta`](../SingularPerturbation/Rev129D2Theta.lean) (29) · [`Rev129D2TimeModuli`](../SingularPerturbation/Rev129D2TimeModuli.lean) (6) · [`Rev129D2Unique`](../SingularPerturbation/Rev129D2Unique.lean) (5) · [`Rev129D3Bounds`](../SingularPerturbation/Rev129D3Bounds.lean) (16)

[`Rev129D3Existence`](../SingularPerturbation/Rev129D3Existence.lean) (11) · [`Rev129D3Lip`](../SingularPerturbation/Rev129D3Lip.lean) (4) · [`Rev129D3Moduli`](../SingularPerturbation/Rev129D3Moduli.lean) (9) · [`Rev129D3Monotone`](../SingularPerturbation/Rev129D3Monotone.lean) (12) · [`TransmissionApplications`](../SingularPerturbation/TransmissionApplications.lean) (2)


<a id="physics"></a>
## 物理域、热核、变分与一阶匹配

物理闭侧上的正则性、同一组剖面的匹配、时间与空间的实际导数。 [实参示例](../examples/FirstOrderMatch.lean)。

[`Archive.Equations`](../SingularPerturbation/Archive/Equations.lean) (597) · [`Archive.Matching`](../SingularPerturbation/Archive/Matching.lean) (195) · [`Archive.OuterExpansion`](../SingularPerturbation/Archive/OuterExpansion.lean) (194) · [`Archive.PhysicalRegularity`](../SingularPerturbation/Archive/PhysicalRegularity.lean) (163) · [`HalfLine`](../SingularPerturbation/HalfLine.lean) (12)

[`Physical`](../SingularPerturbation/Physical.lean) (57) · [`Range`](../SingularPerturbation/Range.lean) (7)


<a id="heat"></a>
## 全空间及空间周期热核

连续有界初值的全线热方程；空间周期 Theta 核本身不给时间周期传输解。 [实参示例](../examples/ArchiveHeat.lean)。

[`Archive.Engines`](../SingularPerturbation/Archive/Engines.lean) (185)


<a id="ode"></a>
## 标量 ODE、多区和渐近级数

奇异初值与边值、递推、精确解、非线性余项和反例。第一阶物理匹配示例仅展示如何消费一个实际端点。 [实参示例](../examples/FirstOrderMatch.lean)。

[`Branches.AdjointStability`](../SingularPerturbation/Branches/AdjointStability.lean) (5) · [`Branches.ApplicationPack`](../SingularPerturbation/Branches/ApplicationPack.lean) (252) · [`Branches.CROS_and_counterexample`](../SingularPerturbation/Branches/CROS_and_counterexample.lean) (5) · [`Branches.CellCondition`](../SingularPerturbation/Branches/CellCondition.lean) (4) · [`Branches.ClosedMaximum`](../SingularPerturbation/Branches/ClosedMaximum.lean) (238)

[`Branches.DGFormula`](../SingularPerturbation/Branches/DGFormula.lean) (20) · [`Branches.ExampleReduced`](../SingularPerturbation/Branches/ExampleReduced.lean) (6) · [`Branches.GeneralRemainder`](../SingularPerturbation/Branches/GeneralRemainder.lean) (6) · [`Branches.GeneralResidual`](../SingularPerturbation/Branches/GeneralResidual.lean) (10) · [`Branches.ImproperIntegrals`](../SingularPerturbation/Branches/ImproperIntegrals.lean) (8)

[`Branches.LayerGreenDecay`](../SingularPerturbation/Branches/LayerGreenDecay.lean) (80) · [`Branches.LinearBVPPositive`](../SingularPerturbation/Branches/LinearBVPPositive.lean) (15) · [`Branches.LinearNthOrder`](../SingularPerturbation/Branches/LinearNthOrder.lean) (14) · [`Branches.LinearSingularCauchy`](../SingularPerturbation/Branches/LinearSingularCauchy.lean) (35) · [`Branches.MaxPrincipleNonneg`](../SingularPerturbation/Branches/MaxPrincipleNonneg.lean) (3)

[`Branches.NonlinearErrorEquation`](../SingularPerturbation/Branches/NonlinearErrorEquation.lean) (19) · [`Branches.NonlinearExample`](../SingularPerturbation/Branches/NonlinearExample.lean) (4) · [`Branches.NonlinearRecursion`](../SingularPerturbation/Branches/NonlinearRecursion.lean) (4) · [`Branches.Q0_p0_control`](../SingularPerturbation/Branches/Q0_p0_control.lean) (18) · [`Branches.QkParticularRight`](../SingularPerturbation/Branches/QkParticularRight.lean) (28)

[`Branches.QuadraticRecursion`](../SingularPerturbation/Branches/QuadraticRecursion.lean) (11) · [`Branches.RemainderTheorem`](../SingularPerturbation/Branches/RemainderTheorem.lean) (4) · [`Branches.StretchedCoordinate`](../SingularPerturbation/Branches/StretchedCoordinate.lean) (9) · [`Branches.TikhonovCondition1`](../SingularPerturbation/Branches/TikhonovCondition1.lean) (44) · [`Branches.UniformResidual`](../SingularPerturbation/Branches/UniformResidual.lean) (54)

[`Branches.UpperLower`](../SingularPerturbation/Branches/UpperLower.lean) (5) · [`Branches.V3Three`](../SingularPerturbation/Branches/V3Three.lean) (128) · [`Branches.VasilievaBoundaryFunctions`](../SingularPerturbation/Branches/VasilievaBoundaryFunctions.lean) (5) · [`Branches.WronskianReduction`](../SingularPerturbation/Branches/WronskianReduction.lean) (5) · [`FiniteZones`](../SingularPerturbation/FiniteZones.lean) (13)


<a id="lv"></a>
## LV 边界层及残量估计

层衰减、LV 算子、阶数估计与算例；系数及一致性假设由声明给出。 [实参示例](../examples/LegacyBranches.lean)。

[`Branches.LVBoundaryLayer`](../SingularPerturbation/Branches/LVBoundaryLayer.lean) (19) · [`Branches.LVFirstDecay`](../SingularPerturbation/Branches/LVFirstDecay.lean) (4) · [`Branches.LVFirstOrder`](../SingularPerturbation/Branches/LVFirstOrder.lean) (8) · [`Branches.LVOneDim`](../SingularPerturbation/Branches/LVOneDim.lean) (12) · [`Branches.LVVariableResidual`](../SingularPerturbation/Branches/LVVariableResidual.lean) (14)

[`Branches.UniformLVEstimate`](../SingularPerturbation/Branches/UniformLVEstimate.lean) (743)


<a id="prototype"></a>
## 参数积分、端点换导和半轴响应

移动端点、实际参数导数、线性层求解、衰减和一致负间隙。 [实参示例](../examples/PrototypeGap.lean)。

[`FirstOrder.A1Combined`](../SingularPerturbation/FirstOrder/A1Combined.lean) (1) · [`FirstOrder.A1Fterm2`](../SingularPerturbation/FirstOrder/A1Fterm2.lean) (3) · [`FirstOrder.A1G2Zero`](../SingularPerturbation/FirstOrder/A1G2Zero.lean) (8) · [`FirstOrder.A1Jet`](../SingularPerturbation/FirstOrder/A1Jet.lean) (1) · [`FirstOrder.A1Jet2`](../SingularPerturbation/FirstOrder/A1Jet2.lean) (1)

[`FirstOrder.A1Loc`](../SingularPerturbation/FirstOrder/A1Loc.lean) (4) · [`FirstOrder.A1P1`](../SingularPerturbation/FirstOrder/A1P1.lean) (4) · [`FirstOrder.A1Path406`](../SingularPerturbation/FirstOrder/A1Path406.lean) (2) · [`FirstOrder.A1RightBase`](../SingularPerturbation/FirstOrder/A1RightBase.lean) (10) · [`FirstOrder.A1RightG2`](../SingularPerturbation/FirstOrder/A1RightG2.lean) (7)

[`FirstOrder.A1RightSlope`](../SingularPerturbation/FirstOrder/A1RightSlope.lean) (8) · [`FirstOrder.A1RightTime`](../SingularPerturbation/FirstOrder/A1RightTime.lean) (13) · [`FirstOrder.A1RightUxi`](../SingularPerturbation/FirstOrder/A1RightUxi.lean) (12) · [`FirstOrder.A1RightUxixi`](../SingularPerturbation/FirstOrder/A1RightUxixi.lean) (22) · [`FirstOrder.A1Slope`](../SingularPerturbation/FirstOrder/A1Slope.lean) (2)

[`FirstOrder.A1Spatial`](../SingularPerturbation/FirstOrder/A1Spatial.lean) (1) · [`FirstOrder.A1StateWindow`](../SingularPerturbation/FirstOrder/A1StateWindow.lean) (4) · [`FirstOrder.A1UxiDiff2`](../SingularPerturbation/FirstOrder/A1UxiDiff2.lean) (1) · [`FirstOrder.A1UxiLimit`](../SingularPerturbation/FirstOrder/A1UxiLimit.lean) (9) · [`FirstOrder.A1UxiPhys`](../SingularPerturbation/FirstOrder/A1UxiPhys.lean) (2)

[`FirstOrder.A1UxiPos`](../SingularPerturbation/FirstOrder/A1UxiPos.lean) (1) · [`FirstOrder.A1UxiZero`](../SingularPerturbation/FirstOrder/A1UxiZero.lean) (2) · [`FirstOrder.A1UxixiG2`](../SingularPerturbation/FirstOrder/A1UxixiG2.lean) (2) · [`FirstOrder.A1UxixiLimit`](../SingularPerturbation/FirstOrder/A1UxixiLimit.lean) (34) · [`FirstOrder.A1UxixiPhys`](../SingularPerturbation/FirstOrder/A1UxixiPhys.lean) (1)

[`FirstOrder.Assemble`](../SingularPerturbation/FirstOrder/Assemble.lean) (1) · [`FirstOrder.ClosedTime`](../SingularPerturbation/FirstOrder/ClosedTime.lean) (3) · [`FirstOrder.FrozenSourceDecay`](../SingularPerturbation/FirstOrder/FrozenSourceDecay.lean) (1) · [`FirstOrder.Limits`](../SingularPerturbation/FirstOrder/Limits.lean) (2) · [`FirstOrder.MatchedTimePair`](../SingularPerturbation/FirstOrder/MatchedTimePair.lean) (1)

[`FirstOrder.Outer`](../SingularPerturbation/FirstOrder/Outer.lean) (1) · [`FirstOrder.P2`](../SingularPerturbation/FirstOrder/P2.lean) (2) · [`FirstOrder.Paths`](../SingularPerturbation/FirstOrder/Paths.lean) (4) · [`FirstOrder.R10Gap`](../SingularPerturbation/FirstOrder/R10Gap.lean) (3) · [`FirstOrder.R10Scalar`](../SingularPerturbation/FirstOrder/R10Scalar.lean) (1)

[`FirstOrder.R11Level`](../SingularPerturbation/FirstOrder/R11Level.lean) (23) · [`FirstOrder.R12D`](../SingularPerturbation/FirstOrder/R12D.lean) (9) · [`FirstOrder.R13Tail`](../SingularPerturbation/FirstOrder/R13Tail.lean) (8) · [`FirstOrder.R15Kernel`](../SingularPerturbation/FirstOrder/R15Kernel.lean) (7) · [`FirstOrder.R16Response`](../SingularPerturbation/FirstOrder/R16Response.lean) (14)

[`FirstOrder.R17Integral`](../SingularPerturbation/FirstOrder/R17Integral.lean) (2) · [`FirstOrder.R17Integrand_frozen`](../SingularPerturbation/FirstOrder/R17Integrand_frozen.lean) (4) · [`FirstOrder.R17Left`](../SingularPerturbation/FirstOrder/R17Left.lean) (9) · [`FirstOrder.R17Response`](../SingularPerturbation/FirstOrder/R17Response.lean) (2) · [`FirstOrder.R18Const`](../SingularPerturbation/FirstOrder/R18Const.lean) (5)

[`FirstOrder.R19Conv`](../SingularPerturbation/FirstOrder/R19Conv.lean) (2) · [`FirstOrder.R20Final`](../SingularPerturbation/FirstOrder/R20Final.lean) (1) · [`FirstOrder.R21Left`](../SingularPerturbation/FirstOrder/R21Left.lean) (3) · [`FirstOrder.R22Both`](../SingularPerturbation/FirstOrder/R22Both.lean) (2) · [`FirstOrder.R23A2i`](../SingularPerturbation/FirstOrder/R23A2i.lean) (20)

[`FirstOrder.R24A2ii`](../SingularPerturbation/FirstOrder/R24A2ii.lean) (5) · [`FirstOrder.R25A2iii`](../SingularPerturbation/FirstOrder/R25A2iii.lean) (15) · [`FirstOrder.R26A2iv`](../SingularPerturbation/FirstOrder/R26A2iv.lean) (16) · [`FirstOrder.R27BranchLeft`](../SingularPerturbation/FirstOrder/R27BranchLeft.lean) (3) · [`FirstOrder.R28Branches`](../SingularPerturbation/FirstOrder/R28Branches.lean) (8)

[`FirstOrder.R29SlopeBound`](../SingularPerturbation/FirstOrder/R29SlopeBound.lean) (14) · [`FirstOrder.R30JumpKiller`](../SingularPerturbation/FirstOrder/R30JumpKiller.lean) (16) · [`FirstOrder.R31CorrDiff`](../SingularPerturbation/FirstOrder/R31CorrDiff.lean) (2) · [`FirstOrder.R32Slopes`](../SingularPerturbation/FirstOrder/R32Slopes.lean) (15) · [`FirstOrder.R33CorrTime`](../SingularPerturbation/FirstOrder/R33CorrTime.lean) (7)

[`FirstOrder.R34CorrSpace`](../SingularPerturbation/FirstOrder/R34CorrSpace.lean) (7) · [`FirstOrder.R35LinOp`](../SingularPerturbation/FirstOrder/R35LinOp.lean) (10) · [`FirstOrder.R36WeightedGrad`](../SingularPerturbation/FirstOrder/R36WeightedGrad.lean) (6) · [`FirstOrder.R37FullUn2`](../SingularPerturbation/FirstOrder/R37FullUn2.lean) (13) · [`FirstOrder.R38CommonBound`](../SingularPerturbation/FirstOrder/R38CommonBound.lean) (10)

[`FirstOrder.R39FinalBound`](../SingularPerturbation/FirstOrder/R39FinalBound.lean) (27) · [`FirstOrder.R40AbsDerivBound`](../SingularPerturbation/FirstOrder/R40AbsDerivBound.lean) (5) · [`FirstOrder.R41NonlinearDiff`](../SingularPerturbation/FirstOrder/R41NonlinearDiff.lean) (7) · [`FirstOrder.R42UniformCoeff`](../SingularPerturbation/FirstOrder/R42UniformCoeff.lean) (19) · [`FirstOrder.R43EpsWeighted`](../SingularPerturbation/FirstOrder/R43EpsWeighted.lean) (1)

[`FirstOrder.R44ResidualDiff`](../SingularPerturbation/FirstOrder/R44ResidualDiff.lean) (3) · [`FirstOrder.R45ResidualChain`](../SingularPerturbation/FirstOrder/R45ResidualChain.lean) (7) · [`FirstOrder.R46HuxxReduce`](../SingularPerturbation/FirstOrder/R46HuxxReduce.lean) (4) · [`FirstOrder.R47Q0Second`](../SingularPerturbation/FirstOrder/R47Q0Second.lean) (1) · [`FirstOrder.R48PhiPiece`](../SingularPerturbation/FirstOrder/R48PhiPiece.lean) (4)

[`FirstOrder.R49RegPiece`](../SingularPerturbation/FirstOrder/R49RegPiece.lean) (6) · [`FirstOrder.R4Fix`](../SingularPerturbation/FirstOrder/R4Fix.lean) (6) · [`FirstOrder.R4Freeze`](../SingularPerturbation/FirstOrder/R4Freeze.lean) (2) · [`FirstOrder.R4Move`](../SingularPerturbation/FirstOrder/R4Move.lean) (4) · [`FirstOrder.R4Proof`](../SingularPerturbation/FirstOrder/R4Proof.lean) (1)

[`FirstOrder.R50RightHuxx`](../SingularPerturbation/FirstOrder/R50RightHuxx.lean) (4) · [`FirstOrder.R51RightPieces`](../SingularPerturbation/FirstOrder/R51RightPieces.lean) (3) · [`FirstOrder.R52RightReg`](../SingularPerturbation/FirstOrder/R52RightReg.lean) (6) · [`FirstOrder.R54MovingChain`](../SingularPerturbation/FirstOrder/R54MovingChain.lean) (1) · [`FirstOrder.R55MovingLeft`](../SingularPerturbation/FirstOrder/R55MovingLeft.lean) (1)

[`FirstOrder.R56MovingRight`](../SingularPerturbation/FirstOrder/R56MovingRight.lean) (1) · [`FirstOrder.R57Q0MovingPrep`](../SingularPerturbation/FirstOrder/R57Q0MovingPrep.lean) (2) · [`FirstOrder.R58Q0Moving`](../SingularPerturbation/FirstOrder/R58Q0Moving.lean) (2) · [`FirstOrder.R59PhiTime`](../SingularPerturbation/FirstOrder/R59PhiTime.lean) (2) · [`FirstOrder.R5Proto`](../SingularPerturbation/FirstOrder/R5Proto.lean) (3)

[`FirstOrder.R60RegTime`](../SingularPerturbation/FirstOrder/R60RegTime.lean) (2) · [`FirstOrder.R61Hut`](../SingularPerturbation/FirstOrder/R61Hut.lean) (2) · [`FirstOrder.R62ResidualFinal`](../SingularPerturbation/FirstOrder/R62ResidualFinal.lean) (2) · [`FirstOrder.R63BoundFinal`](../SingularPerturbation/FirstOrder/R63BoundFinal.lean) (1) · [`FirstOrder.R64SegEndpoints`](../SingularPerturbation/FirstOrder/R64SegEndpoints.lean) (15)

[`FirstOrder.R65Scratch`](../SingularPerturbation/FirstOrder/R65Scratch.lean) (8) · [`FirstOrder.R66Coeff`](../SingularPerturbation/FirstOrder/R66Coeff.lean) (12) · [`FirstOrder.R67RegValue`](../SingularPerturbation/FirstOrder/R67RegValue.lean) (7) · [`FirstOrder.R68Sign`](../SingularPerturbation/FirstOrder/R68Sign.lean) (10) · [`FirstOrder.R6B`](../SingularPerturbation/FirstOrder/R6B.lean) (25)

[`FirstOrder.R6C`](../SingularPerturbation/FirstOrder/R6C.lean) (4) · [`FirstOrder.R6D`](../SingularPerturbation/FirstOrder/R6D.lean) (16) · [`FirstOrder.R6Phys`](../SingularPerturbation/FirstOrder/R6Phys.lean) (16) · [`FirstOrder.R7C1`](../SingularPerturbation/FirstOrder/R7C1.lean) (4) · [`FirstOrder.R7Freeze`](../SingularPerturbation/FirstOrder/R7Freeze.lean) (1)

[`FirstOrder.R7Phys`](../SingularPerturbation/FirstOrder/R7Phys.lean) (13) · [`FirstOrder.R8Phys`](../SingularPerturbation/FirstOrder/R8Phys.lean) (15) · [`FirstOrder.R9Mass`](../SingularPerturbation/FirstOrder/R9Mass.lean) (10) · [`FirstOrder.R9Phys`](../SingularPerturbation/FirstOrder/R9Phys.lean) (1) · [`FirstOrder.Strip`](../SingularPerturbation/FirstOrder/Strip.lean) (2)


<a id="residual"></a>
## 一阶物理残量展开与修正中心

未修正 Un2 在两开侧的共同 O(ε) 窗口；修正中心的比较另需同一物理剖面及严格余量。 [实参示例](../examples/ResidualWindow.lean)。

[`FirstOrder.Inv_abs_residual_readonly`](../SingularPerturbation/FirstOrder/Inv_abs_residual_readonly.lean) (0) · [`FirstOrder.NextBlockTarget`](../SingularPerturbation/FirstOrder/NextBlockTarget.lean) (1) · [`FirstOrder.Rev100CUDiff`](../SingularPerturbation/FirstOrder/Rev100CUDiff.lean) (9) · [`FirstOrder.Rev101FP`](../SingularPerturbation/FirstOrder/Rev101FP.lean) (13) · [`FirstOrder.Rev102G2Background`](../SingularPerturbation/FirstOrder/Rev102G2Background.lean) (2)

[`FirstOrder.Rev104UxiExpand`](../SingularPerturbation/FirstOrder/Rev104UxiExpand.lean) (4) · [`FirstOrder.Rev107UxixiExpand`](../SingularPerturbation/FirstOrder/Rev107UxixiExpand.lean) (5) · [`FirstOrder.Rev109Q1HpA1`](../SingularPerturbation/FirstOrder/Rev109Q1HpA1.lean) (3) · [`FirstOrder.Rev110YSecondScalar`](../SingularPerturbation/FirstOrder/Rev110YSecondScalar.lean) (2) · [`FirstOrder.Rev111G2Decomp`](../SingularPerturbation/FirstOrder/Rev111G2Decomp.lean) (1)

[`FirstOrder.Rev112BGroup`](../SingularPerturbation/FirstOrder/Rev112BGroup.lean) (4) · [`FirstOrder.Rev113DeltaCoeff`](../SingularPerturbation/FirstOrder/Rev113DeltaCoeff.lean) (2) · [`FirstOrder.Rev114BUniform`](../SingularPerturbation/FirstOrder/Rev114BUniform.lean) (1) · [`FirstOrder.Rev114Scalar`](../SingularPerturbation/FirstOrder/Rev114Scalar.lean) (1) · [`FirstOrder.Rev115A0AX0`](../SingularPerturbation/FirstOrder/Rev115A0AX0.lean) (1)

[`FirstOrder.Rev116Regular`](../SingularPerturbation/FirstOrder/Rev116Regular.lean) (2) · [`FirstOrder.Rev117Ut2`](../SingularPerturbation/FirstOrder/Rev117Ut2.lean) (2) · [`FirstOrder.Rev118RegPxx`](../SingularPerturbation/FirstOrder/Rev118RegPxx.lean) (3) · [`FirstOrder.Rev119RightResidual`](../SingularPerturbation/FirstOrder/Rev119RightResidual.lean) (6) · [`FirstOrder.Rev120LeftScaleAndExpand`](../SingularPerturbation/FirstOrder/Rev120LeftScaleAndExpand.lean) (18)

[`FirstOrder.Rev121LeftG2Decomp`](../SingularPerturbation/FirstOrder/Rev121LeftG2Decomp.lean) (15) · [`FirstOrder.Rev122LeftUt2RegMxx`](../SingularPerturbation/FirstOrder/Rev122LeftUt2RegMxx.lean) (14) · [`FirstOrder.Rev123LeftTaylor`](../SingularPerturbation/FirstOrder/Rev123LeftTaylor.lean) (15) · [`FirstOrder.Rev124LeftBUniform`](../SingularPerturbation/FirstOrder/Rev124LeftBUniform.lean) (11) · [`FirstOrder.Rev125BothSidesResidual`](../SingularPerturbation/FirstOrder/Rev125BothSidesResidual.lean) (8)

[`FirstOrder.Rev126CorrCenterPackage`](../SingularPerturbation/FirstOrder/Rev126CorrCenterPackage.lean) (3) · [`FirstOrder.Rev15AllPhase`](../SingularPerturbation/FirstOrder/Rev15AllPhase.lean) (1) · [`FirstOrder.Rev15AllPhaseRight`](../SingularPerturbation/FirstOrder/Rev15AllPhaseRight.lean) (1) · [`FirstOrder.Rev15AllT`](../SingularPerturbation/FirstOrder/Rev15AllT.lean) (8) · [`FirstOrder.Rev15Assemble`](../SingularPerturbation/FirstOrder/Rev15Assemble.lean) (3)

[`FirstOrder.Rev15Composite`](../SingularPerturbation/FirstOrder/Rev15Composite.lean) (7) · [`FirstOrder.Rev15FarNear`](../SingularPerturbation/FirstOrder/Rev15FarNear.lean) (1) · [`FirstOrder.Rev15FarRegion`](../SingularPerturbation/FirstOrder/Rev15FarRegion.lean) (2) · [`FirstOrder.Rev15Joint`](../SingularPerturbation/FirstOrder/Rev15Joint.lean) (1) · [`FirstOrder.Rev15Main`](../SingularPerturbation/FirstOrder/Rev15Main.lean) (2)

[`FirstOrder.Rev15NearRegion`](../SingularPerturbation/FirstOrder/Rev15NearRegion.lean) (4) · [`FirstOrder.Rev15PeriodModulus`](../SingularPerturbation/FirstOrder/Rev15PeriodModulus.lean) (8) · [`FirstOrder.Rev15Periodic`](../SingularPerturbation/FirstOrder/Rev15Periodic.lean) (4) · [`FirstOrder.Rev15Segment`](../SingularPerturbation/FirstOrder/Rev15Segment.lean) (4) · [`FirstOrder.Rev15Sync2`](../SingularPerturbation/FirstOrder/Rev15Sync2.lean) (9)

[`FirstOrder.Rev15Tail`](../SingularPerturbation/FirstOrder/Rev15Tail.lean) (2) · [`FirstOrder.Rev15TailInstance`](../SingularPerturbation/FirstOrder/Rev15TailInstance.lean) (2) · [`FirstOrder.Rev15Un2Open`](../SingularPerturbation/FirstOrder/Rev15Un2Open.lean) (2) · [`FirstOrder.Rev15Un2OpenRight`](../SingularPerturbation/FirstOrder/Rev15Un2OpenRight.lean) (2) · [`FirstOrder.Rev15UniformMargin`](../SingularPerturbation/FirstOrder/Rev15UniformMargin.lean) (8)

[`FirstOrder.Rev15Window`](../SingularPerturbation/FirstOrder/Rev15Window.lean) (1) · [`FirstOrder.Rev15ZeroSlot`](../SingularPerturbation/FirstOrder/Rev15ZeroSlot.lean) (2) · [`FirstOrder.Rev16ConvInventory`](../SingularPerturbation/FirstOrder/Rev16ConvInventory.lean) (0) · [`FirstOrder.Rev17FactorSign`](../SingularPerturbation/FirstOrder/Rev17FactorSign.lean) (3) · [`FirstOrder.Rev18G2Factor`](../SingularPerturbation/FirstOrder/Rev18G2Factor.lean) (2)

[`FirstOrder.Rev19TimeDeriv`](../SingularPerturbation/FirstOrder/Rev19TimeDeriv.lean) (1) · [`FirstOrder.Rev22UintFunTime`](../SingularPerturbation/FirstOrder/Rev22UintFunTime.lean) (1) · [`FirstOrder.Rev23MovingChain`](../SingularPerturbation/FirstOrder/Rev23MovingChain.lean) (2) · [`FirstOrder.Rev24R61Values`](../SingularPerturbation/FirstOrder/Rev24R61Values.lean) (4) · [`FirstOrder.Rev25DirectionPair`](../SingularPerturbation/FirstOrder/Rev25DirectionPair.lean) (3)

[`FirstOrder.Rev26ChiVelocity`](../SingularPerturbation/FirstOrder/Rev26ChiVelocity.lean) (3) · [`FirstOrder.Rev27StripPair`](../SingularPerturbation/FirstOrder/Rev27StripPair.lean) (2) · [`FirstOrder.Rev28ValueGap`](../SingularPerturbation/FirstOrder/Rev28ValueGap.lean) (2) · [`FirstOrder.Rev29RegGap`](../SingularPerturbation/FirstOrder/Rev29RegGap.lean) (2) · [`FirstOrder.Rev30RegValueGap`](../SingularPerturbation/FirstOrder/Rev30RegValueGap.lean) (3)

[`FirstOrder.Rev32LayerGap`](../SingularPerturbation/FirstOrder/Rev32LayerGap.lean) (1) · [`FirstOrder.Rev34QpLayerGap`](../SingularPerturbation/FirstOrder/Rev34QpLayerGap.lean) (1) · [`FirstOrder.Rev36PhysUx`](../SingularPerturbation/FirstOrder/Rev36PhysUx.lean) (2) · [`FirstOrder.Rev37UxPieces`](../SingularPerturbation/FirstOrder/Rev37UxPieces.lean) (4) · [`FirstOrder.Rev39SpatialIds`](../SingularPerturbation/FirstOrder/Rev39SpatialIds.lean) (2)

[`FirstOrder.Rev40OuterSlice`](../SingularPerturbation/FirstOrder/Rev40OuterSlice.lean) (1) · [`FirstOrder.Rev41FourTerm`](../SingularPerturbation/FirstOrder/Rev41FourTerm.lean) (1) · [`FirstOrder.Rev42Un2FourTerm`](../SingularPerturbation/FirstOrder/Rev42Un2FourTerm.lean) (1) · [`FirstOrder.Rev43TimeFixedX`](../SingularPerturbation/FirstOrder/Rev43TimeFixedX.lean) (1) · [`FirstOrder.Rev44MovingSide`](../SingularPerturbation/FirstOrder/Rev44MovingSide.lean) (1)

[`FirstOrder.Rev47Ut2SubUt`](../SingularPerturbation/FirstOrder/Rev47Ut2SubUt.lean) (1) · [`FirstOrder.Rev49UxValue`](../SingularPerturbation/FirstOrder/Rev49UxValue.lean) (1) · [`FirstOrder.Rev51UxixiConv`](../SingularPerturbation/FirstOrder/Rev51UxixiConv.lean) (2) · [`FirstOrder.Rev52UxixiSq`](../SingularPerturbation/FirstOrder/Rev52UxixiSq.lean) (1) · [`FirstOrder.Rev55G2Scale`](../SingularPerturbation/FirstOrder/Rev55G2Scale.lean) (1)

[`FirstOrder.Rev56SingleTerm`](../SingularPerturbation/FirstOrder/Rev56SingleTerm.lean) (2) · [`FirstOrder.Rev57SlopeTail`](../SingularPerturbation/FirstOrder/Rev57SlopeTail.lean) (2) · [`FirstOrder.Rev58ExpTail`](../SingularPerturbation/FirstOrder/Rev58ExpTail.lean) (2) · [`FirstOrder.Rev59PolyTail`](../SingularPerturbation/FirstOrder/Rev59PolyTail.lean) (1) · [`FirstOrder.Rev61SlotIdentity`](../SingularPerturbation/FirstOrder/Rev61SlotIdentity.lean) (1)

[`FirstOrder.Rev66ChartGeom`](../SingularPerturbation/FirstOrder/Rev66ChartGeom.lean) (2) · [`FirstOrder.Rev67RegPBound`](../SingularPerturbation/FirstOrder/Rev67RegPBound.lean) (1) · [`FirstOrder.Rev69T2`](../SingularPerturbation/FirstOrder/Rev69T2.lean) (1) · [`FirstOrder.Rev71HDir`](../SingularPerturbation/FirstOrder/Rev71HDir.lean) (2) · [`FirstOrder.Rev73DCont`](../SingularPerturbation/FirstOrder/Rev73DCont.lean) (3)

[`FirstOrder.Rev77DirBound`](../SingularPerturbation/FirstOrder/Rev77DirBound.lean) (3) · [`FirstOrder.Rev78OneSub`](../SingularPerturbation/FirstOrder/Rev78OneSub.lean) (1) · [`FirstOrder.Rev80HDeriv`](../SingularPerturbation/FirstOrder/Rev80HDeriv.lean) (2) · [`FirstOrder.Rev84T1a`](../SingularPerturbation/FirstOrder/Rev84T1a.lean) (2) · [`FirstOrder.Rev86T1`](../SingularPerturbation/FirstOrder/Rev86T1.lean) (1)

[`FirstOrder.Rev88StateSecond`](../SingularPerturbation/FirstOrder/Rev88StateSecond.lean) (1) · [`FirstOrder.Rev89DeltaZ`](../SingularPerturbation/FirstOrder/Rev89DeltaZ.lean) (2) · [`FirstOrder.Rev91V1`](../SingularPerturbation/FirstOrder/Rev91V1.lean) (2) · [`FirstOrder.Rev92V1Bound`](../SingularPerturbation/FirstOrder/Rev92V1Bound.lean) (1) · [`FirstOrder.Rev93DeltaZIncrement`](../SingularPerturbation/FirstOrder/Rev93DeltaZIncrement.lean) (14)

[`FirstOrder.Rev94CoeffTaylor`](../SingularPerturbation/FirstOrder/Rev94CoeffTaylor.lean) (19) · [`FirstOrder.Rev95G2Residual`](../SingularPerturbation/FirstOrder/Rev95G2Residual.lean) (15) · [`FirstOrder.Rev96G2SecondOrder`](../SingularPerturbation/FirstOrder/Rev96G2SecondOrder.lean) (8) · [`FirstOrder.Rev97OuterHessian`](../SingularPerturbation/FirstOrder/Rev97OuterHessian.lean) (6) · [`FirstOrder.Rev98JcCompare`](../SingularPerturbation/FirstOrder/Rev98JcCompare.lean) (4)

[`FirstOrder.Rev99XSegmentStay`](../SingularPerturbation/FirstOrder/Rev99XSegmentStay.lean) (2)


<a id="second"></a>
## 二阶闭侧、系数与外围修正

合法线段上的 Taylor 与 Peano 估计、正则系数和各阶导数。 [实参示例](../examples/SecondOrderStages.lean)。

[`ClosedSideTaylor`](../SingularPerturbation/ClosedSideTaylor.lean) (23) · [`Peano`](../SingularPerturbation/Peano.lean) (17) · [`SecondOrder.NextBlockTarget_SecondOrderBarrier`](../SingularPerturbation/SecondOrder/NextBlockTarget_SecondOrderBarrier.lean) (39) · [`SecondOrder.Rev128SecBase`](../SingularPerturbation/SecondOrder/Rev128SecBase.lean) (52) · [`SecondOrder.Rev128SecBudget`](../SingularPerturbation/SecondOrder/Rev128SecBudget.lean) (2)

[`SecondOrder.Rev128SecC4Contract`](../SingularPerturbation/SecondOrder/Rev128SecC4Contract.lean) (10) · [`SecondOrder.Rev128SecChi`](../SingularPerturbation/SecondOrder/Rev128SecChi.lean) (66) · [`SecondOrder.Rev128SecClampFam`](../SingularPerturbation/SecondOrder/Rev128SecClampFam.lean) (32) · [`SecondOrder.Rev128SecCoefTT`](../SingularPerturbation/SecondOrder/Rev128SecCoefTT.lean) (15) · [`SecondOrder.Rev128SecCoeffC3`](../SingularPerturbation/SecondOrder/Rev128SecCoeffC3.lean) (14)

[`SecondOrder.Rev128SecCorrC2`](../SingularPerturbation/SecondOrder/Rev128SecCorrC2.lean) (15) · [`SecondOrder.Rev128SecCurveSecond`](../SingularPerturbation/SecondOrder/Rev128SecCurveSecond.lean) (6) · [`SecondOrder.Rev128SecDecay`](../SingularPerturbation/SecondOrder/Rev128SecDecay.lean) (6) · [`SecondOrder.Rev128SecFamJoint`](../SingularPerturbation/SecondOrder/Rev128SecFamJoint.lean) (21) · [`SecondOrder.Rev128SecFamRatio`](../SingularPerturbation/SecondOrder/Rev128SecFamRatio.lean) (26)

[`SecondOrder.Rev128SecFamSide`](../SingularPerturbation/SecondOrder/Rev128SecFamSide.lean) (44) · [`SecondOrder.Rev128SecFamSource`](../SingularPerturbation/SecondOrder/Rev128SecFamSource.lean) (7) · [`SecondOrder.Rev128SecFamTJoint`](../SingularPerturbation/SecondOrder/Rev128SecFamTJoint.lean) (6) · [`SecondOrder.Rev128SecInverseFamily`](../SingularPerturbation/SecondOrder/Rev128SecInverseFamily.lean) (16) · [`SecondOrder.Rev128SecMassAE`](../SingularPerturbation/SecondOrder/Rev128SecMassAE.lean) (7)

[`SecondOrder.Rev128SecMassC2`](../SingularPerturbation/SecondOrder/Rev128SecMassC2.lean) (58) · [`SecondOrder.Rev128SecMu`](../SingularPerturbation/SecondOrder/Rev128SecMu.lean) (17) · [`SecondOrder.Rev128SecMuPos`](../SingularPerturbation/SecondOrder/Rev128SecMuPos.lean) (29) · [`SecondOrder.Rev128SecOuter`](../SingularPerturbation/SecondOrder/Rev128SecOuter.lean) (32) · [`SecondOrder.Rev128SecOuterClose`](../SingularPerturbation/SecondOrder/Rev128SecOuterClose.lean) (15)

[`SecondOrder.Rev128SecOuterData`](../SingularPerturbation/SecondOrder/Rev128SecOuterData.lean) (10) · [`SecondOrder.Rev128SecOuterDeriv`](../SingularPerturbation/SecondOrder/Rev128SecOuterDeriv.lean) (20) · [`SecondOrder.Rev128SecOuterDt`](../SingularPerturbation/SecondOrder/Rev128SecOuterDt.lean) (14) · [`SecondOrder.Rev128SecOuterEq`](../SingularPerturbation/SecondOrder/Rev128SecOuterEq.lean) (10) · [`SecondOrder.Rev128SecOuterLimit`](../SingularPerturbation/SecondOrder/Rev128SecOuterLimit.lean) (7)

[`SecondOrder.Rev128SecOuterSource2`](../SingularPerturbation/SecondOrder/Rev128SecOuterSource2.lean) (11) · [`SecondOrder.Rev128SecOuterTime`](../SingularPerturbation/SecondOrder/Rev128SecOuterTime.lean) (9) · [`SecondOrder.Rev128SecOuterTime2`](../SingularPerturbation/SecondOrder/Rev128SecOuterTime2.lean) (18) · [`SecondOrder.Rev128SecP0C3`](../SingularPerturbation/SecondOrder/Rev128SecP0C3.lean) (29) · [`SecondOrder.Rev128SecP1C2`](../SingularPerturbation/SecondOrder/Rev128SecP1C2.lean) (59)

[`SecondOrder.Rev128SecP1C2Coef`](../SingularPerturbation/SecondOrder/Rev128SecP1C2Coef.lean) (43) · [`SecondOrder.Rev128SecP1C2Delta`](../SingularPerturbation/SecondOrder/Rev128SecP1C2Delta.lean) (67) · [`SecondOrder.Rev128SecP1C2Den`](../SingularPerturbation/SecondOrder/Rev128SecP1C2Den.lean) (7) · [`SecondOrder.Rev128SecP1C2Reduce`](../SingularPerturbation/SecondOrder/Rev128SecP1C2Reduce.lean) (5) · [`SecondOrder.Rev128SecP1Parts`](../SingularPerturbation/SecondOrder/Rev128SecP1Parts.lean) (16)

[`SecondOrder.Rev128SecParamIntegralC3`](../SingularPerturbation/SecondOrder/Rev128SecParamIntegralC3.lean) (9) · [`SecondOrder.Rev128SecParamIntegralWithin`](../SingularPerturbation/SecondOrder/Rev128SecParamIntegralWithin.lean) (9) · [`SecondOrder.Rev128SecPhiLower`](../SingularPerturbation/SecondOrder/Rev128SecPhiLower.lean) (10) · [`SecondOrder.Rev128SecPhiLower2`](../SingularPerturbation/SecondOrder/Rev128SecPhiLower2.lean) (11) · [`SecondOrder.Rev128SecQcandT2`](../SingularPerturbation/SecondOrder/Rev128SecQcandT2.lean) (10)

[`SecondOrder.Rev128SecQcandT3`](../SingularPerturbation/SecondOrder/Rev128SecQcandT3.lean) (12) · [`SecondOrder.Rev128SecQcandT4`](../SingularPerturbation/SecondOrder/Rev128SecQcandT4.lean) (22) · [`SecondOrder.Rev128SecQcandT5`](../SingularPerturbation/SecondOrder/Rev128SecQcandT5.lean) (21) · [`SecondOrder.Rev128SecQcandT6`](../SingularPerturbation/SecondOrder/Rev128SecQcandT6.lean) (8) · [`SecondOrder.Rev128SecQcandT7`](../SingularPerturbation/SecondOrder/Rev128SecQcandT7.lean) (7)

[`SecondOrder.Rev128SecRightPhysical`](../SingularPerturbation/SecondOrder/Rev128SecRightPhysical.lean) (16) · [`SecondOrder.Rev128SecSpaceGain`](../SingularPerturbation/SecondOrder/Rev128SecSpaceGain.lean) (19) · [`SecondOrder.Rev128SecU1Box`](../SingularPerturbation/SecondOrder/Rev128SecU1Box.lean) (15) · [`SecondOrder.Rev128SecU1C1`](../SingularPerturbation/SecondOrder/Rev128SecU1C1.lean) (37) · [`SecondOrder.Rev128SecU1C2`](../SingularPerturbation/SecondOrder/Rev128SecU1C2.lean) (8)

[`SecondOrder.Rev128SecU2Dir`](../SingularPerturbation/SecondOrder/Rev128SecU2Dir.lean) (30) · [`SecondOrder.Rev128SecU2Fields`](../SingularPerturbation/SecondOrder/Rev128SecU2Fields.lean) (13) · [`SecondOrder.Rev128SecU2Periodic`](../SingularPerturbation/SecondOrder/Rev128SecU2Periodic.lean) (35) · [`SecondOrder.Rev128SecU2Val`](../SingularPerturbation/SecondOrder/Rev128SecU2Val.lean) (10)


<a id="q0"></a>
## 二阶构造中的 Q₀ 与半轴剖面

参数化的前导层、尾界、导数与系数配对。 [实参示例](../examples/SecondOrderStages.lean)。

[`SecondOrder.Rev128SecFamQ0`](../SingularPerturbation/SecondOrder/Rev128SecFamQ0.lean) (44) · [`SecondOrder.Rev128SecHalfLineKernel`](../SingularPerturbation/SecondOrder/Rev128SecHalfLineKernel.lean) (13) · [`SecondOrder.Rev128SecHalfLineOpen`](../SingularPerturbation/SecondOrder/Rev128SecHalfLineOpen.lean) (6) · [`SecondOrder.Rev128SecHalfLineParamC2`](../SingularPerturbation/SecondOrder/Rev128SecHalfLineParamC2.lean) (12) · [`SecondOrder.Rev128SecHalfLineParamSharp`](../SingularPerturbation/SecondOrder/Rev128SecHalfLineParamSharp.lean) (4)

[`SecondOrder.Rev128SecQ0Barrier`](../SingularPerturbation/SecondOrder/Rev128SecQ0Barrier.lean) (12) · [`SecondOrder.Rev128SecQ0C3`](../SingularPerturbation/SecondOrder/Rev128SecQ0C3.lean) (8) · [`SecondOrder.Rev128SecQ0Class`](../SingularPerturbation/SecondOrder/Rev128SecQ0Class.lean) (7) · [`SecondOrder.Rev128SecQ0Full`](../SingularPerturbation/SecondOrder/Rev128SecQ0Full.lean) (14) · [`SecondOrder.Rev128SecQ0FullNine`](../SingularPerturbation/SecondOrder/Rev128SecQ0FullNine.lean) (100)

[`SecondOrder.Rev128SecQ0FullTail`](../SingularPerturbation/SecondOrder/Rev128SecQ0FullTail.lean) (15) · [`SecondOrder.Rev128SecQ0JetId`](../SingularPerturbation/SecondOrder/Rev128SecQ0JetId.lean) (11) · [`SecondOrder.Rev128SecQ0Reg`](../SingularPerturbation/SecondOrder/Rev128SecQ0Reg.lean) (14) · [`SecondOrder.Rev128SecQ0Smooth`](../SingularPerturbation/SecondOrder/Rev128SecQ0Smooth.lean) (8) · [`SecondOrder.Rev128SecQ0Tail`](../SingularPerturbation/SecondOrder/Rev128SecQ0Tail.lean) (1)

[`SecondOrder.Rev128SecQ0Tail20`](../SingularPerturbation/SecondOrder/Rev128SecQ0Tail20.lean) (2) · [`SecondOrder.Rev128SecQ0Tail20Calc`](../SingularPerturbation/SecondOrder/Rev128SecQ0Tail20Calc.lean) (7) · [`SecondOrder.Rev128SecQ0Tail20Mixed`](../SingularPerturbation/SecondOrder/Rev128SecQ0Tail20Mixed.lean) (15) · [`SecondOrder.Rev128SecQ0Tail20Third`](../SingularPerturbation/SecondOrder/Rev128SecQ0Tail20Third.lean) (13) · [`SecondOrder.Rev128SecQ0Tail20Time`](../SingularPerturbation/SecondOrder/Rev128SecQ0Tail20Time.lean) (55)

[`SecondOrder.Rev128SecQ0TailB0`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB0.lean) (38) · [`SecondOrder.Rev128SecQ0TailB1`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1.lean) (2) · [`SecondOrder.Rev128SecQ0TailB1A`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1A.lean) (14) · [`SecondOrder.Rev128SecQ0TailB1C`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1C.lean) (4) · [`SecondOrder.Rev128SecQ0TailB1End`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1End.lean) (16)

[`SecondOrder.Rev128SecQ0TailB1Prep`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1Prep.lean) (14) · [`SecondOrder.Rev128SecQ0TailB1R`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1R.lean) (15) · [`SecondOrder.Rev128SecQ0TailB1T`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1T.lean) (7) · [`SecondOrder.Rev128SecQ0TailB1U`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1U.lean) (6) · [`SecondOrder.Rev128SecQ0TailB1V`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1V.lean) (7)

[`SecondOrder.Rev128SecQ0TailB1W`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailB1W.lean) (7) · [`SecondOrder.Rev128SecQ0TailC1`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailC1.lean) (23) · [`SecondOrder.Rev128SecQ0TailCore`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailCore.lean) (3) · [`SecondOrder.Rev128SecQ0TailRatioWithin`](../SingularPerturbation/SecondOrder/Rev128SecQ0TailRatioWithin.lean) (1) · [`SecondOrder.Rev128SecQ1BarQ0`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarQ0.lean) (3)


<a id="q1"></a>
## 二阶构造中的 Q₁、参数射流及真实源商

一阶校正层族、两号源项和固定窗口的导数及极限。 [实参示例](../examples/SecondOrderStages.lean)。

[`SecondOrder.Rev128SecQ1BarCand`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarCand.lean) (20) · [`SecondOrder.Rev128SecQ1BarClass`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarClass.lean) (23) · [`SecondOrder.Rev128SecQ1BarCoefficientExpansion`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarCoefficientExpansion.lean) (2) · [`SecondOrder.Rev128SecQ1BarCurve3`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarCurve3.lean) (3) · [`SecondOrder.Rev128SecQ1BarFixedJets`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarFixedJets.lean) (6)

[`SecondOrder.Rev128SecQ1BarJetSlots`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarJetSlots.lean) (5) · [`SecondOrder.Rev128SecQ1BarLevel`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarLevel.lean) (7) · [`SecondOrder.Rev128SecQ1BarLimit`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarLimit.lean) (13) · [`SecondOrder.Rev128SecQ1BarLowerCancel`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarLowerCancel.lean) (6) · [`SecondOrder.Rev128SecQ1BarOuterExact`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarOuterExact.lean) (10)

[`SecondOrder.Rev128SecQ1BarOuterTraces`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarOuterTraces.lean) (19) · [`SecondOrder.Rev128SecQ1BarPathDeriv`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarPathDeriv.lean) (5) · [`SecondOrder.Rev128SecQ1BarPathExpansion`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarPathExpansion.lean) (1) · [`SecondOrder.Rev128SecQ1BarPathJetBase`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarPathJetBase.lean) (12) · [`SecondOrder.Rev128SecQ1BarPolyTaylor`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarPolyTaylor.lean) (10)

[`SecondOrder.Rev128SecQ1BarRayTaylor`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarRayTaylor.lean) (4) · [`SecondOrder.Rev128SecQ1BarScalars`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarScalars.lean) (7) · [`SecondOrder.Rev128SecQ1BarSourceC1`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarSourceC1.lean) (61) · [`SecondOrder.Rev128SecQ1BarSourceTail`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarSourceTail.lean) (2) · [`SecondOrder.Rev128SecQ1BarTail`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarTail.lean) (20)

[`SecondOrder.Rev128SecQ1BarTaylor`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarTaylor.lean) (1) · [`SecondOrder.Rev128SecQ1BarUniformTaylor`](../SingularPerturbation/SecondOrder/Rev128SecQ1BarUniformTaylor.lean) (6) · [`SecondOrder.Rev128SecQ1Both`](../SingularPerturbation/SecondOrder/Rev128SecQ1Both.lean) (6) · [`SecondOrder.Rev128SecQ1Bridge`](../SingularPerturbation/SecondOrder/Rev128SecQ1Bridge.lean) (4) · [`SecondOrder.Rev128SecQ1BridgePlus`](../SingularPerturbation/SecondOrder/Rev128SecQ1BridgePlus.lean) (2)

[`SecondOrder.Rev128SecQ1Data`](../SingularPerturbation/SecondOrder/Rev128SecQ1Data.lean) (18) · [`SecondOrder.Rev128SecQ1Decay`](../SingularPerturbation/SecondOrder/Rev128SecQ1Decay.lean) (8) · [`SecondOrder.Rev128SecQ1FreeEquation`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeEquation.lean) (3) · [`SecondOrder.Rev128SecQ1FreeFlux`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeFlux.lean) (19) · [`SecondOrder.Rev128SecQ1FreeIVP`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeIVP.lean) (5)

[`SecondOrder.Rev128SecQ1FreeJets`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeJets.lean) (6) · [`SecondOrder.Rev128SecQ1FreeMass`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeMass.lean) (5) · [`SecondOrder.Rev128SecQ1FreeRegular`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeRegular.lean) (24) · [`SecondOrder.Rev128SecQ1FreeSource`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeSource.lean) (6) · [`SecondOrder.Rev128SecQ1FreeSourceTail`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeSourceTail.lean) (10)

[`SecondOrder.Rev128SecQ1FreeTail`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeTail.lean) (1) · [`SecondOrder.Rev128SecQ1FreeVolterra`](../SingularPerturbation/SecondOrder/Rev128SecQ1FreeVolterra.lean) (6) · [`SecondOrder.Rev128SecQ1PlusData`](../SingularPerturbation/SecondOrder/Rev128SecQ1PlusData.lean) (3) · [`SecondOrder.Rev128SecQ1Right`](../SingularPerturbation/SecondOrder/Rev128SecQ1Right.lean) (11) · [`SecondOrder.Rev128SecQ1Side`](../SingularPerturbation/SecondOrder/Rev128SecQ1Side.lean) (20)


<a id="q2"></a>
## 二阶构造中的 Q₂ 与外层 P₂

非齐次层、二阶校正、射线展开与余项估计。 [实参示例](../examples/SecondOrderStages.lean)。

[`SecondOrder.Rev128SecP2LayerTraces`](../SingularPerturbation/SecondOrder/Rev128SecP2LayerTraces.lean) (11) · [`SecondOrder.Rev128SecP2Level`](../SingularPerturbation/SecondOrder/Rev128SecP2Level.lean) (10) · [`SecondOrder.Rev128SecP2Match`](../SingularPerturbation/SecondOrder/Rev128SecP2Match.lean) (14) · [`SecondOrder.Rev128SecP2Taylor`](../SingularPerturbation/SecondOrder/Rev128SecP2Taylor.lean) (3) · [`SecondOrder.Rev128SecP2Traces`](../SingularPerturbation/SecondOrder/Rev128SecP2Traces.lean) (18)

[`SecondOrder.Rev128SecQ2AtomInst`](../SingularPerturbation/SecondOrder/Rev128SecQ2AtomInst.lean) (10) · [`SecondOrder.Rev128SecQ2Atoms`](../SingularPerturbation/SecondOrder/Rev128SecQ2Atoms.lean) (30) · [`SecondOrder.Rev128SecQ2BoxTaylor`](../SingularPerturbation/SecondOrder/Rev128SecQ2BoxTaylor.lean) (18) · [`SecondOrder.Rev128SecQ2CandEq`](../SingularPerturbation/SecondOrder/Rev128SecQ2CandEq.lean) (24) · [`SecondOrder.Rev128SecQ2ChartLift`](../SingularPerturbation/SecondOrder/Rev128SecQ2ChartLift.lean) (13)

[`SecondOrder.Rev128SecQ2Class`](../SingularPerturbation/SecondOrder/Rev128SecQ2Class.lean) (29) · [`SecondOrder.Rev128SecQ2CoefBound`](../SingularPerturbation/SecondOrder/Rev128SecQ2CoefBound.lean) (13) · [`SecondOrder.Rev128SecQ2CurveDone`](../SingularPerturbation/SecondOrder/Rev128SecQ2CurveDone.lean) (18) · [`SecondOrder.Rev128SecQ2CurveExp`](../SingularPerturbation/SecondOrder/Rev128SecQ2CurveExp.lean) (6) · [`SecondOrder.Rev128SecQ2DiffBound`](../SingularPerturbation/SecondOrder/Rev128SecQ2DiffBound.lean) (16)

[`SecondOrder.Rev128SecQ2DirBound`](../SingularPerturbation/SecondOrder/Rev128SecQ2DirBound.lean) (22) · [`SecondOrder.Rev128SecQ2Eq`](../SingularPerturbation/SecondOrder/Rev128SecQ2Eq.lean) (3) · [`SecondOrder.Rev128SecQ2EqInst`](../SingularPerturbation/SecondOrder/Rev128SecQ2EqInst.lean) (5) · [`SecondOrder.Rev128SecQ2Explicit`](../SingularPerturbation/SecondOrder/Rev128SecQ2Explicit.lean) (38) · [`SecondOrder.Rev128SecQ2Hestenes`](../SingularPerturbation/SecondOrder/Rev128SecQ2Hestenes.lean) (12)

[`SecondOrder.Rev128SecQ2HestenesC1`](../SingularPerturbation/SecondOrder/Rev128SecQ2HestenesC1.lean) (7) · [`SecondOrder.Rev128SecQ2HestenesZero`](../SingularPerturbation/SecondOrder/Rev128SecQ2HestenesZero.lean) (17) · [`SecondOrder.Rev128SecQ2JetCalc`](../SingularPerturbation/SecondOrder/Rev128SecQ2JetCalc.lean) (34) · [`SecondOrder.Rev128SecQ2LayerJets`](../SingularPerturbation/SecondOrder/Rev128SecQ2LayerJets.lean) (7) · [`SecondOrder.Rev128SecQ2Limit`](../SingularPerturbation/SecondOrder/Rev128SecQ2Limit.lean) (2)

[`SecondOrder.Rev128SecQ2Mass`](../SingularPerturbation/SecondOrder/Rev128SecQ2Mass.lean) (4) · [`SecondOrder.Rev128SecQ2OuterId`](../SingularPerturbation/SecondOrder/Rev128SecQ2OuterId.lean) (13) · [`SecondOrder.Rev128SecQ2OuterXi`](../SingularPerturbation/SecondOrder/Rev128SecQ2OuterXi.lean) (4) · [`SecondOrder.Rev128SecQ2PeanoToolkit`](../SingularPerturbation/SecondOrder/Rev128SecQ2PeanoToolkit.lean) (1) · [`SecondOrder.Rev128SecQ2PiecesInv`](../SingularPerturbation/SecondOrder/Rev128SecQ2PiecesInv.lean) (10)

[`SecondOrder.Rev128SecQ2PrimC1`](../SingularPerturbation/SecondOrder/Rev128SecQ2PrimC1.lean) (2) · [`SecondOrder.Rev128SecQ2Resp`](../SingularPerturbation/SecondOrder/Rev128SecQ2Resp.lean) (12) · [`SecondOrder.Rev128SecQ2Scalars`](../SingularPerturbation/SecondOrder/Rev128SecQ2Scalars.lean) (7) · [`SecondOrder.Rev128SecQ2SelfIntegral`](../SingularPerturbation/SecondOrder/Rev128SecQ2SelfIntegral.lean) (2) · [`SecondOrder.Rev128SecQ2Source`](../SingularPerturbation/SecondOrder/Rev128SecQ2Source.lean) (18)

[`SecondOrder.Rev128SecQ2SourceBound`](../SingularPerturbation/SecondOrder/Rev128SecQ2SourceBound.lean) (207) · [`SecondOrder.Rev128SecQ2SourceC1`](../SingularPerturbation/SecondOrder/Rev128SecQ2SourceC1.lean) (128) · [`SecondOrder.Rev128SecQ2SourceInst`](../SingularPerturbation/SecondOrder/Rev128SecQ2SourceInst.lean) (18) · [`SecondOrder.Rev128SecQ2SourceTail`](../SingularPerturbation/SecondOrder/Rev128SecQ2SourceTail.lean) (55) · [`SecondOrder.Rev128SecQ2SrcAtoms`](../SingularPerturbation/SecondOrder/Rev128SecQ2SrcAtoms.lean) (51)

[`SecondOrder.Rev128SecQ2Tail`](../SingularPerturbation/SecondOrder/Rev128SecQ2Tail.lean) (13) · [`SecondOrder.Rev128SecQ2TailBase`](../SingularPerturbation/SecondOrder/Rev128SecQ2TailBase.lean) (23) · [`SecondOrder.Rev128SecQ2Taylor`](../SingularPerturbation/SecondOrder/Rev128SecQ2Taylor.lean) (6) · [`SecondOrder.Rev128SecQ2Time`](../SingularPerturbation/SecondOrder/Rev128SecQ2Time.lean) (5) · [`SecondOrder.Rev128SecQ2TimeFull`](../SingularPerturbation/SecondOrder/Rev128SecQ2TimeFull.lean) (2)

[`SecondOrder.Rev128SecQ2TimeLim`](../SingularPerturbation/SecondOrder/Rev128SecQ2TimeLim.lean) (4) · [`SecondOrder.Rev128SecQ2TimeLimit`](../SingularPerturbation/SecondOrder/Rev128SecQ2TimeLimit.lean) (4) · [`SecondOrder.Rev128SecQ2TimeZero`](../SingularPerturbation/SecondOrder/Rev128SecQ2TimeZero.lean) (6) · [`SecondOrder.Rev128SecQ2TriTaylor`](../SingularPerturbation/SecondOrder/Rev128SecQ2TriTaylor.lean) (12) · [`SecondOrder.Rev128SecQ2XiFull`](../SingularPerturbation/SecondOrder/Rev128SecQ2XiFull.lean) (3)

[`SecondOrder.Rev128SecQ2Xixi`](../SingularPerturbation/SecondOrder/Rev128SecQ2Xixi.lean) (8) · [`SecondOrder.Rev128SecQ2XixiLimit`](../SingularPerturbation/SecondOrder/Rev128SecQ2XixiLimit.lean) (22)


<a id="finish"></a>
## 二阶匹配、共同窗口与界面跳量

同一代表、正窗口、中心三次匹配与上下斜率跳；尚非三区有符号残量。 [实参示例](../examples/SecondOrderStages.lean)。

[`SecondOrder.Rev128SecFinalAssembly`](../SingularPerturbation/SecondOrder/Rev128SecFinalAssembly.lean) (6) · [`SecondOrder.Rev128SecFinalBase`](../SingularPerturbation/SecondOrder/Rev128SecFinalBase.lean) (10) · [`SecondOrder.Rev128SecFinalContinuity`](../SingularPerturbation/SecondOrder/Rev128SecFinalContinuity.lean) (7) · [`SecondOrder.Rev128SecFinalDelta`](../SingularPerturbation/SecondOrder/Rev128SecFinalDelta.lean) (21) · [`SecondOrder.Rev128SecFinalGain`](../SingularPerturbation/SecondOrder/Rev128SecFinalGain.lean) (6)

[`SecondOrder.Rev128SecFinalMatch`](../SingularPerturbation/SecondOrder/Rev128SecFinalMatch.lean) (12) · [`SecondOrder.Rev128SecFinalMatchQ0`](../SingularPerturbation/SecondOrder/Rev128SecFinalMatchQ0.lean) (10) · [`SecondOrder.Rev128SecFinalNearJetBase`](../SingularPerturbation/SecondOrder/Rev128SecFinalNearJetBase.lean) (8) · [`SecondOrder.Rev128SecFinalNearJets`](../SingularPerturbation/SecondOrder/Rev128SecFinalNearJets.lean) (9) · [`SecondOrder.Rev128SecFinalNearRem`](../SingularPerturbation/SecondOrder/Rev128SecFinalNearRem.lean) (7)

[`SecondOrder.Rev128SecFinalOrder`](../SingularPerturbation/SecondOrder/Rev128SecFinalOrder.lean) (9) · [`SecondOrder.Rev128SecFinalOuterJets`](../SingularPerturbation/SecondOrder/Rev128SecFinalOuterJets.lean) (27) · [`SecondOrder.Rev128SecFinalState`](../SingularPerturbation/SecondOrder/Rev128SecFinalState.lean) (12) · [`SecondOrder.Rev128SecFinalStateBounds`](../SingularPerturbation/SecondOrder/Rev128SecFinalStateBounds.lean) (4) · [`SecondOrder.Rev128SecFinalTraces`](../SingularPerturbation/SecondOrder/Rev128SecFinalTraces.lean) (24)

[`SecondOrder.Rev128SecPhiLowerFinal`](../SingularPerturbation/SecondOrder/Rev128SecPhiLowerFinal.lean) (8) · [`SecondOrder.Rev128SecStagePack`](../SingularPerturbation/SecondOrder/Rev128SecStagePack.lean) (5) · [`SecondOrder.Rev128SecStagePackQ1Bar`](../SingularPerturbation/SecondOrder/Rev128SecStagePackQ1Bar.lean) (4) · [`SecondOrder.Rev128SecStagePackQ2`](../SingularPerturbation/SecondOrder/Rev128SecStagePackQ2.lean) (5) · [`SecondOrder.Rev128SecStagePackQ2P2`](../SingularPerturbation/SecondOrder/Rev128SecStagePackQ2P2.lean) (5)


<a id="legacy"></a>
## 独立历史工具与模型

可独立使用的余项降阶、周期映射、闭端值空间、控制反演和系数恒等式。 [实参示例](../examples/LegacyBranches.lean)。

[`Historical.A1PathJet`](../SingularPerturbation/Historical/A1PathJet.lean) (7) · [`Historical.Away`](../SingularPerturbation/Historical/Away.lean) (1) · [`Historical.DampedLayer`](../SingularPerturbation/Historical/DampedLayer.lean) (6) · [`Historical.PeriodMap`](../SingularPerturbation/Historical/PeriodMap.lean) (2) · [`Historical.ReducedBoundaryControl`](../SingularPerturbation/Historical/ReducedBoundaryControl.lean) (5)

[`Historical.Rev106Uxixi`](../SingularPerturbation/Historical/Rev106Uxixi.lean) (4) · [`Historical.Rev109G2Decomp`](../SingularPerturbation/Historical/Rev109G2Decomp.lean) (3) · [`Historical.Rev110G2Instantiate`](../SingularPerturbation/Historical/Rev110G2Instantiate.lean) (2) · [`Historical.Rev112Delta`](../SingularPerturbation/Historical/Rev112Delta.lean) (4) · [`Historical.Rev114Final`](../SingularPerturbation/Historical/Rev114Final.lean) (1)

[`Historical.Rev15Shift`](../SingularPerturbation/Historical/Rev15Shift.lean) (3) · [`Historical.Rev82T1a`](../SingularPerturbation/Historical/Rev82T1a.lean) (1) · [`Historical.Rev83T1a`](../SingularPerturbation/Historical/Rev83T1a.lean) (1) · [`Historical.State`](../SingularPerturbation/Historical/State.lean) (8)


<a id="index"></a>
## 汇总导入及依赖接口

导入其他模块的便利入口，不为任何目标类型提供证明。 [实参示例](../examples/Use.lean)。

[`Branches`](../SingularPerturbation/Branches.lean) (0) · [`History`](../SingularPerturbation/History.lean) (0) · [`MathlibBridge`](../SingularPerturbation/MathlibBridge.lean) (0) · [`Reuse`](../SingularPerturbation/Reuse.lean) (0) · [`Stages`](../SingularPerturbation/Stages.lean) (0)


<a id="parametric"></a>
## 含参分析 · Анализ с параметрами · Parametric analysis

[适用条件与例子 · Условия и примеры · Hypotheses and examples](Parametric/README.md)。

[`HalfLineRegularity`](../SingularPerturbation/Analysis/HalfLineRegularity.lean) (34) · [`HalfLineUniqueness`](../SingularPerturbation/Analysis/HalfLineUniqueness.lean) (3) · [`LinearODE`](../SingularPerturbation/Analysis/LinearODE.lean) (19) · [`LinearVolterra`](../SingularPerturbation/Analysis/LinearVolterra.lean) (10)

[`MovingInterval`](../SingularPerturbation/Analysis/MovingInterval.lean) (25) · [`NonlinearVolterra`](../SingularPerturbation/Analysis/NonlinearVolterra.lean) (21) · [`ParameterIntegral`](../SingularPerturbation/Analysis/ParameterIntegral.lean) (11) · [`PolynomialCoefficients`](../SingularPerturbation/Analysis/PolynomialCoefficients.lean) (14)

[`TailIntegral`](../SingularPerturbation/Analysis/TailIntegral.lean) (17) · [`TaylorComposition`](../SingularPerturbation/Analysis/TaylorComposition.lean) (12) · [`TaylorOnSegment`](../SingularPerturbation/Analysis/TaylorOnSegment.lean) (1) · [`WeightedTaylorRemainder`](../SingularPerturbation/Analysis/WeightedTaylorRemainder.lean) (4)

[`BanachLinearODE`](../SingularPerturbation/Analysis/BanachLinearODE.lean) (7) · [`MovingEndpointIntegral`](../SingularPerturbation/Analysis/MovingEndpointIntegral.lean) (3) · [`BanachVolterra`](../SingularPerturbation/Analysis/BanachVolterra.lean) (32) · [`ImproperTailFTC`](../SingularPerturbation/Analysis/ImproperTailFTC.lean) (4) · [`PolyExpTailBounds`](../SingularPerturbation/Analysis/PolyExpTailBounds.lean) (2)

[`ParametricAnalysis`](../SingularPerturbation/ParametricAnalysis.lean) (0)

<a id="reaction-diffusion"></a>

## 一维反应–扩散–对流 · Одномерная реакция–диффузия–конвекция · One-dimensional reaction–diffusion–advection

[适用条件与例子 · Условия и примеры · Hypotheses and examples](ReactionDiffusion/README.md).

[`GeometryAndScaling`](../SingularPerturbation/ReactionDiffusion/GeometryAndScaling.lean) (78) · [`PipelineContracts`](../SingularPerturbation/ReactionDiffusion/PipelineContracts.lean) (68)

[`ComparisonDefs`](../SingularPerturbation/ReactionDiffusion/ComparisonDefs.lean) (29) · [`LinearComparison`](../SingularPerturbation/ReactionDiffusion/LinearComparison.lean) (3) · [`NonlinearComparison`](../SingularPerturbation/ReactionDiffusion/NonlinearComparison.lean) (9)

[`LinearPeriodicDefs`](../SingularPerturbation/ReactionDiffusion/LinearPeriodicDefs.lean) (15) · [`LinearPeriodicPullback`](../SingularPerturbation/ReactionDiffusion/LinearPeriodicPullback.lean) (36) · [`ReactionDiffusion`](../SingularPerturbation/ReactionDiffusion.lean) (0)
