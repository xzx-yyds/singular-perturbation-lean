# 36 条原型声明

按组点击限定名，直接打开发布源码的声明行。源码中的全部量词、假设和结论是调用合同；例子见[按领域目录](Topics.md)。另可运行 `lake env lean checks/Prototypes.lean` 显示这些限定名的类型与传递公理。

## R10Scalar

- [`DiplomPhysical.Pullback.ProtoR10.exists_neg_gap`](../SingularPerturbation/FirstOrder/R10Scalar.lean#L7)：T>0，连续周期 f 在每个 t 严格负 ⇒ ∃δ>0 ∀t, f(t)≤−δ。

## R4Fix

- [`DiplomPhysical.Pullback.ProtoR4Fix.frozen_endpoint_hasDerivAt`](../SingularPerturbation/FirstOrder/R4Fix.lean#L41)：l<r，f 在闭状态区间×时间相对 C¹，两个固定端点均在区间内。

## R4Move

- [`DiplomPhysical.Pullback.ProtoR4Move.moving_endpoint_hasDerivAt`](../SingularPerturbation/FirstOrder/R4Move.lean#L160)：相对 C¹。

## R9Mass

- [`DiplomPhysical.Pullback.ProtoR9.massM_hasDerivAt`](../SingularPerturbation/FirstOrder/R9Mass.lean#L86)：各自半条带 H 连续、逐点实际时间导数，H 与 H_t 有全相位可积指数包络（正速率）。massP 用 Ioi 0，massM 用 Iic 0。
- [`DiplomPhysical.Pullback.ProtoR9.massP_hasDerivAt`](../SingularPerturbation/FirstOrder/R9Mass.lean#L44)：各自半条带 H 连续、逐点实际时间导数，H 与 H_t 有全相位可积指数包络（正速率）。massP 用 Ioi 0，massM 用 Iic 0。
- [`DiplomPhysical.Pullback.ProtoR9.mass_deriv_aestronglyMeasurable`](../SingularPerturbation/FirstOrder/R9Mass.lean#L24)：可测 J，H 在 J×ℝ 连续且各层点时间可微。

## R13Tail

- [`DiplomPhysical.Pullback.ProtoR13.tailFlux_hasDerivAt`](../SingularPerturbation/FirstOrder/R13Tail.lean#L64)：固定 r，在 [r,∞) 上逐点可微并有 H、H_t 正指数率支配及 H 连续。
- [`DiplomPhysical.Pullback.ProtoR13.tailFlux_deriv_bound`](../SingularPerturbation/FirstOrder/R13Tail.lean#L76)：固定 r，在 [r,∞) 上逐点可微并有 H、H_t 正指数率支配及 H 连续。

## R15Kernel

- [`DiplomPhysical.Pullback.ProtoR15.segment_integral_hasDerivAt`](../SingularPerturbation/FirstOrder/R15Kernel.lean#L27)：s≤r，闭段×时间上联合连续、逐点真实时间导数且全相位有常数界。在 Ioc 上换导。
- [`DiplomPhysical.Pullback.ProtoR15.kernel_hasDerivAt`](../SingularPerturbation/FirstOrder/R15Kernel.lean#L66)：s≤r，闭段×时间上联合连续、逐点真实时间导数且全相位有常数界。在 Ioc 上换导。
- [`DiplomPhysical.Pullback.ProtoR15.kernel_deriv_bound`](../SingularPerturbation/FirstOrder/R15Kernel.lean#L85)：0≤s≤r。

## R19Conv

- [`DiplomPhysical.Pullback.ProtoR19.convolution_majorant`](../SingularPerturbation/FirstOrder/R19Conv.lean#L38)：P≥0，x≥0，l<ν 且 l≤η。

## R10Gap

- [`DiplomPhysical.Pullback.ProtoR10Gap.r10_physical`](../SingularPerturbation/FirstOrder/R10Gap.lean#L23)：同一 Inputs/Fixed，α₊−α₋≤−δ 对全部相位。

## R9Phys

- [`DiplomPhysical.Pullback.ProtoR9Phys.r9_physical`](../SingularPerturbation/FirstOrder/R9Phys.lean#L23)：Inputs/Fixed 落实左右实际 Hm/Hp 的积分求导、导数周期与共同界。

## R22Both

- [`DiplomPhysical.Pullback.ProtoR22.a1_half_axes_prototype`](../SingularPerturbation/FirstOrder/R22Both.lean#L98)：同一 Inputs/Fixed。

## R24A2ii

- [`DiplomPhysical.Pullback.ProtoR24.Un2_end_tails`](../SingularPerturbation/FirstOrder/R24A2ii.lean#L92)：同一 Inputs/Fixed，n=1 物理槽，∃ε*,C>0 先于 ε,t，两端值缺陷 ≤Cε²。

## R28Branches

- [`DiplomPhysical.Pullback.ProtoR28.beyond_eps_only`](../SingularPerturbation/FirstOrder/R28Branches.lean#L164)：Inputs/Fixed，ε>0，固定 t，两侧真实斜率见证之差（右减左）=ε(wRight−wLeft)。不是 J=0。

## R29SlopeBound

- [`DiplomPhysical.Pullback.ProtoR29.jump_bound`](../SingularPerturbation/FirstOrder/R29SlopeBound.lean#L270)：同一 Inputs/Fixed，∃B>0 ∀ε>0 ∀t，实际斜率差≤Bε（绝对值）。

## R30JumpKiller

- [`DiplomPhysical.Pullback.ProtoR30.Un2corr_interface`](../SingularPerturbation/FirstOrder/R30JumpKiller.lean#L106)：同一 Inputs/Fixed，ε>0，固定 t。
- [`DiplomPhysical.Pullback.ProtoR30.Un2corr_hasDerivWithinAt_left`](../SingularPerturbation/FirstOrder/R30JumpKiller.lean#L132)：同一 Inputs/Fixed，ε>0，固定 t。
- [`DiplomPhysical.Pullback.ProtoR30.Un2corr_hasDerivWithinAt_right`](../SingularPerturbation/FirstOrder/R30JumpKiller.lean#L143)：同一 Inputs/Fixed，ε>0，固定 t。

## R31CorrDiff

- [`DiplomPhysical.Pullback.ProtoR31.Un2corr_sub_le`](../SingularPerturbation/FirstOrder/R31CorrDiff.lean#L19)：给定同一 `Inputs`、`Fixed`，存在 `B>0`，使每个 `ε>0` 和所有 `x,t` 的修正近似与原 `Un2` 之差的绝对值不超过 `Bε²`。
- [`DiplomPhysical.Pullback.ProtoR31.Un2corr_end_tails`](../SingularPerturbation/FirstOrder/R31CorrDiff.lean#L37)：给定同一 `Inputs`、`Fixed`，存在 `εs>0` 和 `C>0`，使每个 `0<ε<εs` 及所有相位 `t` 下，修正近似在 `x=−1`、`x=1` 与对应边值 `P.um(t)`、`P.up(t)` 的偏差绝对值均不超过 `Cε²`。

## R32Slopes

- [`DiplomPhysical.Pullback.ProtoR32.Jc_hasDerivAt`](../SingularPerturbation/FirstOrder/R32Slopes.lean#L194)：同一 Inputs/Fixed，ε>0。
- [`DiplomPhysical.Pullback.ProtoR32.Jc_deriv_bound`](../SingularPerturbation/FirstOrder/R32Slopes.lean#L225)：同一 Inputs/Fixed，ε>0。

## A1Fterm2

- [`DiplomPhysical.Pullback.A1Fterm2.hasDerivWithinAt_mul_of_continuousWithinAt`](../SingularPerturbation/FirstOrder/A1Fterm2.lean#L18)：只需 F 在 Icc 0 δ 的 0 点相对连续，得 sF(s) 的相对导数 F(0)。

## A1UxiLimit

- [`DiplomPhysical.Pullback.A1UxiLimit.hasDerivWithinAt_Icc_zero_of_tendsto`](../SingularPerturbation/FirstOrder/A1UxiLimit.lean#L133)：若 (f(s)−f(0))/s 在 s→0⁺ 趋于 c，则 f 在 Icc 0 δ 的 0 点有相对导数 c。

## A1G2Zero

- [`DiplomPhysical.Pullback.A1G2Zero.nhdsWithin_Ioi_eq_Ioc`](../SingularPerturbation/FirstOrder/A1G2Zero.lean#L21)：δ>0 时 0 在 Ioc 0 δ 内的邻域滤子就是 0 的右邻域。
- [`DiplomPhysical.Pullback.A1G2Zero.G2_div_tendsto_left`](../SingularPerturbation/FirstOrder/A1G2Zero.lean#L66)：同一 Inputs/Fixed，逐 t、固定 ξ<0，实际左 G2(0)=0 且闭窗右导数为零，故 G2(s)/s→0。
- [`DiplomPhysical.Pullback.A1G2Zero.G2_div_tendsto_right`](../SingularPerturbation/FirstOrder/A1G2Zero.lean#L80)：同一 Inputs/Fixed，逐 t、固定 ξ>0，实际右 G2(s)/s→0（s→0⁺）。

## A1RightTime

- [`DiplomPhysical.Pullback.A1RightTime.sqUt2_right_closed`](../SingularPerturbation/FirstOrder/A1RightTime.lean#L194)：同一 Inputs/Fixed，逐 t、固定 ξ>0，s²Ut2(s) 在 Icc 0 δ 的 0 点相对导数为零。

## Rev15Tail

- [`DiplomPhysical.Pullback.Rev15.Q0_tail_uniform`](../SingularPerturbation/FirstOrder/Rev15Tail.lean#L13)：给左右 UniformExpTail（指数常数先于所有 t），每个 η>0 有同一 M>0 对所有 t 控制 ξ≤−M 与 ξ≥M 的两尾。

## Rev15Sync2

- [`DiplomPhysical.Pullback.Rev15.phi_variation_transport_left`](../SingularPerturbation/FirstOrder/Rev15Sync2.lean#L49)：Inputs。

## Rev15UniformMargin

- [`DiplomPhysical.Pullback.Rev15.uniform_margin_traces`](../SingularPerturbation/FirstOrder/Rev15UniformMargin.lean#L196)：Inputs 加 StrictSideMargin（两闭侧含端点逐点严格内含），得同一 η>0 先于所有 t 和两闭侧 x 的外解余量。

## Rev15AllT

- [`DiplomPhysical.Pullback.Rev15.un2_window_all_t_both`](../SingularPerturbation/FirstOrder/Rev15AllT.lean#L286)：同一 Inputs/Fixed 加 StrictSideMargin，∃ε₀,ρ>0，ε₀≤E，先于所有 t、0<r≤ε₀ 及双开侧 x，实际 Un2 距状态两端至少 ρ。

## R68Sign

- [`DiplomPhysical.Pullback.ProtoR68.no_common_window`](../SingularPerturbation/FirstOrder/R68Sign.lean#L157)：特定 d425 和相应 Fixed。

