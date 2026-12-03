# 139 条精选声明 · 139 избранных объявлений · 139 selected declarations

[三语目录 · Оглавление · Contents](Contents.md) · [全部模块 · Все модули · All modules](Topics.md) · [Lean 类型查询 · Типы в Lean · Lean type checks](../checks/Selected.lean)

## 如何判断能否复用 · Критерии применимости · How to decide whether a result applies

| 入口 | 中文 | Русский | English |
|---|---|---|---|
| [A](#analysis) | **通用分析工具**：给函数、集合、积分或不等式即可。固定区间、核或辅助结构可以限制形式；没有待验证的模型方程。 | **Общие методы анализа**: достаточно условий на функции, множества, интегралы или оценки; уравнение модели не требуется. | **General analysis tools**: supply functions, sets, integrals or bounds. The domain or formula may be fixed, but no model equation must hold. |
| [B](#equations) | **规定方程类**：须使用给定的微分算子、初边条件或解公式；系数和证据可由外部问题独立提供。 | **Результаты для заданного класса уравнений**: оператор, условия задачи или формула решения заданы; коэффициенты и проверку гипотез может дать другая задача. | **Results for a specified equation class**: the operator, boundary conditions or solution formula are prescribed; another problem can supply its own coefficients and verify the hypotheses. |
| [C](#model) | **论文模型专用**：结论引用该传输问题的两支退化态、匹配对象、近似或固定算例；只换符号不能解除这些条件。 | **Результаты для модели статьи**: используются ветви вырожденного решения, условия сращивания, конкретное приближение или фиксированные данные. Замены обозначений недостаточно. | **Results specific to the paper’s model**: the statement depends on its reduced branches, matching conditions, approximation or fixed data. Renaming them does not remove that dependence. |

按**公开签名**分类，不按 `Diplom` 等前缀或证明所在文件分类。50（A）+ 41（B）+ 48（C）= 139，是三个部分中限定名的总数，不是独立定理数；[其他常用入口](#extra) 不计入。点限定名可读实际 Lean 声明。下文 `strip` 是 `[0,1] × ℝ`，`within` 指相对于写明集合的导数，`FF A e u` 是有向积分 `∫ₑᵘ A`。

<a id="analysis"></a>
## A. 通用分析工具 · Общие методы анализа · General analysis tools

### 指数估计与取值范围 · Экспоненциальные оценки и область значений · Exponential estimates and range bounds

- [`SingPertToolbox.exp_neg_div_le_pow`](../SingularPerturbation/FiniteZones.lean#L11)：`c>0`、任意自然数 `N`：当 `ε→0⁺`，最终 `exp(−c/ε) ≤ εᴺ`。
- [`SingPertToolbox.inv_pow_exp_le_pow`](../SingularPerturbation/Branches/ApplicationPack.lean#L100)：固定 `L,λ>0`，可同时吸收 `(L/ε)ⁿ`；右端是 `Lⁿ εᴺ`。
- [`SingPertCore.inv_pow_exp_away_le_pow`](../SingularPerturbation/Core.lean#L32)：`c,d>0`，在所有 `|x|≥d` 上用同一窗口吸收 `ε⁻ᵏ exp(−c|x|/ε)`。
- [`SingPertCore.exp_envelope_away_uniform`](../SingularPerturbation/Core.lean#L49)：`|x|≥d>0` 时单位振幅指数包络最终 ≤ `εᴺ`；本条没有振幅常数或负幂参数。
- [`DiplomPhysical.Pullback.WeightedSource.absorb_linear`](../SingularPerturbation/Archive/Matching.lean#L2021)：`k>0` 时以 `(1+2/k)exp(−k|ξ|/2)` 控制 `(1+|ξ|)exp(−k|ξ|)`，无需层方程。
- [`DiplomPhysical.Pullback.HalfLineResponse.convolution_bound`](../SingularPerturbation/Archive/Matching.lean#L2345)：`x≥0, ℓ<μ, ℓ≤k` 时指数卷积 ≤ `exp(−ℓx)/(μ−ℓ)`；对 `μ=k` 仍适用。
- [`DiplomPhysical.Pullback.HalfLineResponse.family_flux`](../SingularPerturbation/Archive/Matching.lean#L2261)：右半带连续、时间周期的 `H` 有 `B exp(−kx)` 包络 (`k>0`)：`G=−∫ₓ^∞ H` 连续周期，`G′=H`（含端点 within），且 `|G|≤(B/k)exp(−kx)`。无需齐次解或特征因子。
- [`SingPertToolbox.lvCutoff_deriv_bounded`](../SingularPerturbation/Branches/ApplicationPack.lean#L694)：仅对库中给定的光滑截断 `lvCutoff δ`，`δ>0` 时其导数全轴有界；并非任意截断族对 `δ` 一致。
- [`SingPertCore.jumpKillerProfile_deriv_zero`](../SingularPerturbation/Core.lean#L104)：显式函数 `ξ exp(−γξ)` 在零点的真实导数为 1，`γ` 任意；这条本身不是一次界面拼接。
- [`SingPertCore.jumpKillerProfile_decay`](../SingularPerturbation/Core.lean#L118)：`γ>0, ξ≥0` 时同一函数的绝对值 ≤ `(2/γ)exp(−γξ/2)`。
- [`SingPertCore.nonlinear_advection_margin_dominates`](../SingularPerturbation/Core.lean#L136)：`M>σ`、`c₀>0,C≥0` 时最终 `C ε^(2M−σ) ≤ (c₀/2) εᴹ` 并留出另一半余量；没有障碍或算子符号作为结论。
- [`SingPertCore.eventually_stateRangeOn_of_buffered_pow`](../SingularPerturbation/Core.lean#L68)：`P : EquationData` 必须传入，但仅用于 `stateLo/stateHi`。任意集合 `S` 上正缓冲 `δ`、误差 ≤ `Cεᵏ`（`k≥1`）确保小正 ε 时仍在闭区间；不要求几何、方程或剖面。
- [`DiplomP2l.vector_tikhonov_convergence`](../SingularPerturbation/FiniteZones.lean#L112)：`VecTikhonovData` 只打包正 `C,κ,H` 和任意层的指数界；给任意两族的误差分解 ≤ `C₂(ε+‖layer(t/ε)‖)`，得 `δ<t<H` 上一致 `O(ε)`。不从慢快系统导出该分解。
- [`DiplomP2r.weightedFlux_decomposition`](../SingularPerturbation/FiniteZones.lean#L175)：四个任意实数的加权差恒等式；`dm,dp` 不必是实际通量或导数。
- [`SingPertCore.affineReducedObserve_eq_iff`](../SingularPerturbation/Core.lean#L295)：对指定仿射观测式、`wR≠0,1+wR≠0`，给定目标等价于右输入等于显式逆。六个标量可独立给出；结论无边值解、无自由界面控制。

### 导数、积分和连续依赖 · Производные, интегралы и непрерывная зависимость · Derivatives, integrals and continuous dependence

- [`SingPertToolbox.gronwall_decay_on`](../SingularPerturbation/Branches/ApplicationPack.lean#L1062)：`E` 在 `[0,T]` 连续，内部有实际导数且 `E′≤−μE`（`μ>0`），则 `E(t)≤E(0)exp(−μt)`；不是事先给定方程的解。
- [`DiplomEngine.FirstOrderGeneral.ClassicalJoint.tube_gronwall_bound`](../SingularPerturbation/Archive/OuterExpansion.lean#L2607)：`z` 全轴可微，`|z(−1)|≤η`，在 `[−1,M]` 的管内有 `|z′|≤K|z|+η`；Gronwall 上界严格小于管半径时整段满足此界。
- [`DiplomPhysical.FiniteInterval.gronwall_from_interior`](../SingularPerturbation/HalfLine.lean#L34)：`f,g` 闭段连续，内部 `f′=g`；左端初值界和闭段上 `|g|≤K|f|+e` 给逐点 Gronwall 界。
- [`DiplomPhysical.Pullback.HalfDecay.exp_left`](../SingularPerturbation/Archive/Matching.lean#L611)：`x≤0` 上有真实导数 `f′=d≥cf`，得 `f(x)≤f(0)exp(cx)`；符号、绝对值或 `c>0` 并非本条结论。
- [`DiplomEngine.FirstOrderGeneral.integral_hasDerivAt_of_continuous_partial`](../SingularPerturbation/Archive/OuterExpansion.lean#L481)：`F,Fₜ` 在全平面连续，且每个点有实际时间偏导；任意固定有限积分上下限可移入参数导数。
- [`DiplomPhysical.FiniteInterval.recover_from_interior`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L254)：`[0,1]` 上 `f,g` 连续且内部 `f′=g`，含端点有 `f(x)=f(0)+∫₀ˣg`。
- [`ParameterDerivativeContract.Averages.segment_ftc`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L673)：任意 `S⊆ℝ`，连接 `u,v` 的仿射段落在 `S` 内；给沿段相对导数和其连续性，即得 `g(v)−g(u)` 的段平均公式。
- [`DiplomEngine.FirstOrderGeneral.VariationalPrep.Gred_sub_split_of_tube`](../SingularPerturbation/Archive/OuterExpansion.lean#L2984)：`Gred` 指定为 `−f/A`，`A,f` 是任意四元 C¹ 场；`ε=0` 切片的状态段和时间段落入同一 `A≠0` 的闭增厚域时，差值分解成两个偏导积分。无需退化解。
- [`DiplomPhysical.Pullback.abs_lower_on_relativeTube`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1095)：`ψ(s,t₀)` 在闭段连续且取值合法，`a` 在紧盒连续、在基时刻图上非零，得裁在状态区间内的相对管与共同正下界；没有 `ReducedOnSides`。
- [`DiplomPhysical.Pullback.FirstJet.interface_parameter`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1262)：`solution b x₀ φ` 是按 `b+(x₀(t)−b)s` 复合的记号。若已给各 `s` 的真实参数导数公式，则取 `s=1` 得端态导数；本条不建立此前提。
- [`DiplomPhysical.Pullback.JointVariation.strip_primitive`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1398)：`f` 仅需在 `strip` 联合连续，变上限积分 `∫₀ˢ f(q,t)dq` 也联合连续。
- [`DiplomPhysical.Pullback.SecondCoefficients.direction_graph_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1530)：`ψ` 在条带 C¹、取值于 `l<r` 的闭区间，场 `F` 沿图相对于棱柱为 C²；任意固定方向的导数分量沿图为 C¹。
- [`DiplomPhysical.Pullback.ThirdCoefficients.direction_graph_c2`](../SingularPerturbation/Archive/Matching.lean#L148)：同一棱柱，图 `ψ` 为 C² 且场沿图相对 C³，得方向导数分量沿图为 C²。无需指定图满足 ODE。
- [`DiplomPhysical.Pullback.VariationTime.primitive_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1585)：若条带上的 `f` 具有连续的实际时间导数并满足 `TimeRegular`，则其空间变上限原函数也满足此合同。
- [`DiplomPhysical.Pullback.JointCTwo.strip_step`](../SingularPerturbation/Archive/Matching.lean#L22)：条带上连续函数的两个内部偏导等于闭带 Cⁿ 代表，则函数在闭带相对 Cⁿ⁺¹；不要求域外延拓。
- [`DiplomPhysical.Pullback.VariationTwo.primitive_order`](../SingularPerturbation/Archive/Matching.lean#L225)：任意有限阶 `n`，条带上的联合 Cⁿ 由变上限积分保留。
- [`DiplomPhysical.Pullback.MatchingIntegral.state_primitive`](../SingularPerturbation/Archive/Matching.lean#L359)：`l<r`，`f` 在 `[l,r]×ℝ` 相对 Cⁿ，`∫ₗᵘ f(y,t)dy` 在同域 Cⁿ；状态上下限可由调用者指定。
- [`DiplomPhysical.Pullback.MatchingIntegral.moving_integral`](../SingularPerturbation/Archive/Matching.lean#L381)：同域 C³ 被积函数、C³ 下限 `e(t)∈[l,r]`，上限 `u∈[l,r]`，得 `(t,u)↦∫ₑ₍ₜ₎ᵘ f(y,t)dy` 为 C³；无需预定积分方向。
- [`DiplomPhysical.Pullback.PeriodicPhase.integral_eq_length_mean`](../SingularPerturbation/Archive/Matching.lean#L476)：有向积分等于段长乘归一化段平均，包括负向、零长度；`mean` 只是换元。
- [`DiplomPhysical.Pullback.PeriodicPhase.mean_joint`](../SingularPerturbation/Archive/Matching.lean#L482)：`A` 在状态条带连续、两端点曲线连续并留在状态区间，则沿归一化段的平均联合连续。
- [`DiplomEngine.FirstOrderGeneral.Phase.phase_ratio_bounds`](../SingularPerturbation/Archive/OuterExpansion.lean#L689)：`FF` 对任意连续 `A`；`q₀>0,A(φ)>0` 且每个非零段积分严格正，推出 `(φ,φ+q₀]` 上积分与段长正比上下界。未假定剖面存在。
- [`DiplomPhysical.Pullback.PeriodicPhase.uniform_ratio`](../SingularPerturbation/Archive/Matching.lean#L500)：`T>0`、场和两端连续周期且取值合法，端点系数非零、每段非零振幅的积分非零，得所有时间和归一化振幅上绝对平均的共同正上下界。
- [`DiplomPhysical.Pullback.PhysicalPhase.positive_integral_bounds`](../SingularPerturbation/Archive/Matching.lean#L540)：在同类周期区间上要求每个非零有向积分**为正**，则积分本身夹在两正常数乘绝对段长之间，包括零长；没有物理相位包。
- [`DiplomPhysical.Pullback.PhysicalProfiles.FF_eq_on_interval`](../SingularPerturbation/Archive/Matching.lean#L675)：`FF` 在两端点之间只读该闭区间的系数值；两任意系数在区间相等即可，未用剖面。
- [`DiplomPhysical.Pullback.FiniteLayerTime.endpoint_time_c1`](../SingularPerturbation/Archive/Matching.lean#L883)：仅有 `Q(Xs,t)` 在 `strip` 相对 C¹ 即可令 `s=1`，得 `Q(X,·)` 为 C¹。`X` 固定，无无穷远界。
- [`DiplomPhysical.Pullback.SideJets.uniqueDiff_side`](../SingularPerturbation/Archive/Matching.lean#L1775)：`x₀∈C¹, x₀−b≠0` 且正逆仿射坐标将 `D` 与条带对应，则 `UniqueDiffOn ℝ D`；证明域内微分的唯一性，不证明给定函数可微。
- [`DiplomPhysical.Pullback.SideJets.direction_shift`](../SingularPerturbation/Archive/Matching.lean#L1804)：任意实赋范空间中，`D` 对平移 `p↦p+a` 双向不变且 `f` 在 `D` 上平移不变，相对方向导数也不变；并非移动界面链式法则。

### 根、周期映射与函数空间 · Корни, отображение за период и функциональные пространства · Roots, period maps and function spaces

- [`DiplomEngine.FirstOrderGeneral.RootRegularity.unique_root_contDiffAt_of_partial_ne_zero`](../SingularPerturbation/Archive/OuterExpansion.lean#L1693)：`F` 在基点 Cⁿ，`n≠0`、根处状态偏导非零、两区间端点连续；给出基点内部根和区间根识别条件，得所选 `p` 在基点 Cⁿ。
- [`DiplomEngine.FirstOrderGeneral.RootRegularity.pointwise_unique_of_periodic_selection_unique`](../SingularPerturbation/Archive/OuterExpansion.lean#L1716)：`F` 对每个状态周期、区间端点及根选择周期，若在**所有**周期根选择中唯一，则区间内逐点唯一；不能只排除其他光滑根。
- [`DiplomPhysical.Pullback.PhysicalRoot.unique_in_states`](../SingularPerturbation/Archive/Matching.lean#L429)：同类逐点唯一性，只需在 `[l,r]` 中状态样本的周期性，但各时刻开根区间须含于 `[l,r]`；仍量化所有周期选择。
- [`SingPertCore.periodMap_fixed_iff_periodic`](../SingularPerturbation/Core.lean#L165)：非负时间上 `U(0,x)=x` 及重启律 `U(t+T,x)=U(t,U(T,x))`，不动初值等价于周期轨道；不构造演化。
- [`SingPertCore.periodMap_existsUnique_of_contraction`](../SingularPerturbation/Core.lean#L175)：对上述演化，在非空完备度量空间中再给 `U(T,·)` 的压缩性，得唯一周期初值。
- [`SingPertCore.periodMap_unique_in_set_of_exp_decay`](../SingularPerturbation/Core.lean#L185)：`T,λ>0`，在 `S` 中所有初值对、所有 `nT` 的距离按 `C exp(−λnT)` 控制且 `U(0,z)=z`，则 `S` 内两个周期初值相等；不造解。
- [`SingPertCore.extendPeriodicReal_periodic`](../SingularPerturbation/Core.lean#L319)：任意非负时间数据，`T>0`，按半开基本周期延拓得到全实轴周期函数；不要求也不保证接缝连续。
- [`SingPertCore.completeSpace_dirichletZeroEnds`](../SingularPerturbation/Core.lean#L370)：`a≤b` 时，`C([a,b],ℝ)` 内零端值闭子空间完备；此接口固定**实值**，没有任意完备值域的参数。

<a id="equations"></a>
## B. 规定方程类 · Заданные классы уравнений · Specified equation classes

### 标量常微分方程与变分方程 · Скалярные ОДУ и уравнения в вариациях · Scalar ODEs and variational equations

- [`SingPertToolbox.lv_max_principle`](../SingularPerturbation/Branches/ApplicationPack.lean#L279)：固定 `s`，`[0,L]` 上 `k²(r,s)>0, ε>0`，两端 `z≥0`，`ε²z″−k²z≤0` 推出全段 `z≥0`；签名要求全轴有两阶实际空间导数。不是抛物传输比较。
- [`DiplomEngine.FirstOrderGeneral.linSol_differentiableAt_time`](../SingularPerturbation/Archive/OuterExpansion.lean#L520)：全轴上 `a uₓ+w u=h, u(b,t)=0` 的显式 `linSol`：三系数全平面联合 C¹ 且 `a≠0` 时，在固定 `x` 时间可微；不是任意 PDE 的参数正则性。
- [`DiplomEngine.FirstOrderGeneral.VariationalPrep.varSol_hasDerivAt`](../SingularPerturbation/Archive/OuterExpansion.lean#L3031)：`v′=αv+β` 的全轴显式解，基点 `−1`、初值 `d`，任意全轴连续 `α,β` 即得真实导数。
- [`DiplomPhysical.FiniteInterval.variation_hasDerivWithinAt`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L289)：闭段 `[0,1]` 上连续 `α,β`，基点 0 的显式 `variation α β d` 满足 `v′=αv+β`，含两个端点的 within 导数。
- [`DiplomPhysical.FiniteInterval.variation_unique`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L308)：同一线性 IVP，另一个闭段连续、内部有真实导数并满足方程、且 `v(0)=d` 的函数只在该闭段上等于显式解。
- [`DiplomEngine.FirstOrderGeneral.ClassicalBootstrap.classical_reduced_contDiff`](../SingularPerturbation/Archive/OuterExpansion.lean#L2418)：全轴给定可微空间解 `A(φ,x,t,0)φₓ+f(φ,x,t,0)=0`，系数全域 Cᵏ、沿图 `A≠0`，则固定 `t` 的空间切片 Cᵏ。不要求两支匹配，也不给时间导数。
- [`DiplomEngine.FirstOrderGeneral.ClassicalJoint.classical_reduced_estimate_left`](../SingularPerturbation/Archive/OuterExpansion.lean#L2650)：同一标量退化方程，各时刻有全轴可微解且 `φ(−1,t)=u₋(t)` 连续；全局 C¹ 数据及沿图非零给 `t→t₀` 时在每个 `[−1,M]` 上一致连续依赖。
- [`DiplomEngine.FirstOrderGeneral.VariationalPrep.diffQuot_ode`](../SingularPerturbation/Archive/OuterExpansion.lean#L3064)：同一退化方程，在 `t₀,t₀+h` 两切片、固定 `x` 给可微性、沿图非零及 `−f/A` 差值的积分分解，得非零 `h` 的差商在 `x` 的线性 ODE；不主张 `h→0` 收敛。
- [`DiplomEngine.FirstOrderGeneral.regularCancel_of_data`](../SingularPerturbation/Archive/OuterExpansion.lean#L655)：`ε(uₓₓ−uₜ)=A uₓ+f` 的**单支正则部**：全空间任意 C² `A,f`、联合 C³ 退化解 `φ`、沿图 `A≠0`，左基点 `−1` 零值修正使正则残量的零、一阶 ε 系数消去。没有双侧层、传输或真正解的误差。
- [`DiplomP2s.pdComposite_limit`](../SingularPerturbation/FiniteZones.lean#L199)：常数 `λᵢ>0` 的有限个松弛解 `εyᵢ′=fᵢ−λᵢyᵢ, yᵢ(0)=uᵢ` 的**显式和**，固定 `t>0` 时 `ε→0⁺` 极限为 `Σ fᵢ/λᵢ`；不处理耦合或初始层内的一致性。

**有限区间含参初值问题 · Задача Коши с параметром на отрезке · Parameter-dependent IVP on a finite interval.** 下列 [H1–H6](../SingularPerturbation/Archive/PhysicalRegularity.lean#L169) 对任意外部 `F,Fy,Ft,φ,b` 可验证：`s∈[0,1]`、`l<r`、正窗口与正管半径；邻近参数的空间切片闭段连续、内部 `φₛ=F(s,φ,t)`、初值 `b(t)`、值在 `[l,r]`；`b′(t₀)=d`。在裁入状态区间的相对管内，场及偏导连续，并在合同规定的点有实际状态 within 导数与时间导数。给的是**既有解族**，不从零构造 `φ`。`LocalFamily` 是对每个基时刻有这样的局部合同。

- [`ParameterDerivativeContract.c1_variational_of_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L347)：H1–H6 给 `v′=Fy·v+Ft, v(0)=d` 的积分因子、可积性、端点 within 导数和闭段唯一性；`C1` 是合同编号。
- [`ParameterDerivativeContract.Continuity.c0_of_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L554)：H1–H6 给 `t→t₀` 时同一 `φ` 在整个空间闭段的一致连续依赖。
- [`ParameterDerivativeContract.Continuity.nearby_segments_in_tube`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L635)：H1–H6 推出一个共同 `δ<σ`，近邻切片之间的所有状态段、参数段均合法且距基态 `<ρ`。
- [`ParameterDerivativeContract.Averages.c3_of_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1084)：H1–H6 给每个 `s∈[0,1]` 的真实参数导数等于变分解，`C3` 不表示三阶导数。
- [`ParameterDerivativeContract.Averages.target_proved`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1087)：`Target` 展开是 H1–H6 **蕴含**四项：空间上一致连续依赖、变分解、差商一致收敛、真实参数导数。
- [`DiplomPhysical.Pullback.TimeBridge.along_path`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1296)：H1–H6 加上 `S(t₀)∈(0,1), S′(t₀)=v`，给 `ψ(S(t),t)` 的导数：变分解加 `Fv`。
- [`DiplomPhysical.Pullback.JointVariation.variation_joint`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1412)：每个 `t` 有 `LocalFamily` 合同、初值导数函数 `d` 连续，变分解随 `(s,t)` 联合连续；不需共同管半径。
- [`DiplomPhysical.Pullback.JointVariation.actual_dt_joint`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1420)：同一局部合同族及连续 `d`，得真实参数导数 `∂ₜψ` 在整个条带连续。
- [`DiplomPhysical.Pullback.JointCOne.pullback_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1450)：同一局部合同族及连续 `d`，得 `ψ` 在条带相对联合 C¹；不要求 `ψ` 来自任一物理支。
- [`DiplomPhysical.Pullback.LayerTimeLaw.actual_variation_law`](../SingularPerturbation/Archive/Matching.lean#L891)：H1–H6 下 `∂ₜψ(0,t)=d`，每个 `s` 上实际 `∂ₜψ` 的空间 within 导数满足变分方程。输入无需任何层函数。

### 半轴层方程与移动区间 · Уравнения слоя на полуоси и подвижный интервал · Half-line layer equations and moving intervals

- [`DiplomPhysical.Pullback.PhysicalHalfLayer.second_order_on_open`](../SingularPerturbation/Archive/Matching.lean#L759)：给任意开集 `D⊆ℝ` 上 `Q′=∫ₑ^(e+Q) A`、`e,e+Q∈[l,r]`、`A` 在闭区间连续，得内部 `Q″=A(e+Q)Q′`；不构造有指定边值的剖面。
- [`DiplomPhysical.Pullback.FiniteLayerTime.finite_segment_c1`](../SingularPerturbation/Archive/Matching.lean#L827)：对同一积分 ODE 的含时族，给 `e+Q(0,t)=p(t)`、有向段 `x=Xs, 0≤s≤1` 上的真实导数和值域、`A,e,p` 的 C³ 数据，得该有限段上的联合 C¹；不控制所有 `X` 上的常数。
- [`DiplomPhysical.Pullback.TailComparison.two_tails`](../SingularPerturbation/Archive/Matching.lean#L1332)：左右开半轴各有 `V′=aV+S`，尾部左 `a≥μ`、右 `a≤−μ`，源按 `H exp(−κ|x|)` 衰减，中段有统一界。得两个全半轴共同的衰减率 `<min(μ,κ)`；不需界面匹配。
- [`DiplomPhysical.Pullback.HalfLineResponse.family_response`](../SingularPerturbation/Archive/Matching.lean#L2296)：`x≥0`，`Y′=bY+g, Y(0,t)=d(t)`；连续、时间周期的 `b,g,d` 给半带联合连续、时间周期及空间 within 导数。此条只给**一阶**方程，不给无穷远衰减。
- [`DiplomPhysical.Pullback.HalfLineResponse.response_bound`](../SingularPerturbation/Archive/Matching.lean#L2372)：对显式一阶 `response b g d`，正半轴上连续有界的 `b` 尾部 ≤`−μ`，给源指数界和 `|d|≤D`；`ℓ<μ, ℓ≤k` 得响应值的 `exp(−ℓx)` 界。此条不估导数，衰减需选 `ℓ>0`。
- [`DiplomPhysical.Pullback.HalfLineResponse.outward_jet`](../SingularPerturbation/Archive/Matching.lean#L2405)：正半轴 `Y′=V, V′=bₓY+bV+H`，`Y(0)=d`，连续周期 `b,H,d`、`b` 的实际 within 导数及指数源；`V(0)=b(0)d−∫₀^∞H`，空间导数含端点。
- [`DiplomPhysical.Pullback.HalfLineResponse.left_jet`](../SingularPerturbation/Archive/Matching.lean#L2452)：负半轴的同一系统，`a,H,d` 连续周期、`aₓ` 为实际 within 导数、`H` 指数衰减；原坐标中 `V(0)=a(0)d+∫₋∞⁰H`，注意加号。
- [`DiplomPhysical.Pullback.HalfLineResponse.left_decay`](../SingularPerturbation/Archive/Matching.lean#L2500)：负半轴上连续有界的 `a` 远端 ≥`μ>0`，`H` 有指数界、端值 `d` 有界；对指定显式 `leftY,leftV` 给和的共同衰减率 `min(μ,k)/2`。
- [`DiplomPhysical.Pullback.HalfLineResponse.decaying_response_unique`](../SingularPerturbation/HalfLine.lean#L99)：正半轴给 `y′=v, v′=bₓy+bv+H` 的实际 within 导数、`y(0)=d`，`b` 有界、连续 `H` 指数衰减；若 `y,v→0`，则二者等于指定响应和斜率。不是只要求 `y→0` 的唯一性。
- [`DiplomPhysical.Pullback.FirstMatch.coupled`](../SingularPerturbation/Archive/Matching.lean#L2890)：两半轴 `Y″=(aY)′+H`：可独立给 [SideFacts](../SingularPerturbation/Archive/Matching.lean#L2705)、两支端点背景值与斜率、正周期、共同源衰减和左右相反的尾部系数符号；`a₊(0,t)−a₋(0,t)≠0` 决定共同界面值，使总斜率匹配。构造 `Matched`，不比较其他匹配族。
- [`DiplomPhysical.Pullback.RegularSideSolver.solve_on_strip`](../SingularPerturbation/Archive/Matching.lean#L1690)：`s∈[0,1]`，`uₛ=(x₀−b)(h−Wu)/a, u(0,t)=0`：连续周期数据、`a≠0, T>0`，得周期有界显式解和相对导数。不须先给具体物理外解。
- [`DiplomPhysical.Pullback.RegularSideSolver.trace_of_side_data`](../SingularPerturbation/Archive/Matching.lean#L1744)：`x=b+(x₀−b)s` 在 `D` 中，`x₀−b≠0`，系数在 `D` 上连续周期且 `a≠0`；得 `a vₓ+Wv=h` 在开段成立、`v(b,t)=0` 和另一端的周期有界迹。
- [`DiplomPhysical.Pullback.RegularData.correction_solves`](../SingularPerturbation/Archive/Matching.lean#L1904)：同一线性修正方程，但权重及源**指定为** `weightA,weightW,source`。给独立 `D,g,A,f`：`D` 对周期平移不变且相对微分唯一，C² 周期图 `g` 值合法，闭盒 C¹ 周期系数沿图 `A≠0`；得从 `b` 起零值的 `Solves`。不需 `ReducedOnSides`，任意独立 `a,W,h` 则用上一条。

### 热方程与常系数模态 · Уравнение теплопроводности и моды с постоянными коэффициентами · Heat equation and constant-coefficient modes

- [`DiplomEngine.heatKernel_heat_equation`](../SingularPerturbation/Archive/Engines.lean#L246)：在全直线及 `t>0`，标准一维高斯热核满足 `Kₜ=Kₓₓ`；不是有限区间或传输核。
- [`DiplomEngine.heatSolution_heat_equation`](../SingularPerturbation/Archive/Engines.lean#L1128)：`f:ℝ→ℝ` 连续、全轴 `|f|≤M`，其热卷积在 `t>0` 满足 `uₜ=uₓₓ`；无边界条件。
- [`DiplomEngine.heatSolution_abs_le`](../SingularPerturbation/Archive/Engines.lean#L1140)：相同连续有界初值的全线热卷积在 `t>0` 满足 `|u|≤M`。
- [`DiplomEngine.heatSolution_tendsto_initial`](../SingularPerturbation/Archive/Engines.lean#L1411)：全线可积 `f` 在点 `x` 连续，则卷积在 `t→0⁺` 时趋于 `f(x)`；本条不覆盖全体有界初值。
- [`DiplomEngine.thetaKernel_heat_equation`](../SingularPerturbation/Archive/Engines.lean#L1568)：对 `L>0,t>0` 的空间周期化核 `Σₙ K(t,x+Ln)` 得热方程；周期是空间周期，不是时间周期解存在性。
- [`DiplomRepair.weakMP_closed_zero`](../SingularPerturbation/Branches/ClosedMaximum.lean#L3260)：`T,ε>0`，闭带 `[-1,1]×ℝ` 连续、内部 C²˒¹、时间周期、端值为零，若 `ε(uₓₓ−uₜ)≥0` 则内部 `u≤0`。这里漂移及零阶系数**都为零**。
- [`SingPertCore.dampedRDAMode_pde`](../SingularPerturbation/Core.lean#L241)：全平面上 `ε>0` 时，单个显式模态 `u=exp((b/ε)(x−L))exp(−μt)` 满足 `uₜ=εuₓₓ−buₓ−μu`；不是任意边值数据的解算子。
- [`SingPertCore.dampedRDAMode_away_bound`](../SingularPerturbation/Core.lean#L257)：同一模态，`b,d>0, μ≥0`，在 `x≤L−d, t≥0` 对小正 ε 一致 ≤ `εᴺ`；不含右边界层内的界。

<a id="model"></a>
## C. 论文模型专用 · Модель статьи · Results specific to the paper’s model

模型两侧满足 `ε(uₓₓ−uₜ)=A±(u,x,t,ε)uₓ+f±(u,x,t,ε)`。注意区别：**固定模型结构并不等于固定所有系数**。给另一组系数，只要能验证同一个模型的完整合同，也可调用。“左/右闭侧”从外端 `−1/+1` 到同一移动界面 `x₀(t)`；右侧拉回长度 `x₀(t)−1<0`。`ε=0` 的 [ReducedOnSides](../SingularPerturbation/Physical.lean#L317) 同时指定两支：闭侧切片连续、有合法值域、时间周期、内部实际空间 ODE、外边值、界面端态严格有序，沿图 `A₋>0>A₊`。下面称其为“双支退化解”。`SliceCk` 指规定闭侧、合法状态上的 ε=0 系数切片，不是跨界面的全空间 Cᵏ。

### 早期合同、条件归约与反例 · Ранние условия, условные выводы и контрпримеры · Earlier contracts, conditional results and counterexamples

- [`DiplomEngine.FirstOrderGeneral.Phase.periodicMatchedProfiles_of_conditions`](../SingularPerturbation/Archive/OuterExpansion.lean#L1201)：旧 `Diplom.Conditions` 给同组退化解、相位和横截根，并构造两支时间周期 `LeftProfile/RightProfile` 在界面导数匹配；不能把结论换成任意半轴族。
- [`DiplomEngine.FirstOrderGeneral.PhysicalSide.G2_zero_of_leftProfile`](../SingularPerturbation/Archive/OuterExpansion.lean#L1628)：对论文 `G2` 的零阶项，必须有 `ubar₀(x₀,t)=φ`、界面系数切片连续和实际 `LeftProfile`；只对 `ξ<0` 消去，不含任意侧延拓。
- [`DiplomEngine.FirstOrderGeneral.PhysicalSide.Un2_residual_bound_on_sides`](../SingularPerturbation/Archive/OuterExpansion.lean#L1554)：输入 `PaperUint` 的两侧实际残量各已 ≤`Cεⁿ/n!`，界面连续，才可合成分片 `Un2` 在两个开侧并集的同界；不是由零阶匹配建立残量估计。
- [`Diplom.conditionsC_witnesses_jointContinuous`](../SingularPerturbation/Archive/OuterExpansion.lean#L2869)：`ConditionsC` 的同一组经典退化解和横截根，给左 `x≥−1`、右 `x≤1` 的联合连续性及两条界面端态连续；不从旧条件自动获得经典解。
- [`DiplomEngine.theorem1_engine`](../SingularPerturbation/Archive/Engines.lean#L57)：`PaperEquation` 和完整 `Theorem1Obligations`（可解性、障碍及夹逼等）推出 `Theorem1Constructed`；压缩义务而非从裸系数证明这些输入。
- [`DiplomEngine.theorem2_engine_regular`](../SingularPerturbation/Archive/Engines.lean#L182)：指定 `PaperEquation,U`，`Theorem2ObligationsRegular` 已含周期存在、局部唯一及正则初值的吸引合同；输出旧定理二的条件结论，不证明全局吸引。
- [`DiplomEngine.F01Model.model_certificate`](../SingularPerturbation/Archive/Engines.lean#L1882)：固定 `A₋=1,A₊=−1,f₋=u,f₊=u−1,x₀=0,u₋=0,u₊=1,T=1` 及 `modelU` 的 `FirstOrderConstruction` 实例；不能把系数替换成任意数据。
- [`DiplomEngine.FirstOrderGeneral.ExtensionAudit.no_full_line_G2_extension`](../SingularPerturbation/Archive/OuterExpansion.lean#L1407)：固定 `A=1+2u,f=u,φ=0,p=1,x₀=0`，保留指定左剖面的全线 C² 延拓与一阶组装的全线 `G2(...,0)=0` 不相容；不否定正确半轴结论。
- [`DiplomEngine.FirstOrderGeneral.WitnessAudit.witness_regularity_not_forced`](../SingularPerturbation/Archive/OuterExpansion.lean#L2060)：任意阶 `n` 均存在 `T=1` 的旧 `Conditions` 数据与匹配见证，其左解空间切片在零点不连续；问题在旧 `deriv` 等式，不在要求实际导数的合同。
- [`DiplomEngine.FirstOrderGeneral.ClassicalInterfaceAudit.conditionsC_strictly_stronger`](../SingularPerturbation/Archive/OuterExpansion.lean#L2409)：任意 `n` 存在 `T=1` 数据满足旧 `Conditions` 而不满足 `ConditionsC`，不是两种合同对所有数据互斥。
- [`DiplomPhysical.RangeAudit.exclude_lower`](../SingularPerturbation/Range.lean#L167)：固定 [RangeAudit.data](../SingularPerturbation/Range.lean#L111)：状态 `[0,2]`、界面 0、左源 `f₋=ε`、左边值 0、`T=1`。若 `0<ε<1/100`，闭带连续合法周期场、左开侧 C²˒¹、左边值 ≤0 与左残量 ≥0 合起来推出 `False`。
- [`DiplomPhysical.RangeAudit.no_periodic_solution`](../SingularPerturbation/Range.lean#L222)：同一触边数据、同一 ε 窗口，`PeriodicSolution data ε u` 不可能。不是所有零缓冲数据都无解。
- [`DiplomPhysical.RangeAudit.no_barriers`](../SingularPerturbation/Range.lean#L224)：同一固定数据和窗口，不存在满足 `OrderedBarrierPair` 的两障碍；不排除有正缓冲的其他数据。

### 退化解在物理闭侧的正则性 · Гладкость вырожденных решений вплоть до границы раздела · Regularity of reduced solutions up to the interface

- [`DiplomPhysical.Pullback.left_denominator_tube`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1139)：双支退化解、`A₋(·,·,·,0)` 在左闭侧连续，得沿 **左** 拉回图的分母统一非零管。任意标量场的版本见 A 的 `abs_lower_on_relativeTube`。
- [`DiplomPhysical.Pullback.right_denominator_tube`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1150)：双支退化解及右闭侧 `A₊` 的切片连续性，得右拉回图分母绝对值下界；分母本身在图上为负。
- [`DiplomPhysical.Pullback.FirstJet.left_physical_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1212)：双支退化解、C¹ 界面和左边值、左侧 `A₋,f₋` 的 `SliceC1` 推出左拉回场的 H1–H6；不是 H1–H6 的一般参数导数定理本身。
- [`DiplomPhysical.Pullback.FirstJet.right_physical_hypotheses`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1237)：右边值和右 `SliceC1`、C¹ 界面及双支退化解，得到右带有符号拉回场的 H1–H6。
- [`DiplomPhysical.Pullback.TimeBridge.left_fixed_x_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1323)：上述左侧 C¹ 数据及 `−1<x<x₀(t₀)`，在**固定物理 x** 求真实时间导数，含逆坐标随时修正。
- [`DiplomPhysical.Pullback.TimeBridge.right_fixed_x_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1339)：右侧 C¹ 数据、双支退化解及 `x₀(t₀)<x<1`，得固定物理点时间导数；不包括界面轨道。
- [`DiplomPhysical.Pullback.JointCOne.left_physical_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1492)：双支退化解、C¹ 界面及左边值、左闭侧 `SliceC1`，得左退化解在原左闭侧相对联合 C¹。
- [`DiplomPhysical.Pullback.JointCOne.right_physical_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1501)：双支退化解、C¹ 界面及右边值、右 `SliceC1`，得右退化解在右闭侧相对联合 C¹。
- [`DiplomPhysical.Pullback.SecondCoefficients.left_direction_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1541)：双支退化解、C² 界面及左 `SliceC2`、C¹ 左边值，得左拉回物理场任意固定方向导数沿解图 C¹。
- [`DiplomPhysical.Pullback.SecondCoefficients.right_direction_c1`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1553)：右 `SliceC2`、C² 界面、C¹ 右边值及双支退化解，得右场方向分量沿图 C¹；任意场的一般版见 A 的 `direction_graph_c1`。
- [`DiplomPhysical.Pullback.VariationTime.left_second_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1642)：双支退化解、C² 界面及左边值、左 `SliceC2`，得左拉回 `ψₜ` 的 `TimeRegular`（包括实际二阶时间导数）；不是固定物理 `x` 的二阶公式。
- [`DiplomPhysical.Pullback.VariationTime.right_second_time`](../SingularPerturbation/Archive/PhysicalRegularity.lean#L1650)：相应右闭侧二阶数据及双支退化解，得右 `ψₜ` 的 `TimeRegular`，包括拉回端点。
- [`DiplomPhysical.Pullback.JointCTwo.left_physical_c2`](../SingularPerturbation/Archive/Matching.lean#L86)：双支退化解、左 `SliceC2`、C² 界面和左边值，得原左闭侧 `φ₋` 相对联合 C²。
- [`DiplomPhysical.Pullback.JointCTwo.right_physical_c2`](../SingularPerturbation/Archive/Matching.lean#L108)：双支退化解、右 `SliceC2`、C² 界面和右边值，得原右闭侧 `φ₊` 相对联合 C²，不是跨界面 C²。
- [`DiplomPhysical.Pullback.ThirdCoefficients.left_direction_c2`](../SingularPerturbation/Archive/Matching.lean#L166)：双支退化解、C³ 界面及左 `SliceC3`、C² 左边值，得左场方向导数沿图 C²。
- [`DiplomPhysical.Pullback.ThirdCoefficients.right_direction_c2`](../SingularPerturbation/Archive/Matching.lean#L179)：同一双支合同，右 `SliceC3`、C³ 界面及 C² 右边值，得右场方向导数沿图 C²。
- [`DiplomPhysical.Pullback.VariationTwo.left_dt_c2`](../SingularPerturbation/Archive/Matching.lean#L255)：双支退化解、三阶左切片、C³ 界面及左边值，得左拉回解的实际时间偏导在条带相对 C²。
- [`DiplomPhysical.Pullback.VariationTwo.right_dt_c2`](../SingularPerturbation/Archive/Matching.lean#L263)：双支退化解和右侧相应三阶数据，得右 `ψₜ` 在条带相对 C²。
- [`DiplomPhysical.Pullback.JointCThree.left_physical_c3`](../SingularPerturbation/Archive/Matching.lean#L295)：双支退化解、左 `SliceC3`、C³ 界面及左边值，得原左闭侧 `φ₋` 相对联合 C³，不给全轴延拓。
- [`DiplomPhysical.Pullback.JointCThree.right_physical_c3`](../SingularPerturbation/Archive/Matching.lean#L325)：双支退化解、右 `SliceC3`、C³ 界面及右边值，得原右闭侧 `φ₊` 相对联合 C³。
- [`DiplomPhysical.Pullback.JointCThree.left_trace_c3`](../SingularPerturbation/Archive/Matching.lean#L317)：同样的双支退化解和三阶**左侧**数据，得实际界面迹 `t↦φ₋(x₀(t),t)` 为 C³。

### 匹配根、层剖面与一阶修正 · Корень уравнения сращивания, профили слоя и поправка первого порядка · Matching root, layer profiles and first-order correction

下文“三阶两侧数据”指双支退化解、C³ 界面与两端值，以及两侧 `A,f` 的 `SliceC3`。`InterfacePeriodic` 是在合法界面样本上的周期性；`Transversality` 是关于实际匹配积分 `H₀` 的根、负导数及周期选择唯一性等条件；`PhaseCondition` 是两支实际相积分的符号条件，不是对任意标量平均的新名称。

- [`DiplomPhysical.Pullback.MatchingIntegral.physical_H0_c3`](../SingularPerturbation/Archive/Matching.lean#L399)：三阶两侧数据使 `H₀(t,p)` 在 `ℝ×[stateLo,stateHi]` 联合 C³；外部被积函数可改用 A 的 `moving_integral`。
- [`DiplomPhysical.Pullback.PhysicalRoot.periodic_on_states`](../SingularPerturbation/Archive/Matching.lean#L420)：双支退化解及两个 `InterfacePeriodic` 证明实际 `H₀` 对每个**合法**状态样本按 `P.T` 周期；不是 `∀p∈ℝ`。
- [`DiplomPhysical.Pullback.PhysicalRoot.physical_root_c3`](../SingularPerturbation/Archive/Matching.lean#L443)：三阶两侧数据、两侧合法界面周期性及完整 `Transversality` 使指定匹配根 `p₀` 为 C³；不能仅给点态导数负而丢掉根选择条件。
- [`DiplomPhysical.Pullback.PhysicalPhase.physical_phase_bounds`](../SingularPerturbation/Archive/Matching.lean#L563)：三阶两侧数据、合法界面周期性、横截及相位条件给左右实际有向相积分共用的正上下界。仅有任意周期标量场时用 A 的 `positive_integral_bounds`。
- [`DiplomPhysical.Pullback.HalfDecay.physical_profile_decay`](../SingularPerturbation/Archive/Matching.lean#L634)：同组条件下任意满足该 `LeftProfile/RightProfile` 的剖面，在各自半轴以统一 `κ>0` 指数衰减，幅值系数 `stateHi−stateLo`。这是先验界，不在此条造剖面。
- [`DiplomPhysical.Pullback.PhysicalProfiles.periodic_matched_decay`](../SingularPerturbation/Archive/Matching.lean#L692)：三阶两侧数据、界面周期性、横截和相位条件下**构造**同一对周期剖面，原点导数匹配、在各自半轴统一衰减。
- [`DiplomPhysical.Pullback.PhysicalHalfLayer.periodic_half_pairs`](../SingularPerturbation/Archive/Matching.lean#L796)：同组输入，所得同一对周期剖面同时满足 `HalfLayerPairAt` 及共同指数界；本条不输出时间正则性。
- [`DiplomPhysical.Pullback.FiniteLayerTime.physical_segments_c1`](../SingularPerturbation/Archive/Matching.lean#L851)：三阶两侧数据、界面周期性、横截以及给定实际左右剖面族：其对应负/正半轴的任意**固定有限**缩放段各自联合 C¹。
- [`DiplomPhysical.Pullback.LayerTimeLaw.physical_time_laws`](../SingularPerturbation/Archive/Matching.lean#L957)：同一物理数据、界面条件及给定左右剖面，得到每个有符号有限段的 `SegmentLaw`：时间变分方程中使用总状态与端态的实际系数。
- [`DiplomPhysical.Pullback.LayerTailSign.physical_tail_sign`](../SingularPerturbation/Archive/Matching.lean#L1183)：三阶两侧数据、界面周期性、横截和相位条件给所有合法剖面共用的 `R,μ>0`：远左 `A₋≥μ`，远右 `A₊≤−μ`。
- [`DiplomPhysical.Pullback.TailComparison.physical_dt_decay`](../SingularPerturbation/Archive/Matching.lean#L1392)：上述相位/横截条件及**同一给定周期**剖面族，使 `|∂ₜQ±|` 在对应全半轴与全时间一致指数衰减；若源及耗散已有外部界，可直接用 B 的 `two_tails`。
- [`DiplomPhysical.Pullback.WeightedSource.physical_source_decay`](../SingularPerturbation/Archive/Matching.lean#L2178)：三阶两侧数据再加正 `E`、各侧闭盒 C² 及 `PeriodicData`、横截和相位条件，得各合法剖面的指定 `profileSource` 共同指数界。不是任意源自发衰减；吸收 `|ξ|` 用 A 的 `absorb_linear`。
- [`DiplomPhysical.Pullback.FirstMatch.negative_denominator`](../SingularPerturbation/Archive/Matching.lean#L2818)：[Inputs](../SingularPerturbation/Physical.lean#L433) 及同一 [Fixed](../SingularPerturbation/Archive/Matching.lean#L2688) 识别界面分母为 `∂ₚH₀(t,p₀(t))<0`。此签名是逐 `t` 严格负；统一负间隙还需连续性、正周期等（见下方独立引理）。
- [`DiplomPhysical.Pullback.FirstMatch.physical_first_order`](../SingularPerturbation/Archive/Matching.lean#L2950)：`Inputs` 含双支退化解、三阶切片、闭盒正则/周期和相位/横截数据；输出同一 `Fixed` 以及 `PhysicalMatched` 的界面和两支一阶响应。不能换成任意匹配族，也没有 PDE 解误差。

<a id="extra"></a>
## 精选以外的入口（不计入 139） · Другие результаты (вне списка 139) · Additional results (outside the selected 139)

### B · 两点狄利克雷问题 · Двухточечная задача Дирихле · Two-point Dirichlet problem

在 `[0,1]` 上 `u″=q(u), u(0)=u₀, u(1)=u₁`。两种入口均要求 `q:ℝ→ℝ` 全局连续且反序，并在给定 `[a,b]` 上有 `|q|≤M`。

1. **解算子障碍 · Барьеры для оператора решения · Solution-operator barriers.** [`DiplomP2mono.nagumo_monotone_end_to_end`](../SingularPerturbation/Nagumo/Monotone.lean#L441)：在闭段验证 `a≤T(a)`、`T(b)≤b`；`T(v)` 解给定端值和右端 `q(v(x))` 的线性问题。[例：`q(z)=−z`，端值 0、1，障碍 −1、2](../examples/Nagumo.lean#L8)。有函数障碍、已知对应算子不等式时，用[函数版本](../SingularPerturbation/Nagumo/FunctionBarriers.lean#L281)。
2. **折角上下解 · Верхнее и нижнее решения с изломами · Upper and lower solutions with corners.** [`DiplomJumpNagumo.nagumo_jump_end_to_end`](../SingularPerturbation/Nagumo/JumpExistence.lean#L168)：`0<t₀<1`，全局连续的 `α,β` 在闭段满足 `a≤α≤β≤b`，端值夹住所给边值。两开侧有实际一、二阶导数，`q(α)≤α″, β″≤q(β)`；两侧一阶导数连续直到折点，在折点为真实单侧导数，`α′₋≤α′₊` 而 `β′₊≤β′₋`。[例：`q=0,t₀=1/2`，下解向上折、上解向下折](../examples/Nagumo.lean#L49)。

两条输出有给定端值、在闭段连续的 `u`，并在**整个**开段有 `HasDerivAt (deriv u) (q (u x)) x`。无非线性解唯一性、无显式夹逼字段；不处理依赖斜率的右端。[导数与算子条件对照](Nagumo.md)。

### 可单独导入的用户接口 · Тематические модули · Single-topic imports

[两种障碍的完整签名和新旧对应 · Условия для барьеров · Barrier API and compatibility](TwoPointBVP.md)。前两项调用上述 B 类存在性结果，第三项使用 A 类原名。此处是调用方式，不增加 139 的分母或独立数学结果数。

[常数障碍：端值 1、4 跨过反应项 `3−max(u,2)` 的折点 · Постоянные барьеры и нелинейная правая часть · Constant barriers with a switching reaction](../examples/ConstantBarrierBVP.lean)

```lean
import SingularPerturbation.Nagumo.ConstantBarriers
#check TwoPointBVP.exists_solution_of_constant_barriers
```

[折角障碍：非零常源，上解在 `1/3` 处严格向下折 · Строгий излом верхнего барьера в `1/3` · Strict corner of the upper barrier at `1/3`](../examples/CornerBarrierBVP.lean)

```lean
import SingularPerturbation.Nagumo.CornerBarriers
#check TwoPointBVP.exists_solution_of_corner_barriers
```

[离层指数估计：在移动中心外一致吸收 `ε⁻²` · Равномерная оценка вдали от подвижного центра · A tail bound uniform outside a moving strip](../examples/ExponentialTails.lean)

```lean
import SingularPerturbation.Estimates.ExponentialTails
#check SingPertCore.inv_pow_exp_away_le_pow
```

### B · 固定 ε > 0 的传输问题 · Задача сопряжения при фиксированном ε > 0 · Transmission at fixed ε > 0

- **D2（线性）**：[`Rev129PeriodicTransmission.d2_complete`](../SingularPerturbation/Rev129D2Unique.lean#L405) 的 [`solve_unique`](../SingularPerturbation/Rev129D2Contract.lean#L96) 直接针对归一化的 `uₜ−uₓₓ+b±uₓ+λu=h±`，**签名没有 ε**。外部可提供满足 [LinData](../SingularPerturbation/Rev129D2Contract.lean#L67) 的分段漂移与源：有界、可测、时间周期、内部紧矩形上抛物 Hölder；界面 C¹、端值 C² 周期、`λ>0, 2B≤√λ`。域为 `[-1,1]×ℝ`，在两外端取给定 Dirichlet 数据。得一周期解、空间梯度估计和**闭带上的**唯一性，空间一阶正则穿过界面、二阶仅在两开侧。不据此宣称 ε 一致。
- **D3（非线性）**：[`Rev129PeriodicTransmission.d3_exists_trapped_of_barriers`](../SingularPerturbation/TransmissionApplications.lean#L9) 对同一几何和两端数据，在左右开侧分别解 `ε(uₓₓ−uₜ)=A±uₓ+f±`。[SideSmoothInputs](../SingularPerturbation/Rev129D2Contract.lean#L108) 固定 `0<ε≤E`，给出合法闭盒上的 C¹ 周期系数；须另给 [OrderedBarrierPair](../SingularPerturbation/Physical.lean#L342)（值域、有序、残量方向、界面跳向和边界等）及 [BarrierGradientBound](../SingularPerturbation/NextBlockTarget_D4.lean#L96)。输出**同一个**周期解在闭带全程被夹住；不由裸数据产生障碍，不给非线性唯一性或 `ε→0` 误差率。两条均无需论文渐近剖面作为输入。
- **D4（比较）**：[`Rev126ReviewPlanD4.d4_complete`](../SingularPerturbation/Rev127D4ComparisonPackage.lean#L7) 是[带初边值、界面跳和算子符号等条件的比较合同](../SingularPerturbation/NextBlockTarget_D4.lean#L112)，不是另一条造解定理。[D2/D3 调用例](../examples/Use.lean)。

### C · 修正后的近似 · Приближение с поправкой · Corrected approximation

**Rev126** 的 [`DiplomPhysical.Pullback.Rev126CorrCenter.corrected_center_uniform_package`](../SingularPerturbation/FirstOrder/Rev126CorrCenterPackage.lean#L142) 不是 D3。必须给论文 `Inputs`、同一组 `Fixed` 和 [StrictSideMargin](../SingularPerturbation/FirstOrder/Rev15UniformMargin.lean#L15)（两支退化态在各自整个闭侧严格落在状态区间内部）。[目标合同](../SingularPerturbation/FirstOrder/NextBlockTarget.lean#L11) 对同一个 `0<ε≤ε₀<min(1,E)` 窗口给出：原近似 `U` 到修正中心 `V` 的值段留有共同正余量，`|V−U|≤Bε²`、两开侧 `|R(V)|≤Cε`、外边值偏差 ≤`Cε²`、界面取值指定且两侧单侧斜率相同。`U,V` 都是近似；这不是 `|u−V|≤Cε²`，绝对残量不提供障碍残量的符号。

相邻阶段：[Rev125 的双侧共同残量窗口](../SingularPerturbation/FirstOrder/Rev125BothSidesResidual.lean#L408) 也需 `Inputs, Fixed, StrictSideMargin`；[二阶匹配与斜率跳示例](../examples/SecondOrderStages.lean#L45) 使用同一组二阶代表及相应 C⁴/余量输入，不给全部非线性余项或完整有序障碍。见[阶段结果与假设](../REUSE.md)。

**只需要其中的估计？ · Нужна только оценка? · Need only the estimate?** 周期标量函数处处负、需统一余量时，用已有的 [`DiplomPhysical.Pullback.ProtoR10.exists_neg_gap`](../SingularPerturbation/FirstOrder/R10Scalar.lean#L7)（连续、正周期）。已有缓冲与逐点扰动界时，用 [`SingPertCore.stateRangeOn_of_buffered_perturbation`](../SingularPerturbation/Core.lean#L58)（仍以 `P` 传区间端点）；指数尾、通量或线性响应则见 [A](#analysis)、[B](#equations)。这些引理不提供物理 `Inputs`、同一 `Fixed` 或严格余量。
