# 求解 `u'' = q(u)` 的两个入口

在 `[0,1]` 上指定 `u(0)=u₀`、`u(1)=u₁`。两个入口都要求 `q : ℝ → ℝ` 全局连续且反序，并给出 `a ≤ b` 和 `∀ z ∈ [a,b], |q(z)| ≤ M`。选用哪一个取决于手上有什么障碍数据：

| 数据 | 只需导入 | 调用 |
|---|---|---|
| 两个常数 `a,b` | `SingularPerturbation.Nagumo.ConstantBarriers` | `TwoPointBVP.exists_solution_of_constant_barriers` |
| 两个在同一点 `t` 允许折角的函数 `α,β` | `SingularPerturbation.Nagumo.CornerBarriers` | `TwoPointBVP.exists_solution_of_corner_barriers` |

**常数障碍。** `TwoPointBVP.constantSourceSolution k u₀ u₁ x` 是常源 `v''=k` 的 Dirichlet 解。用 `TwoPointBVP.constantSourceSolution_eq` 改写为

`u₀ + (u₁-u₀)x + k(x²-x)/2`。

分别代入 `k=q(a),q(b)`，在整个闭区间验证前者不小于 `a`、后者不大于 `b`。这是原定理的解算子条件，不要求 `q(a) ≤ 0 ≤ q(b)`。[非仿射算例](../examples/ConstantBarrierBVP.lean) 取 `q(z)=3-max(z,2)`，端值 `1,4` 跨过反应项的折点。

**折角障碍。** 给出全局连续的 `α,β`，且 `a ≤ α ≤ β ≤ b` 在 `[0,1]` 成立。`TwoPointBVP.CornerDerivatives v t` 存放 `v` 在 `(0,t)` 和 `(t,1)` 两侧的一、二阶导数函数、相应的 `HasDerivAt` 证据、一阶导数的闭侧连续性以及在 `t` 的两个单侧迹。它不要求在 `t` 可微。

在 `0<t<1`、两端值各自落在 `[α,β]` 的前提下，两侧分别核验 `q(α) ≤ α''`、`β'' ≤ q(β)`，并在 `t` 核验 `α'₋ ≤ α'₊`、`β'₊ ≤ β'₋`。[算例](../examples/CornerBarrierBVP.lean) 对 `q=1`、端值 `1,2`，以 `x²-3` 为下解、`4-|x-1/3|` 为上解；上解斜率从 `1` 严格跳到 `-1`。

**结论的边界。** 两者均返回一个 `u : ℝ → ℝ` 及两端值、闭区间连续性、全部开区间上的 `HasDerivAt (deriv u) (q (u x)) x`。折角位置也在方程成立的开区间内。结论不提供唯一性、夹逼字段或 `ContDiffOn` 字段；不处理依赖 `u'` 的反应项。

## 与旧接口的关系

| 现入口 | 原声明 | 签名变化 |
|---|---|---|
| `TwoPointBVP.exists_solution_of_constant_barriers` | `DiplomP2mono.nagumo_monotone_end_to_end` | 参数从结论或条件推断，亦可用 `(a := …)` 等显式指定；常障碍上的 `DiplomP2iter.Tbvp` 与 `constantSourceSolution (q a)` 或 `(q b)` 定义相等。 |
| `TwoPointBVP.constantSourceSolution_eq` | `DiplomP2mono.bvpSol_const` | 同一二次式，用中性常源解名称。 |
| `TwoPointBVP.exists_solution_of_corner_barriers` | `DiplomJumpNagumo.nagumo_jump_end_to_end` | 两个 `CornerDerivatives` 值收纳原有八个导数函数及相应正则条件；`t` 的范围、每个端值的两条不等式用区间成员资格表示。两组曲率不等式和两条跳向不等式仍为显式前提。 |

常障碍模块直接导入 `Nagumo.Monotone`（经 `Nagumo.Linear` 到 `MathlibBridge`）；折角模块直接导入 `Nagumo.JumpExistence`（经 `Nagumo.FunctionBarriers`、`Nagumo.JumpComparison`，包含同一单调迭代基础）。均不经总入口。原声明、结论和导入路径均不变；这两个入口不是新的存在性结果。旧侧条件的完整逐项说明见 [Nagumo.md](Nagumo.md)。
