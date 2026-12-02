# 标量二点边值问题：常数障碍与带折角的障碍

在 `[0,1]` 上给定 `u(0)=u₀`、`u(1)=u₁`，考虑 `u''=q(u)`。下列存在性定理均要求 `q : ℝ → ℝ` 全局连续且反序，并给定 `a ≤ b` 和 `∀ z ∈ [a,b], |q(z)| ≤ M`。它们不要求 Lipschitz 压缩；这里没有依赖 `u'` 的非线性项，也没有一般 Bernstein–Nagumo 增长条件定理。

```lean
import SingularPerturbation.Nagumo.JumpExistence
```

[中性接口、常源解公式与两个独立用例](TwoPointBVP.md)。下文保留原名，以便核查旧代码。

**用解算子验证常数障碍。** `DiplomP2iter.Tbvp q u₀ u₁ v` 是以 `q(v(x))` 为源项、端值为 `u₀,u₁` 的线性边值解，记为 `T(v)`。若 `a ≤ T(a)(x)` 且 `T(b)(x) ≤ b` 对整个闭区间成立，`DiplomP2mono.nagumo_monotone_end_to_end` 给出解。这两个不等式是前提，不是仅由 `a ≤ b` 导出的结论。`DiplomP2monoFun.nagumo_monotone_end_to_end_fun` 把常数换成全局连续函数 `α,β`，要求 `a ≤ α ≤ β ≤ b` 和 `α ≤ T(α)`、`T(β) ≤ β` 在闭区间成立。

**用分段导数验证函数障碍。** 对一个 `0<t₀<1`，`DiplomJumpNagumo.nagumo_jump_end_to_end` 用以下条件代替解算子不等式。仍需 `α,β` 全局连续且在 `[0,1]` 上满足 `a ≤ α ≤ β ≤ b`。

| 条件 | 下解 `α` | 上解 `β` |
|---|---|---|
| 左、右端值 | `α(0) ≤ u₀`，`α(1) ≤ u₁` | `u₀ ≤ β(0)`，`u₁ ≤ β(1)` |
| `(0,t₀)` 和 `(t₀,1)` 各侧 | `q(α) ≤ α''` | `β'' ≤ q(β)` |
| `t₀` 的导数跳 | `α′₋(t₀) ≤ α′₊(t₀)`（向上） | `β′₊(t₀) ≤ β′₋(t₀)`（向下） |

调用时提供两侧一阶、二阶导数函数及各自的 `HasDerivAt` 证据；一阶函数在相应**闭**侧连续，在 `t₀` 实现左、右单侧导数（`HasDerivWithinAt`，分别取 `Iio t₀` 和 `Ioi t₀`）。允许导数相等。`DiplomTbvpCriterion.lower_solution_le_Tbvp` 与 `upper_solution_ge_Tbvp` 分别将这两列条件变成相应的解算子不等式。

上述三条存在性定理的结论具有同一形式：存在一个 `u : ℝ → ℝ`，实现两个给定端值，在 `[0,1]` 连续，对所有 `x ∈ (0,1)` 有 `HasDerivAt (deriv u) (q (u x)) x`。带跳的是障碍，不是这个结论所要求的方程；结论覆盖 `x=t₀`。声明不返回非线性解的唯一性、全实轴方程、显式 `α ≤ u ≤ β` 字段或额外的 `ContDiffOn` 字段。

[两个可运行示例](../examples/Nagumo.lean) 都取 `u₀=0,u₁=1`。`minusId` 用 `q(z)=-z` 和常数障碍 `-1,2`，借 `DiplomP2mono.bvpSol_const` 验证两条解算子不等式。`strictCorners` 用 `q=0`、`t₀=1/2`、`α(x)=|x−1/2|−1`、`β(x)=2−|x−1/2|`；前者斜率从 `-1` 跳到 `1`，后者从 `1` 跳到 `-1`。两个例子都直接应用相应的存在性定理，不预设解函数。
