import SingularPerturbation

open DiplomPhysical Rev126ReviewPlanD4 Rev129PeriodicTransmission

-- 两条给定障碍之间选同一个周期解；界面处不要求跨侧共用二阶导数。
example (P : EquationData) (E ε : ℝ) (α β : Field)
    (hs : SideSmoothInputs P E ε) (hb : OrderedBarrierPair P ε α β)
    (hg : BarrierGradientBound P α β) :
    ∃ u : Field, PeriodicSolution P ε u ∧
      ∀ p ∈ closedStrip, α p.1 p.2 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ β p.1 p.2 := by
  obtain ⟨u, hsol, htrap⟩ := d3_complete.periodic_exists_trapped P E ε α β hs hb hg
  exact ⟨u, hsol, htrap⟩

-- 线性唯一性是在闭带上的相等，不是全空间外推。
example (P : EquationData) (bm bp hm hp : Field) (B lam : ℝ)
    (h : LinData P bm bp hm hp B) (hlam : 0 < lam) (hb : 2 * B ≤ Real.sqrt lam)
    {u w : Field} (hu : LinPeriodic P bm bp hm hp lam u) (hw : LinPeriodic P bm bp hm hp lam w) :
    Set.EqOn (Function.uncurry u) (Function.uncurry w) closedStrip := by
  obtain ⟨_, _, _, uniq⟩ := d2_complete.solve_unique P bm bp hm hp B lam h hlam hb
  exact (uniq u hu).trans (uniq w hw).symm

-- ε⁻¹ 缩放的一阶尾项，在离层距离至少 1 处一致为 O(ε²)。
open Filter
open scoped Topology
example : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : ℝ, 1 ≤ |x| →
    (1 / ε) * Real.exp (-(2 * |x| / ε)) ≤ ε ^ 2 := by
  simpa using SingPertCore.inv_pow_exp_away_le_pow 2 1 (by norm_num) (by norm_num) 1 2
