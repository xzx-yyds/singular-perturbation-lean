import SingularPerturbation.SecondOrder.Rev128SecQ2BoxTaylor

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem abs_sub_slope_taylor_one_between {f f' : ℝ → ℝ} {a b C : ℝ}
    (hcont : ContinuousOn f (Icc (min a b) (max a b)))
    (hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ Ioo (min a b) (max a b), |f' x - f' a| ≤ C) :
    |f b - f a - (b - a) * f' a| ≤ C * (max a b - min a b) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at *
    exact abs_sub_slope_taylor_one h hcont hd hC
  · subst h; simp
  · rw [min_eq_right h.le, max_eq_left h.le] at *
    exact abs_sub_slope_taylor_one_left h hcont hd hC
theorem abs_sub_slope_taylor_two_between {f f' f'' : ℝ → ℝ} {a b c C : ℝ}
    (hcont : ContinuousOn f (Icc (min a b) (max a b)))
    (hcont' : ContinuousOn f' (Icc (min a b) (max a b)))
    (hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Ioo (min a b) (max a b), |f'' x - c| ≤ C) :
    |f b - f a - (b - a) * f' a - (b - a) ^ 2 / 2 * c| ≤ C * (max a b - min a b) ^ 2 := by
  rcases lt_trichotomy a b with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at *
    exact abs_sub_slope_taylor_two h hcont hcont' hd hd' hC
  · subst h; simp
  · rw [min_eq_right h.le, max_eq_left h.le] at *
    exact abs_sub_slope_taylor_two_left h hcont hcont' hd hd' hC
theorem tendsto_zero_of_abs_le_mul {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), |f s| ≤ K * ε) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  have hpos : 0 < ε / (K + 1) := div_pos hε hK1
  have hb : K * (ε / (K + 1)) < ε := by
    have h1 : K / (K + 1) < 1 := by
      rw [div_lt_one hK1]; linarith
    have h2 : K * (ε / (K + 1)) = (K / (K + 1)) * ε := by field_simp
    rw [h2]
    calc (K / (K + 1)) * ε < 1 * ε := by nlinarith
      _ = ε := one_mul ε
  filter_upwards [h _ hpos] with s hs
  rw [Real.dist_eq, sub_zero]
  linarith
theorem tendsto_prod3 {u x : ℝ → ℝ} {zb : ℝ × ℝ} {l : Filter ℝ}
    (hu : Tendsto u l (𝓝 zb.1)) (hx : Tendsto x l (𝓝 zb.2)) :
    Tendsto (fun s => ((u s, x s), (0 : ℝ))) l (𝓝 ((zb.1, zb.2), 0)) := by
  have h1 : Tendsto (fun s => (u s, x s)) l (𝓝 (zb.1, zb.2)) := hu.prodMk_nhds hx
  exact h1.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
theorem eventually_eps_slab {F : ((ℝ × ℝ) × ℝ) → ℝ} {K : Set ((ℝ × ℝ) × ℝ)}
    {zb : ℝ × ℝ} (hF : ContinuousWithinAt F K ((zb.1, zb.2), 0)) {u x : ℝ → ℝ}
    (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 zb.1))
    (hx : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 zb.2))
    (hK : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ e ∈ Icc 0 s, ((u s, x s), e) ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ e ∈ Icc 0 s, |F ((u s, x s), e) - F ((zb.1, zb.2), 0)| ≤ ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hF ε hε
  have hbase : Tendsto (fun s : ℝ => ((u s, x s), (0 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 ((zb.1, zb.2), 0)) :=
    tendsto_prod3 hu hx
  have hd1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist ((u s, x s), (0 : ℝ)) ((zb.1, zb.2), 0) < δ / 2 :=
    hbase.eventually (Metric.ball_mem_nhds (x := ((zb.1, zb.2), 0)) (ε := δ / 2) (by linarith))
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < δ / 2 :=
    hid.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hd1, hd2, hK] with s h1 h2 hKs
  intro e he
  have hA : dist (u s, x s) (zb.1, zb.2) ≤ δ / 2 := by
    rw [Prod.dist_eq] at h1
    exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) h1)
  have hB : dist e (0 : ℝ) ≤ δ / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg he.1]
    linarith [he.2]
  have hlt : dist ((u s, x s), e) ((zb.1, zb.2), 0) < δ := by
    rw [Prod.dist_eq]
    exact lt_of_le_of_lt (max_le hA hB) (by linarith)
  have h := hball (hKs e he) hlt
  rw [Real.dist_eq] at h
  exact h.le
theorem eventually_x_slab {F : ((ℝ × ℝ) × ℝ) → ℝ} {K : Set ((ℝ × ℝ) × ℝ)}
    {zb : ℝ × ℝ} (hF : ContinuousWithinAt F K ((zb.1, zb.2), 0)) {u x : ℝ → ℝ}
    (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 zb.1))
    (hx : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 zb.2))
    (hK : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ x' ∈ Icc (min zb.2 (x s)) (max zb.2 (x s)), ((u s, x'), (0:ℝ)) ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x' ∈ Icc (min zb.2 (x s)) (max zb.2 (x s)),
      |F ((u s, x'), (0:ℝ)) - F ((zb.1, zb.2), 0)| ≤ ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hF ε hε
  have hd1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (u s) zb.1 < δ / 2 :=
    hu.eventually (Metric.ball_mem_nhds (x := zb.1) (ε := δ / 2) (by linarith))
  have hd2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (x s) zb.2 < δ / 2 :=
    hx.eventually (Metric.ball_mem_nhds (x := zb.2) (ε := δ / 2) (by linarith))
  filter_upwards [hd1, hd2, hK] with s h1 h2 hKs
  intro x' hx'
  have hA : dist (u s) zb.1 ≤ δ / 2 := le_of_lt h1
  have hB : dist x' zb.2 ≤ δ / 2 := by
    have h3 : dist x' zb.2 ≤ dist (x s) zb.2 := by
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total zb.2 (x s) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hx'
        rw [abs_of_nonneg (by linarith [hx'.1]), abs_of_nonneg (by linarith)]
        linarith [hx'.2]
      · rw [min_eq_right hle, max_eq_left hle] at hx'
        rw [abs_of_nonpos (by linarith [hx'.2]), abs_of_nonpos (by linarith)]
        linarith [hx'.1]
    linarith
  have hlt : dist ((u s, x'), (0:ℝ)) ((zb.1, zb.2), 0) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact lt_of_le_of_lt (max_le (max_le hA hB) (by rw [dist_self]; linarith)) (by linarith)
  have h := hball (hKs x' hx') hlt
  rw [Real.dist_eq] at h
  exact h.le
theorem eventually_u_slab {F : ((ℝ × ℝ) × ℝ) → ℝ} {K : Set ((ℝ × ℝ) × ℝ)}
    {zb : ℝ × ℝ} (hF : ContinuousWithinAt F K ((zb.1, zb.2), 0)) {u : ℝ → ℝ}
    (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 zb.1))
    (hK : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ u' ∈ Icc (min zb.1 (u s)) (max zb.1 (u s)), ((u', zb.2), (0:ℝ)) ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u' ∈ Icc (min zb.1 (u s)) (max zb.1 (u s)),
      |F ((u', zb.2), (0:ℝ)) - F ((zb.1, zb.2), 0)| ≤ ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hF ε hε
  have hd2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (u s) zb.1 < δ / 2 :=
    hu.eventually (Metric.ball_mem_nhds (x := zb.1) (ε := δ / 2) (by linarith))
  filter_upwards [hd2, hK] with s h2 hKs
  intro u' hu'
  have hA : dist u' zb.1 ≤ δ / 2 := by
    have h3 : dist u' zb.1 ≤ dist (u s) zb.1 := by
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total zb.1 (u s) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hu'
        rw [abs_of_nonneg (by linarith [hu'.1]), abs_of_nonneg (by linarith)]
        linarith [hu'.2]
      · rw [min_eq_right hle, max_eq_left hle] at hu'
        rw [abs_of_nonpos (by linarith [hu'.2]), abs_of_nonpos (by linarith)]
        linarith [hu'.1]
    linarith
  have hlt : dist ((u', zb.2), (0:ℝ)) ((zb.1, zb.2), 0) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine lt_of_le_of_lt (max_le (max_le hA ?_) ?_) (by linarith)
    · rw [dist_self]; linarith
    · rw [dist_self]; linarith
  have h := hball (hKs u' hu') hlt
  rw [Real.dist_eq] at h
  exact h.le
noncomputable def base3 (P : EquationData) (φm φp : Field) (D : Pieces) (side : Side)
    (ξ t p : ℝ) : (ℝ × ℝ) × ℝ :=
  ((outer φm φp side (P.x0 t) t + D.Q0 side ξ t p, P.x0 t), 0)
noncomputable def dirc (P : EquationData) (E : ℝ) (side : Side) (t : ℝ)
    (G : ((ℝ × ℝ) × ℝ) → ℝ) (v : (ℝ × ℝ) × ℝ) : ((ℝ × ℝ) × ℝ) → ℝ :=
  fun q => direction (boxT P E side t) G v q
noncomputable def fdirc (P : EquationData) (E : ℝ) (side : Side) (t : ℝ)
    (v : (ℝ × ℝ) × ℝ) : ((ℝ × ℝ) × ℝ) → ℝ :=
  fun q => direction (boxT P E side t) (fsl P side t) v q
noncomputable def Bcoef (P : EquationData) (φm φp : Field) (D : Pieces) (E : ℝ) (side : Side)
    (ξ t p : ℝ) : ℝ :=
  ξ * sideDx P side (outer φm φp side) t (P.x0 t)
    + regular1 P φm φp E side (P.x0 t) t + D.Q1 side ξ t p
noncomputable def Mcoef (P : EquationData) (φm φp : Field) (D : Pieces) (E : ℝ) (side : Side)
    (ξ t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t)
    + ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) + D.outer2 side (P.x0 t) t
end Rev128SecondOrderBarrier
