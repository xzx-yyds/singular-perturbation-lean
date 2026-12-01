import SingularPerturbation.Physical
open Set Classical MeasureTheory Filter Topology
open scoped Topology intervalIntegral NNReal ContDiff
namespace DiplomCounterexample
theorem deriv2_nonneg_of_isLocalMin_local {v g g' : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin v x₀)
    (hv : ∀ᶠ x in 𝓝 x₀, HasDerivAt v (g x) x)
    (hg : HasDerivAt g (g' x₀) x₀)
    (hneg : g' x₀ < 0) : False := by
  rw [Metric.eventually_nhds_iff] at hv
  rcases hv with ⟨r, hr, hrprop⟩
  have hx₀r : dist x₀ x₀ < r := by simp [hr]
  have hg0 : g x₀ = 0 := hmin.hasDerivAt_eq_zero (hrprop hx₀r)
  have hmin' : ∀ᶠ y in 𝓝 x₀, v x₀ ≤ v y := hmin
  rw [Metric.eventually_nhds_iff] at hmin'
  rcases hmin' with ⟨η, hη, hηprop⟩
  have hlim := hg.tendsto_slope
  have hev : ∀ᶠ y in 𝓝[≠] x₀, slope g x₀ y < 0 := by
    have h := hlim.eventually (Iio_mem_nhds hneg)
    simpa using h
  rw [eventually_nhdsWithin_iff] at hev
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδprop⟩
  set d := min (min δ η) r / 2 with hd
  have hdpos : 0 < d := by
    have : 0 < min (min δ η) r := lt_min (lt_min hδ hη) hr
    positivity
  have hdδ : d < δ := by
    have : min (min δ η) r ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
    simp [hd]
    linarith
  have hdη : d < η := by
    have : min (min δ η) r ≤ η := le_trans (min_le_left _ _) (min_le_right _ _)
    simp [hd]
    linarith
  have hdr : d < r := by
    have : min (min δ η) r ≤ r := min_le_right _ _
    simp [hd]
    linarith
  set y := x₀ + d with hy
  have hypos : x₀ < y := by simp [hy]; linarith
  have hneg_right : ∀ z, x₀ < z → z < y → g z < 0 := by
    intro z hz1 hz2
    have hdist : dist z x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hzne : z ≠ x₀ := by linarith
    have hsl := hδprop hdist hzne
    have hslope : slope g x₀ z = g z / (z - x₀) := by
      simp [slope, hg0, div_eq_inv_mul]
    rw [hslope] at hsl
    have hzpos : 0 < z - x₀ := by linarith
    by_contra h
    push Not at h
    have hquot : 0 ≤ g z / (z - x₀) := div_nonneg h hzpos.le
    linarith
  have hvcont : ContinuousOn v (Set.Icc x₀ y) := by
    intro z hz
    have hzr : dist z x₀ < r := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
      linarith [hz.2, hypos, hdr]
    exact (hrprop hzr).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn v (Set.Icc x₀ y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x₀ y)
    · exact hvcont
    · intro z hz
      have hz' : x₀ < z ∧ z < y := by simpa using hz
      have hzr : dist z x₀ < r := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hz'.1])]
        linarith [hz'.2, hypos, hdr]
      have hzd : deriv v z = g z := (hrprop hzr).deriv
      rw [hzd]
      exact hneg_right z hz'.1 hz'.2
  have hlt : v y < v x₀ :=
    hanti (left_mem_Icc.mpr (le_of_lt hypos)) (right_mem_Icc.mpr (le_of_lt hypos)) hypos
  have hdistη : dist y x₀ < η := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hdpos])]
    simp [hy]
    linarith
  have hle := hηprop hdistη
  linarith
end DiplomCounterexample
namespace DiplomP6x
theorem exp_neg_inv_le_factorial_mul (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Real.exp (-(1 / ε)) ≤ (Nat.factorial n : ℝ) * ε ^ n := by
  have hs : 0 < 1 / ε := by positivity
  have hpow : (1 / ε) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (1 / ε) :=
    Real.pow_div_factorial_le_exp (1 / ε) hs.le n
  have hposF : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hposE : (0 : ℝ) < Real.exp (1 / ε) := Real.exp_pos _
  have h1 : Real.exp (-(1 / ε)) = 1 / Real.exp (1 / ε) := by
    rw [Real.exp_neg]
    simp [one_div]
  rw [h1]
  have h2 : 1 / Real.exp (1 / ε) ≤ 1 / ((1 / ε) ^ n / (Nat.factorial n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hpow
  have hne : ((1 / ε) ^ n) ≠ 0 := by positivity
  have hinv : ((1 / ε) ^ n)⁻¹ = ε ^ n := by
    rw [one_div, ← inv_pow, inv_inv]
  have h3 : 1 / ((1 / ε) ^ n / (Nat.factorial n : ℝ)) = (Nat.factorial n : ℝ) * ε ^ n := by
    rw [one_div, inv_div, div_eq_mul_inv, hinv]
  rw [h3] at h2
  exact h2

end DiplomP6x
open Set Filter
open scoped Topology
namespace DiplomPhysical.RangeAudit
open Diplom

noncomputable def data : EquationData where
  Am := fun _ _ _ _ => 1
  Ap := fun _ _ _ _ => -1
  fm := fun _ _ _ ε => ε
  fp := fun _ _ _ _ => 1 / 4
  x0 := fun _ => 0
  um := fun _ => 0
  up := fun _ => 5 / 4
  T := 1
  stateLo := 0
  stateHi := 2

private abbrev m : ℝ → ℝ → ℝ := fun _ _ => 0
private noncomputable abbrev p : ℝ → ℝ → ℝ := fun x _ => 1 + x / 4

theorem data_conditions (n : ℕ) : Conditions data.Am data.Ap data.fm data.fp data.x0 data.um data.up data.T n := by
  refine ⟨by norm_num [data], ?_, ?_, m, p, fun _ => 1/2, ?_, ?_, ?_⟩
  · unfold SmoothData
    dsimp [data]
    repeat' apply And.intro
    all_goals first | fun_prop | intros; norm_num
  · intro t
    norm_num [data]
  · constructor <;> intros
    all_goals first | rfl | norm_num [data,m,p]
  · constructor <;> intro t u hu
    · simpa [data,m,p] using hu.1
    · have h : u < 1 := by simpa [data,p] using hu.2
      simp [data,p,intervalIntegral.integral_const]; linarith
  · have form (t z : ℝ) : H0 data.Am data.Ap data.x0 m p t z = 1 - 2*z := by
      simp [H0,data,m,p]; ring
    constructor
    · intro t; rfl
    · intro t; norm_num [data,m,p]
    · intro t; rw [form]; norm_num
    · intro t; simp_rw [form]; norm_num
    · intro q _ _ hq; funext t; have h := hq t; rw [form] at h; linarith

end DiplomPhysical.RangeAudit
open Set Filter
open scoped Topology
namespace DiplomPhysical.RangeAudit
noncomputable section
private def w (e x : ℝ) := 3 * Real.exp (x/e) - e*(x+1)/2
private def wx (e x : ℝ) := 3 * Real.exp (x/e)/e - e/2
private def wxx (e x : ℝ) := 3 * Real.exp (x/e)/e^2
private theorem jets (e x : ℝ) (_he : 0 < e) : HasDerivAt (w e) (wx e x) x ∧ HasDerivAt (wx e) (wxx e x) x := by
  have h := (((hasDerivAt_id x).div_const e).exp.const_mul (3:ℝ))
  constructor
  · convert h.sub ((((hasDerivAt_id x).add_const 1).const_mul e).div_const 2) using 1 <;> first | rfl | (unfold wx; simp only [id_eq]; ring)
  · convert ((h.div_const e).sub_const (e/2)) using 1 <;> first | rfl | (unfold wxx; simp only [id_eq]; ring)
private theorem mid_neg {e : ℝ} (he : 0 < e) (hs : e < 1/100) : w e (-1/2) < 0 := by
  have h := DiplomP6x.exp_neg_inv_le_factorial_mul 2 (2*e) (by positivity)
  have hj : (-1/2 : ℝ)/e = -(1/(2*e)) := by ring
  unfold w; rw [hj]; norm_num at h ⊢; nlinarith [mul_pos he (show 0 < 1/100-e by linarith)]

theorem exclude_lower {e : ℝ} (he : 0 < e) (hs : e < 1/100) {u : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun q : ℝ × ℝ => u q.1 q.2) closedStrip)
    (hr : StateRangeOn data u closedStrip)
    (hper : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, u x (t+1) = u x t)
    (hc2 : ParabolicC21On u (leftOpen data.x0)) (hb : ∀ t, u (-1) t ≤ 0)
    (hop : ∀ q ∈ leftOpen data.x0, 0 ≤ physicalResidual data.Am data.fm e u q.1 q.2) : False := by
  let K := Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1
  let z (x t : ℝ) := w e x - u x t
  have hsub : K ⊆ closedStrip := fun q h => ⟨⟨h.1.1, h.1.2.trans (by norm_num)⟩, mem_univ _⟩
  have hw : Continuous (w e) := by unfold w; fun_prop
  have hz : ContinuousOn (fun q : ℝ × ℝ => z q.1 q.2) K := (hw.comp continuous_fst).continuousOn.sub (hc.mono hsub)
  have hmid : ((-1/2,0) : ℝ × ℝ) ∈ K := by norm_num [K]
  obtain ⟨q,hq,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨_,hmid⟩ hz
  have hmin := hm hmid
  change z q.1 q.2 ≤ w e (-1/2) - u (-1/2) 0 at hmin
  have hnon := (hr _ (hsub hmid)).1
  change 0 ≤ u (-1/2) 0 at hnon
  have hn : z q.1 q.2 < 0 := by linarith [mid_neg he hs]
  have hip : -1 < q.1 ∧ q.1 < 0 := by
    constructor
    · apply lt_of_le_of_ne hq.1.1; intro h; dsimp [z,w] at hn; rw [← h] at hn; linarith [Real.exp_pos ((-1)/e),hb q.2]
    · apply lt_of_le_of_ne hq.1.2; intro h
      have H := (hr _ (hsub hq)).2
      change u q.1 q.2 ≤ 2 at H
      dsimp [z,w] at hn; rw [h] at hn H; simp at hn; linarith
  have hper' := hper q.1 (hsub hq).1
  obtain ⟨t,ht,hv⟩ : ∃ t ∈ Ioo (-1 : ℝ) 1, u q.1 t = u q.1 q.2 := by
    rcases eq_or_lt_of_le hq.2.1 with h|h
    · refine ⟨0,by norm_num,?_⟩; rw [← h]; simpa using hper' (-1)
    rcases eq_or_lt_of_le hq.2.2 with h'|h'
    · refine ⟨0,by norm_num,?_⟩; rw [h']; simpa using (hper' 0).symm
    exact ⟨_,⟨h,h'⟩,rfl⟩
  have hvz : z q.1 t = z q.1 q.2 := by simp only [z,hv]
  have hx : IsLocalMin (fun x => z x t) q.1 := by
    apply (show IsMinOn (fun x => z x t) (Icc (-1 : ℝ) 0) q.1 from ?_).isLocalMin (Icc_mem_nhds hip.1 hip.2)
    intro x hx; change z q.1 t ≤ z x t; rw [hvz]; exact hm (show (x,t) ∈ K from ⟨hx,ht.1.le,ht.2.le⟩)
  have ht' : IsLocalMin (z q.1) t := by
    apply (show IsMinOn (z q.1) (Icc (-1 : ℝ) 1) t from ?_).isLocalMin (Icc_mem_nhds ht.1 ht.2)
    intro s h; change z q.1 t ≤ z q.1 s; rw [hvz]; exact hm (show (q.1,s) ∈ K from ⟨hq.1,h⟩)
  have H : (q.1,t) ∈ leftOpen data.x0 := hip
  have D (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 0) := ((jets e x he).1).sub (hc2.has_dx (x,t) hx)
  have h1 := hx.hasDerivAt_eq_zero (D _ hip)
  have h2 := ht'.hasDerivAt_eq_zero ((hasDerivAt_const t (w e q.1)).sub (hc2.has_dt _ H))
  have hp := hop _ H
  change 0 ≤ e*(dxx u q.1 t - dt u q.1 t) - 1*dx u q.1 t - e at hp
  have hid : e*wxx e q.1 - wx e q.1 = e/2 := by unfold wxx wx; field_simp; ring
  apply DiplomCounterexample.deriv2_nonneg_of_isLocalMin_local (g := fun x => wx e x - dx u x t) (g' := fun x => wxx e x - dxx u x t) hx
  · filter_upwards [Ioo_mem_nhds hip.1 hip.2] with x hx; exact D x hx
  · exact (jets e _ he).2.sub (hc2.has_dxx _ H)
  · change wx e q.1 - dx u q.1 t = 0 at h1
    change 0 - dt u q.1 t = 0 at h2
    by_contra! hn; nlinarith [mul_nonneg he.le hn]
end
end DiplomPhysical.RangeAudit
namespace DiplomPhysical.RangeAudit
theorem no_periodic_solution {e : ℝ} (he : 0 < e) (hs : e < 1/100) {u : ℝ → ℝ → ℝ} (h : PeriodicSolution data e u) : False :=
  exclude_lower he hs h.continuous h.range h.periodic h.parabolic_m (fun t => (h.boundary_m t).le) (fun q hq => (h.equation_m q hq).ge)
theorem no_barriers {e : ℝ} (he : 0 < e) (hs : e < 1/100) {u v : ℝ → ℝ → ℝ} (h : OrderedBarrierPair data e u v) : False := by
  have a := h.parabolic_lower
  apply exclude_lower he hs h.continuous_lower h.range_lower h.periodic_lower _ (fun t => (h.boundary_m t).1) h.operator_lower_m
  exact ⟨⟨a.continuous.mono Set.subset_union_left, fun q hq => a.has_dx q (Or.inl hq), a.continuous_dx.mono Set.subset_union_left⟩, fun q hq => a.has_dxx q (Or.inl hq), fun q hq => a.has_dt q (Or.inl hq), a.continuous_dxx.mono Set.subset_union_left, a.continuous_dt.mono Set.subset_union_left⟩
end DiplomPhysical.RangeAudit
