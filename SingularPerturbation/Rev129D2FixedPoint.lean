import SingularPerturbation.Rev129D2LiftData

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical
open scoped Topology Interval

noncomputable def picardSeq (P : EquationData) (bm bp hm hp : Field) (lam : ℝ) : ℕ → Field
  | 0 => fun _ _ => 0
  | n + 1 =>
      Plam lam (fun x t =>
        affineLiftRHS P bm bp hm hp lam x t -
          combinedSide P.x0 bm bp x t * picardSeq P bm bp hm hp lam n x t)

private lemma continuous_to_measBounded {f : Field} {M : ℝ} (hM : 0 ≤ M)
    (hcont : Continuous (Function.uncurry f)) (hbd : ∀ x t, |f x t| ≤ M) :
    MeasBounded f M where
  nonneg := hM
  meas := hcont.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  bound := fun p _ => hbd p.1 p.2

private lemma picard_regular {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Continuous (Function.uncurry (picardSeq P bm bp hm hp lam n)) ∧
    (∀ x t, picardSeq P bm bp hm hp lam n x (t + P.T) = picardSeq P bm bp hm hp lam n x t) ∧
    (∃ M ≥ 0, ∀ x t, |picardSeq P bm bp hm hp lam n x t| ≤ M) := by
  have hF := affineLiftRHS_measBounded hdata lam
  have hb := combinedSide_b_measBounded hdata
  have hF_per := affineLiftRHS_periodic hdata lam
  have hb_per := combinedSide_periodic_gen P hdata.geometry bm bp hdata.bm_periodic hdata.bp_periodic
  induction n with
  | zero =>
    refine ⟨continuous_const, fun _ _ => rfl, ⟨0, le_rfl, fun _ _ => by simp [picardSeq]⟩⟩
  | succ k ih =>
    rcases ih with ⟨hcont, hper, ⟨M, hM0, hbd⟩⟩
    let pk := picardSeq P bm bp hm hp lam k
    let gn : Field := fun x t =>
      affineLiftRHS P bm bp hm hp lam x t - combinedSide P.x0 bm bp x t * pk x t
    have hpk_mb : MeasBounded pk M := continuous_to_measBounded hM0 hcont hbd
    have hmul_mb : MeasBounded (fun x t => combinedSide P.x0 bm bp x t * pk x t) (Bdr * M) :=
      ⟨mul_nonneg hdata.Bdr_nonneg hM0, hb.meas.mul hpk_mb.meas, fun q hq => by
        rw [abs_mul]
        exact mul_le_mul (hb.bound q hq) (hbd q.1 q.2) (abs_nonneg _) hdata.Bdr_nonneg⟩
    have hgn_mb := hF.sub hmul_mb
    have hgn_per : ∀ q ∈ closedStrip, gn q.1 (q.2 + P.T) = gn q.1 q.2 := fun q _ => by
      dsimp [gn, pk]
      rw [hF_per q.1 q.2, hb_per q.1 q.2, hper q.1 q.2]
    refine ⟨Plam_continuous hlam hgn_mb, fun x t => ?_, ?_⟩
    · exact GderivXPot_periodic 1 gn hgn_per x t
    · refine ⟨(stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip + Bdr * M) / Real.sqrt lam,
        div_nonneg (add_nonneg hF.nonneg (mul_nonneg hdata.Bdr_nonneg hM0)) (Real.sqrt_pos.mpr hlam).le,
        fun x t => Plam_abs_le hlam hgn_mb x t⟩

private lemma picard_step_bound {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) (x t : ℝ) :
    |picardSeq P bm bp hm hp lam (n + 1) x t - picardSeq P bm bp hm hp lam n x t| ≤
      (stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip / Real.sqrt lam) *
        (Bdr / Real.sqrt lam) ^ n := by
  let S_F := stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip
  let q := Bdr / Real.sqrt lam
  have hF := affineLiftRHS_measBounded hdata lam
  have hb := combinedSide_b_measBounded hdata
  have hlp : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  induction n generalizing x t with
  | zero =>
    have heq : picardSeq P bm bp hm hp lam 1 x t = Plam lam (affineLiftRHS P bm bp hm hp lam) x t := by
      dsimp [picardSeq]
      congr 1; funext y s; ring
    have h0 : picardSeq P bm bp hm hp lam 0 x t = 0 := rfl
    rw [heq, h0, sub_zero, pow_zero, mul_one]
    exact Plam_abs_le hlam hF x t
  | succ k ih =>
    have hk_reg := picard_regular hdata hlam k
    have hk1_reg := picard_regular hdata hlam (k + 1)
    have hpk_mb := continuous_to_measBounded hk_reg.2.2.choose_spec.1 hk_reg.1
      hk_reg.2.2.choose_spec.2
    have hpk1_mb := continuous_to_measBounded hk1_reg.2.2.choose_spec.1 hk1_reg.1
      hk1_reg.2.2.choose_spec.2
    have hmul_k : MeasBounded (fun y s => combinedSide P.x0 bm bp y s *
        picardSeq P bm bp hm hp lam k y s) (Bdr * hk_reg.2.2.choose) :=
      ⟨mul_nonneg hdata.Bdr_nonneg hk_reg.2.2.choose_spec.1, hb.meas.mul hpk_mb.meas, fun p hp => by
        rw [abs_mul]
        exact mul_le_mul (hb.bound p hp) (hk_reg.2.2.choose_spec.2 p.1 p.2)
          (abs_nonneg _) hdata.Bdr_nonneg⟩
    have hmul_k1 : MeasBounded (fun y s => combinedSide P.x0 bm bp y s *
        picardSeq P bm bp hm hp lam (k + 1) y s) (Bdr * hk1_reg.2.2.choose) :=
      ⟨mul_nonneg hdata.Bdr_nonneg hk1_reg.2.2.choose_spec.1, hb.meas.mul hpk1_mb.meas, fun p_pt hp_pt => by
        rw [abs_mul]
        exact mul_le_mul (hb.bound p_pt hp_pt) (hk1_reg.2.2.choose_spec.2 p_pt.1 p_pt.2)
          (abs_nonneg _) hdata.Bdr_nonneg⟩
    have hsub := GderivXPot_sub 1 hlam le_rfl (hF.sub hmul_k1) (hF.sub hmul_k) x t
    have hdiff_mb : MeasBounded
        (fun y s => (affineLiftRHS P bm bp hm hp lam y s -
            combinedSide P.x0 bm bp y s * picardSeq P bm bp hm hp lam (k + 1) y s) -
          (affineLiftRHS P bm bp hm hp lam y s -
            combinedSide P.x0 bm bp y s * picardSeq P bm bp hm hp lam k y s))
        (Bdr * ((S_F / Real.sqrt lam) * q ^ k)) := by
      have hbd_nn : 0 ≤ Bdr * ((S_F / Real.sqrt lam) * q ^ k) :=
        mul_nonneg hdata.Bdr_nonneg (mul_nonneg (div_nonneg hF.nonneg hlp.le)
          (pow_nonneg (div_nonneg hdata.Bdr_nonneg hlp.le) k))
      refine ⟨hbd_nn, (hF.sub hmul_k1).meas.sub (hF.sub hmul_k).meas, fun p_pt hp_pt => ?_⟩
      have heq : (affineLiftRHS P bm bp hm hp lam p_pt.1 p_pt.2 -
          combinedSide P.x0 bm bp p_pt.1 p_pt.2 * picardSeq P bm bp hm hp lam (k + 1) p_pt.1 p_pt.2) -
          (affineLiftRHS P bm bp hm hp lam p_pt.1 p_pt.2 -
            combinedSide P.x0 bm bp p_pt.1 p_pt.2 * picardSeq P bm bp hm hp lam k p_pt.1 p_pt.2) =
          -(combinedSide P.x0 bm bp p_pt.1 p_pt.2 *
            (picardSeq P bm bp hm hp lam (k + 1) p_pt.1 p_pt.2 - picardSeq P bm bp hm hp lam k p_pt.1 p_pt.2)) := by
        ring
      rw [heq, abs_neg, abs_mul]
      exact mul_le_mul (hb.bound p_pt hp_pt) (ih p_pt.1 p_pt.2) (abs_nonneg _) hdata.Bdr_nonneg
    have hleft : picardSeq P bm bp hm hp lam (k + 2) x t -
        picardSeq P bm bp hm hp lam (k + 1) x t =
        GderivXPot 1 lam
          (fun y s => (affineLiftRHS P bm bp hm hp lam y s -
              combinedSide P.x0 bm bp y s * picardSeq P bm bp hm hp lam (k + 1) y s) -
            (affineLiftRHS P bm bp hm hp lam y s -
              combinedSide P.x0 bm bp y s * picardSeq P bm bp hm hp lam k y s)) x t := hsub.symm
    rw [hleft]
    have hbd := Plam_abs_le hlam hdiff_mb x t
    calc |Plam lam _ x t| ≤ (Bdr * ((S_F / Real.sqrt lam) * q ^ k)) / Real.sqrt lam := hbd
      _ = (S_F / Real.sqrt lam) * q ^ (k + 1) := by
          dsimp [q]; rw [pow_succ]; ring

private lemma sum_geom_le_inv_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : (∑ k ∈ Finset.range N, q ^ k) * (1 - q) = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hle1 : 1 - q ^ N ≤ 1 := sub_le_self 1 (pow_nonneg hq0 N)
  calc ∑ k ∈ Finset.range N, q ^ k = (1 - q ^ N) / (1 - q) := by
        rw [eq_div_iff h1q.ne', hsum]
    _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right hle1 h1q.le
    _ = (1 - q)⁻¹ := one_div (1 - q)

private lemma picard_uniform_norm_le {P : EquationData} {bm bp hm hp : Field} {Bdr : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) {lam : ℝ} (hlam : 0 < lam)
    (hle : 2 * Bdr ≤ Real.sqrt lam) (n : ℕ) (x t : ℝ) :
    |picardSeq P bm bp hm hp lam n x t| ≤
      stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip / (Real.sqrt lam - Bdr) := by
  let S_F := stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip
  let q := Bdr / Real.sqrt lam
  have hlp : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hq0 : 0 ≤ q := div_nonneg hdata.Bdr_nonneg hlp.le
  have hq_half : q ≤ 1 / 2 := (div_le_iff₀ hlp).mpr (by linarith)
  have hq1 : q < 1 := lt_of_le_of_lt hq_half (by norm_num)
  have hS_F : 0 ≤ S_F := (affineLiftRHS_measBounded hdata lam).nonneg
  have htel : picardSeq P bm bp hm hp lam n x t =
      ∑ k ∈ Finset.range n,
        (picardSeq P bm bp hm hp lam (k + 1) x t - picardSeq P bm bp hm hp lam k x t) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
  rw [htel]
  calc |∑ k ∈ Finset.range n,
        (picardSeq P bm bp hm hp lam (k + 1) x t - picardSeq P bm bp hm hp lam k x t)|
      ≤ ∑ k ∈ Finset.range n,
          |picardSeq P bm bp hm hp lam (k + 1) x t - picardSeq P bm bp hm hp lam k x t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, (S_F / Real.sqrt lam) * q ^ k := by
        refine Finset.sum_le_sum fun k _ => picard_step_bound hdata hlam k x t
    _ = (S_F / Real.sqrt lam) * ∑ k ∈ Finset.range n, q ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (S_F / Real.sqrt lam) * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_geom_le_inv_sub hq0 hq1 n) (div_nonneg hS_F hlp.le)
    _ = S_F / (Real.sqrt lam - Bdr) := by
        have hsub_pos : 0 < Real.sqrt lam - Bdr := by linarith
        dsimp [q]
        field_simp [hlp.ne', hsub_pos.ne']

structure FixedPointData (P : EquationData) (bm bp hm hp : Field) (Bdr lam : ℝ) : Type where
  p : Field
  g_eff : Field
  z : Field
  u : Field
  g_eff_eq : ∀ x t, g_eff x t =
    affineLiftRHS P bm bp hm hp lam x t - combinedSide P.x0 bm bp x t * p x t
  z_eq : ∀ x t, z x t = Rlam lam g_eff x t
  u_eq : ∀ x t, u x t = affineLift P x t + z x t
  p_continuous : Continuous (Function.uncurry p)
  p_periodic : ∀ x t, p x (t + P.T) = p x t
  p_bound : ∀ x t, |p x t| ≤
    stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip / (Real.sqrt lam - Bdr)
  p_fixed : ∀ x t, p x t = Plam lam g_eff x t
  g_eff_meas : MeasBounded g_eff
    (stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip +
      Bdr * (stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip / (Real.sqrt lam - Bdr)))
  g_eff_periodic : ∀ x t, g_eff x (t + P.T) = g_eff x t
  u_continuous : ContinuousOn (fun q : ℝ × ℝ => u q.1 q.2) closedStrip
  u_periodic : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t, u x (t + P.T) = u x t
  u_spatial : SpatialC1On u openStrip
  u_dx : ∀ x t, dx u x t = affineLiftDx P x t + p x t
  u_boundary_m : ∀ t, u (-1) t = P.um t
  u_boundary_p : ∀ t, u 1 t = P.up t
  grad_est : GradEstimate P bm bp hm hp Bdr lam u

lemma fixedPointData_local_holder {P : EquationData} {bm bp hm hp : Field} {Bdr lam : ℝ}
    (hdata : LinData P bm bp hm hp Bdr) (hlam : 0 < lam)
    (hfp : FixedPointData P bm bp hm hp Bdr lam) :
    ∃ η ∈ Ioo (0 : ℝ) 1,
      ∀ a₁ a₂ t₁ t₂ : ℝ, a₁ ≤ a₂ → t₁ ≤ t₂ →
        (Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ leftOpen P.x0 ∨ Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ rightOpen P.x0) →
        ParabolicHolderOn hfp.g_eff η (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
  obtain ⟨η₀, hη₀, hF_h⟩ := affineLiftRHS_holderOn_rect hdata lam
  obtain ⟨η₁, hη₁, hloc⟩ := hdata.local_holder
  let η : ℝ := min (min η₀ η₁) (1 / 3 : ℝ)
  have hη_pos : 0 < η := lt_min (lt_min hη₀.1 hη₁.1) (by norm_num)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨η, ⟨hη_pos, hη_lt1⟩, fun a₁ a₂ t₁ t₂ ha ht hside => ?_⟩
  let K := Icc a₁ a₂ ×ˢ Icc t₁ t₂
  have hdiam := rect_parabolic_diam ha ht
  have hF_K : ParabolicHolderOn (affineLiftRHS P bm bp hm hp lam) η K :=
    (hF_h a₁ a₂ t₁ t₂ ha ht hside).mono_exp hη_pos
      (le_trans (min_le_left _ _) (min_le_left _ _)) hdiam
  have hPlam_K : ParabolicHolderOn (Plam lam hfp.g_eff) η K := by
    have hK_strip : K ⊆ closedStrip := fun q hq => by
      rcases hside with hL | hR
      · have hL' := hL hq
        exact ⟨⟨hL'.1.le, hL'.2.le.trans (hdata.geometry.interface_inside q.2).2.le⟩, mem_univ _⟩
      · have hR' := hR hq
        exact ⟨⟨(hdata.geometry.interface_inside q.2).1.le.trans hR'.1.le, hR'.2.le⟩, mem_univ _⟩
    exact ((Plam_parabolicHolder hlam hfp.g_eff_meas).subset hK_strip).mono_exp
      hη_pos (min_le_right _ _) hdiam
  have hp_K : ParabolicHolderOn hfp.p η K :=
    hPlam_K.congr (fun q _ => (hfp.p_fixed q.1 q.2).symm)
  have hb_K : ParabolicHolderOn (combinedSide P.x0 bm bp) η K ∧
      ∀ q ∈ K, |combinedSide P.x0 bm bp q.1 q.2| ≤ Bdr := by
    rcases hside with hL | hR
    · obtain ⟨hbm, _⟩ := (hloc a₁ a₂ t₁ t₂ ha ht).1 hL
      refine ⟨(hbm.congr fun q hq => (combinedSide_eq_left (hL hq)).symm).mono_exp
        hη_pos (le_trans (min_le_left _ _) (min_le_right _ _)) hdiam, fun q hq => ?_⟩
      rw [combinedSide_eq_left (hL hq)]
      exact hdata.bm_bound q (hL hq)
    · obtain ⟨hbp, _⟩ := (hloc a₁ a₂ t₁ t₂ ha ht).2 hR
      refine ⟨(hbp.congr fun q hq => (combinedSide_eq_right (hR hq)).symm).mono_exp
        hη_pos (le_trans (min_le_left _ _) (min_le_right _ _)) hdiam, fun q hq => ?_⟩
      rw [combinedSide_eq_right (hR hq)]
      exact hdata.bp_bound q (hR hq)
  let Mp := stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip / (Real.sqrt lam - Bdr)
  have hMp0 : 0 ≤ Mp := by
    have hS := (affineLiftRHS_measBounded hdata.toLinMeasData lam).nonneg
    have hMp_pos : 0 ≤ stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip / (Real.sqrt lam - Bdr) := by
      rcases le_or_gt (Real.sqrt lam) Bdr with h | h
      · have : |hfp.p 0 0| ≤ Mp := hfp.p_bound 0 0
        exact (abs_nonneg _).trans this
      · exact div_nonneg hS (sub_pos.mpr h).le
    exact hMp_pos
  exact (hF_K.sub (hb_K.1.mul hp_K hb_K.2 (fun q _ => hfp.p_bound q.1 q.2)
    hdata.Bdr_nonneg hMp0)).congr (fun q _ => (hfp.g_eff_eq q.1 q.2).symm)

noncomputable def solve_fixedPoint {P : EquationData} {bm bp hm hp : Field} {Bdr lam : ℝ}
    (hdata : LinMeasData P bm bp hm hp Bdr) (hlam : 0 < lam)
    (hle : 2 * Bdr ≤ Real.sqrt lam) :
    FixedPointData P bm bp hm hp Bdr lam := by
  let S_F := stripSupNorm (affineLiftRHS P bm bp hm hp lam) closedStrip
  let q := Bdr / Real.sqrt lam
  have hlp : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hq0 : 0 ≤ q := div_nonneg hdata.Bdr_nonneg hlp.le
  have hq_half : q ≤ 1 / 2 := (div_le_iff₀ hlp).mpr (by linarith)
  have hF := affineLiftRHS_measBounded hdata lam
  have hb := combinedSide_b_measBounded hdata
  have hS_F : 0 ≤ S_F := hF.nonneg
  have hsub_pos : 0 < Real.sqrt lam - Bdr := by linarith
  have hcauchy : ∀ x t : ℝ, CauchySeq (fun n => picardSeq P bm bp hm hp lam n x t) := by
    intro x t
    refine cauchySeq_of_le_geometric (1 / 2) (S_F / Real.sqrt lam) (by norm_num) fun n => ?_
    rw [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm]
    have hstep := picard_step_bound hdata hlam n x t
    have hpow : q ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hq0 hq_half n
    exact hstep.trans (mul_le_mul_of_nonneg_left hpow (div_nonneg hS_F hlp.le))
  let p_lim : Field := fun x t => limUnder atTop (fun n => picardSeq P bm bp hm hp lam n x t)
  have htend : ∀ x t : ℝ, Tendsto (fun n => picardSeq P bm bp hm hp lam n x t) atTop (𝓝 (p_lim x t)) :=
    fun x t => by
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy x t)
      have heq : p_lim x t = l := hl.limUnder_eq
      rw [heq]
      exact hl
  have htend_err : ∀ (n : ℕ) (x t : ℝ),
      |picardSeq P bm bp hm hp lam n x t - p_lim x t| ≤
        2 * (S_F / Real.sqrt lam) * (1 / 2 : ℝ) ^ n := fun n x t => by
    have hfin : ∀ d : ℕ, |picardSeq P bm bp hm hp lam (n + d) x t -
        picardSeq P bm bp hm hp lam n x t| ≤
        2 * (S_F / Real.sqrt lam) * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + d)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := picard_step_bound hdata hlam (n + d) x t
        have hpow : q ^ (n + d) ≤ (1 / 2 : ℝ) ^ (n + d) := pow_le_pow_left₀ hq0 hq_half (n + d)
        have hstep2 : |picardSeq P bm bp hm hp lam (n + d + 1) x t -
            picardSeq P bm bp hm hp lam (n + d) x t| ≤
            (S_F / Real.sqrt lam) * (1 / 2 : ℝ) ^ (n + d) :=
          hstep.trans (mul_le_mul_of_nonneg_left hpow (div_nonneg hS_F hlp.le))
        have htri := abs_add_le
          (picardSeq P bm bp hm hp lam (n + d + 1) x t - picardSeq P bm bp hm hp lam (n + d) x t)
          (picardSeq P bm bp hm hp lam (n + d) x t - picardSeq P bm bp hm hp lam n x t)
        have heq_sub : (picardSeq P bm bp hm hp lam (n + d + 1) x t -
            picardSeq P bm bp hm hp lam (n + d) x t) +
            (picardSeq P bm bp hm hp lam (n + d) x t - picardSeq P bm bp hm hp lam n x t) =
            picardSeq P bm bp hm hp lam (n + (d + 1)) x t -
              picardSeq P bm bp hm hp lam n x t := by ring
        rw [heq_sub] at htri
        have hgeom_eq : 2 * (S_F / Real.sqrt lam) * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + (d + 1))) =
            (S_F / Real.sqrt lam) * (1 / 2 : ℝ) ^ (n + d) +
              2 * (S_F / Real.sqrt lam) * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + d)) := by
          rw [show n + (d + 1) = (n + d) + 1 by omega, pow_succ]
          ring
        rw [hgeom_eq]
        exact htri.trans (add_le_add hstep2 ih)
    have hfin_le : ∀ d : ℕ, |picardSeq P bm bp hm hp lam (n + d) x t -
        picardSeq P bm bp hm hp lam n x t| ≤ 2 * (S_F / Real.sqrt lam) * (1 / 2 : ℝ) ^ n := fun d =>
      (hfin d).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg (by norm_num) _))
        (mul_nonneg (by norm_num) (div_nonneg hS_F hlp.le)))
    have hlim : Tendsto (fun d => |picardSeq P bm bp hm hp lam (n + d) x t -
        picardSeq P bm bp hm hp lam n x t|) atTop
        (𝓝 |p_lim x t - picardSeq P bm bp hm hp lam n x t|) := by
      convert (((htend x t).comp (tendsto_add_atTop_nat n)).sub_const
        (picardSeq P bm bp hm hp lam n x t)).abs using 2 with d
      rw [Function.comp_apply, Nat.add_comm d n]
    rw [abs_sub_comm]
    exact le_of_tendsto hlim (Eventually.of_forall hfin_le)
  have hp_cont : Continuous (Function.uncurry p_lim) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let E : ℝ := 2 * (S_F / Real.sqrt lam)
    have hE0 : 0 ≤ E := by positivity
    obtain ⟨N, hN⟩ : ∃ N : ℕ, E * (1 / 2 : ℝ) ^ N < ε / 3 := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul E
      rw [mul_zero] at ht
      exact (ht.eventually (gt_mem_nhds (by positivity))).exists
    have hN_cont := ((picard_regular hdata hlam N).1.continuousAt (x := p₀))
    rw [Metric.continuousAt_iff] at hN_cont
    obtain ⟨δ, hδ, hδ_ball⟩ := hN_cont (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun {q₀} hq₀ => ?_⟩
    rw [Real.dist_eq]
    have e1 := htend_err N q₀.1 q₀.2
    have e2 := htend_err N p₀.1 p₀.2
    have e3 : |picardSeq P bm bp hm hp lam N q₀.1 q₀.2 -
        picardSeq P bm bp hm hp lam N p₀.1 p₀.2| < ε / 3 := by
      simpa [Function.uncurry, Real.dist_eq] using hδ_ball hq₀
    calc |p_lim q₀.1 q₀.2 - p_lim p₀.1 p₀.2|
        ≤ |p_lim q₀.1 q₀.2 - picardSeq P bm bp hm hp lam N q₀.1 q₀.2| +
          |picardSeq P bm bp hm hp lam N q₀.1 q₀.2 - picardSeq P bm bp hm hp lam N p₀.1 p₀.2| +
          |picardSeq P bm bp hm hp lam N p₀.1 p₀.2 - p_lim p₀.1 p₀.2| := by
          have t1 := abs_sub_le (p_lim q₀.1 q₀.2) (picardSeq P bm bp hm hp lam N q₀.1 q₀.2)
            (p_lim p₀.1 p₀.2)
          have t2 := abs_sub_le (picardSeq P bm bp hm hp lam N q₀.1 q₀.2)
            (picardSeq P bm bp hm hp lam N p₀.1 p₀.2) (p_lim p₀.1 p₀.2)
          linarith
      _ < E * (1 / 2 : ℝ) ^ N + ε / 3 + E * (1 / 2 : ℝ) ^ N := by
          rw [abs_sub_comm (p_lim q₀.1 q₀.2)]
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hp_per : ∀ x t, p_lim x (t + P.T) = p_lim x t := fun x t => by
    have h1 := htend x (t + P.T)
    have h2 : Tendsto (fun n => picardSeq P bm bp hm hp lam n x (t + P.T)) atTop (𝓝 (p_lim x t)) := by
      convert htend x t using 2 with n
      exact (picard_regular hdata hlam n).2.1 x t
    exact tendsto_nhds_unique h1 h2
  have hp_bd : ∀ x t, |p_lim x t| ≤ S_F / (Real.sqrt lam - Bdr) := fun x t => by
    refine le_of_tendsto (htend x t).abs ?_
    exact Eventually.of_forall fun n => picard_uniform_norm_le hdata hlam hle n x t
  let Mp := S_F / (Real.sqrt lam - Bdr)
  have hMp0 : 0 ≤ Mp := div_nonneg hS_F hsub_pos.le
  have hp_mb : MeasBounded p_lim Mp := continuous_to_measBounded hMp0 hp_cont hp_bd
  let g_eff : Field := fun x t =>
    affineLiftRHS P bm bp hm hp lam x t - combinedSide P.x0 bm bp x t * p_lim x t
  have hg_eff_mb : MeasBounded g_eff (S_F + Bdr * Mp) :=
    ⟨add_nonneg hS_F (mul_nonneg hdata.Bdr_nonneg hMp0), hF.meas.sub (hb.meas.mul hp_mb.meas),
      fun p_pt hp_pt => by
      dsimp [g_eff]
      have h1 := hF.bound p_pt hp_pt
      have h2 : |combinedSide P.x0 bm bp p_pt.1 p_pt.2 * p_lim p_pt.1 p_pt.2| ≤ Bdr * Mp := by
        rw [abs_mul]
        exact mul_le_mul (hb.bound p_pt hp_pt) (hp_bd p_pt.1 p_pt.2) (abs_nonneg _) hdata.Bdr_nonneg
      exact (abs_sub _ _).trans (add_le_add h1 h2)⟩
  have hg_eff_per : ∀ x t, g_eff x (t + P.T) = g_eff x t := fun x t => by
    dsimp [g_eff]
    rw [affineLiftRHS_periodic hdata lam x t,
      combinedSide_periodic_gen P hdata.geometry bm bp hdata.bm_periodic hdata.bp_periodic x t,
      hp_per x t]
  have hp_fixed : ∀ x t, p_lim x t = Plam lam g_eff x t := fun x t => by
    have ht_succ : Tendsto (fun n => picardSeq P bm bp hm hp lam (n + 1) x t) atTop (𝓝 (p_lim x t)) :=
      (htend x t).comp (tendsto_add_atTop_nat 1)
    have ht_plam : Tendsto (fun n => picardSeq P bm bp hm hp lam (n + 1) x t) atTop
        (𝓝 (Plam lam g_eff x t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let E : ℝ := 2 * (S_F / Real.sqrt lam)
      obtain ⟨N, hN⟩ : ∃ N : ℕ, q * (E * (1 / 2 : ℝ) ^ N) < ε := by
        have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul E).const_mul q
        rw [mul_zero, mul_zero] at ht
        exact (ht.eventually (gt_mem_nhds hε)).exists
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hn_reg := picard_regular hdata hlam n
      have hpn_mb := continuous_to_measBounded hn_reg.2.2.choose_spec.1 hn_reg.1
        hn_reg.2.2.choose_spec.2
      have hmul_n : MeasBounded (fun y s => combinedSide P.x0 bm bp y s *
          picardSeq P bm bp hm hp lam n y s) (Bdr * hn_reg.2.2.choose) :=
        ⟨mul_nonneg hdata.Bdr_nonneg hn_reg.2.2.choose_spec.1, hb.meas.mul hpn_mb.meas, fun p_pt hp_pt => by
          rw [abs_mul]
          exact mul_le_mul (hb.bound p_pt hp_pt) (hn_reg.2.2.choose_spec.2 p_pt.1 p_pt.2)
            (abs_nonneg _) hdata.Bdr_nonneg⟩
      have hsub := GderivXPot_sub 1 hlam le_rfl (hF.sub hmul_n) hg_eff_mb x t
      have hdiff_mb : MeasBounded
          (fun y s => (affineLiftRHS P bm bp hm hp lam y s -
              combinedSide P.x0 bm bp y s * picardSeq P bm bp hm hp lam n y s) - g_eff y s)
          (Bdr * (E * (1 / 2 : ℝ) ^ n)) := by
        have hnn_diff : 0 ≤ Bdr * (E * (1 / 2 : ℝ) ^ n) :=
          mul_nonneg hdata.Bdr_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hS_F hlp.le))
            (pow_nonneg (by norm_num) n))
        refine ⟨hnn_diff, (hF.sub hmul_n).meas.sub hg_eff_mb.meas, fun p_pt hp_pt => ?_⟩
        have heq : (affineLiftRHS P bm bp hm hp lam p_pt.1 p_pt.2 -
            combinedSide P.x0 bm bp p_pt.1 p_pt.2 * picardSeq P bm bp hm hp lam n p_pt.1 p_pt.2) -
            g_eff p_pt.1 p_pt.2 =
            combinedSide P.x0 bm bp p_pt.1 p_pt.2 *
              (p_lim p_pt.1 p_pt.2 - picardSeq P bm bp hm hp lam n p_pt.1 p_pt.2) := by
          dsimp [g_eff]; ring
        rw [heq, abs_mul, abs_sub_comm (p_lim p_pt.1 p_pt.2)]
        exact mul_le_mul (hb.bound p_pt hp_pt) (htend_err n p_pt.1 p_pt.2) (abs_nonneg _) hdata.Bdr_nonneg
      have hleft : picardSeq P bm bp hm hp lam (n + 1) x t - Plam lam g_eff x t =
          Plam lam (fun y s => (affineLiftRHS P bm bp hm hp lam y s -
              combinedSide P.x0 bm bp y s * picardSeq P bm bp hm hp lam n y s) - g_eff y s) x t :=
        hsub.symm
      rw [hleft]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      calc |Plam lam _ x t| ≤ (Bdr * (E * (1 / 2 : ℝ) ^ n)) / Real.sqrt lam :=
            Plam_abs_le hlam hdiff_mb x t
        _ = q * (E * (1 / 2 : ℝ) ^ n) := by dsimp [q]; ring
        _ ≤ q * (E * (1 / 2 : ℝ) ^ N) := by gcongr
        _ < ε := hN
    exact tendsto_nhds_unique ht_succ ht_plam
  let z := Rlam lam g_eff
  let u : Field := fun x t => affineLift P x t + z x t
  have hu_cont_all : Continuous (Function.uncurry u) :=
    (affineLift_continuous hdata).add (Rlam_continuous hlam hg_eff_mb)
  have hu_has_dx : ∀ x t, HasDerivAt (fun y => u y t) (affineLiftDx P x t + p_lim x t) x := by
    intro x t
    have h1 := affineLift_hasDerivAt_x P x t
    have h2 := Rlam_hasDerivAt_x hlam hg_eff_mb x t
    rw [← hp_fixed x t] at h2
    exact h1.add h2
  have hu_dx : ∀ x t, dx u x t = affineLiftDx P x t + p_lim x t := fun x t =>
    (hu_has_dx x t).deriv
  have hu_sp : SpatialC1On u openStrip :=
    { continuous := hu_cont_all.continuousOn
      has_dx := fun q _ => (hu_has_dx q.1 q.2).congr_deriv (hu_dx q.1 q.2).symm
      continuous_dx := by
        have hcont_sum : Continuous (Function.uncurry fun x t => affineLiftDx P x t + p_lim x t) :=
          (affineLiftDx_continuous hdata).add hp_cont
        exact hcont_sum.continuousOn.congr fun q _ => hu_dx q.1 q.2 }
  have hgrad_est : GradEstimate P bm bp hm hp Bdr lam u := by
    have hclosed_ne : (closedStrip : Set (ℝ × ℝ)).Nonempty :=
      ⟨(0, 0), ⟨by norm_num, by norm_num⟩, mem_univ _⟩
    have hopen_ne : (openStrip : Set (ℝ × ℝ)).Nonempty :=
      ⟨(0, 0), ⟨by norm_num, by norm_num⟩, mem_univ _⟩
    have hge0 : 0 ≤ stripSupNorm (affineLiftDx P) closedStrip + S_F / (Real.sqrt lam - Bdr) :=
      add_nonneg (stripSupNorm_nonneg hclosed_ne) (div_nonneg hS_F hsub_pos.le)
    refine stripSupNorm_le hopen_ne hge0 fun p_pt hp_open => ?_
    rw [hu_dx p_pt.1 p_pt.2]
    have hp_closed : p_pt ∈ closedStrip := ⟨⟨hp_open.1.1.le, hp_open.1.2.le⟩, mem_univ _⟩
    obtain ⟨_, ⟨Mdx, _, hMdx⟩, _⟩ := affineLift_bounded_strip hdata
    have h1 : |affineLiftDx P p_pt.1 p_pt.2| ≤ stripSupNorm (affineLiftDx P) closedStrip :=
      abs_le_stripSupNorm hMdx hp_closed
    exact (abs_add_le _ _).trans (add_le_add h1 (hp_bd p_pt.1 p_pt.2))
  refine ⟨p_lim, g_eff, z, u, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hp_cont,
    hp_per, hp_bd, hp_fixed, hg_eff_mb, hg_eff_per, hu_cont_all.continuousOn, ?_, hu_sp,
    hu_dx, ?_, ?_, hgrad_est⟩
  · intro x _ t
    dsimp [u, z]
    rw [affineLift_periodic hdata x t]
    have hg_per' : ∀ q ∈ closedStrip, g_eff q.1 (q.2 + P.T) = g_eff q.1 q.2 :=
      fun q _ => hg_eff_per q.1 q.2
    have hz_per := GderivXPot_periodic 0 (lam := lam) g_eff hg_per' x t
    rw [Rlam_eq_GderivXPot_zero lam, hz_per, ← Rlam_eq_GderivXPot_zero lam]
  · intro t
    dsimp [u, z]
    rw [affineLift_boundary_m P t, Rlam_boundary_left hlam, add_zero]
  · intro t
    dsimp [u, z]
    rw [affineLift_boundary_p P t, Rlam_boundary_right hlam, add_zero]

end Rev129PeriodicTransmission
