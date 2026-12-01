import SingularPerturbation.Rev129D3Moduli

set_option autoImplicit false

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical DiplomPhysical.Pullback.FirstJet
  DiplomPhysical.Pullback.RegularData Rev126ReviewPlanD4
open scoped Topology Interval ContDiff Classical

private lemma d3_side_box_holder {P : EquationData} {E ε : ℝ} (hs : SideSmoothInputs P E ε)
    {D_closed : Set (ℝ × ℝ)} {A : DiplomPhysical.Pullback.FirstJet.Coeff}
    (hA_c1 : ContDiffOn ℝ 1 (full A) (box P.stateLo P.stateHi E D_closed))
    (L_u : ℝ) (hLu0 : 0 ≤ L_u)
    (hA_lip : ∀ u₁ u₂ p, p ∈ D_closed → u₁ ∈ Icc P.stateLo P.stateHi → u₂ ∈ Icc P.stateLo P.stateHi →
      |A u₁ p.1 p.2 ε / ε - A u₂ p.1 p.2 ε / ε| ≤ L_u * |u₁ - u₂|)
    {v : Field} (hv : D3Admissible P v)
    {a₁ a₂ t₁ t₂ : ℝ} (_ha : a₁ ≤ a₂) (_ht : t₁ ≤ t₂)
    (hB_closed : Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ D_closed)
    (hB_strip : Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ closedStrip)
    (hv_hol : ParabolicHolderOn v (1 / 2) (Icc a₁ a₂ ×ˢ Icc t₁ t₂)) :
    ParabolicHolderOn (fun x t => A (v x t) x t ε / ε) (1 / 2) (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
  let B := Icc a₁ a₂ ×ˢ Icc t₁ t₂
  let K : Set BoxPoint := (Icc P.stateLo P.stateHi ×ˢ B) ×ˢ {ε}
  have hK_cpt : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_singleton
  have hK_sub : K ⊆ box P.stateLo P.stateHi E D_closed := fun z hz =>
    ⟨⟨hz.1.1, hB_closed hz.1.2⟩, by rw [mem_singleton_iff.mp hz.2]; exact ⟨hs.eps_pos.le, hs.eps_le⟩⟩
  obtain ⟨L_seg, hL_seg0, h_seg⟩ := contDiffOn_segment_lipschitz hK_cpt hK_sub hA_c1
  obtain ⟨L_v, hLv0, hv_lip⟩ := hv_hol
  let D_B := (a₂ - a₁) + Real.sqrt (t₂ - t₁)
  let C_x := (L_seg / ε) * max 1 (Real.sqrt (t₂ - t₁)) * Real.sqrt (max D_B 1)
  have hCx0 : 0 ≤ C_x := mul_nonneg (mul_nonneg (div_nonneg hL_seg0 hs.eps_pos.le)
    (le_max_of_le_left zero_le_one)) (Real.sqrt_nonneg _)
  refine ⟨L_u * L_v + C_x, add_nonneg (mul_nonneg hLu0 hLv0) hCx0, fun p hp q hq => ?_⟩
  have hstep1 : |A (v p.1 p.2) q.1 q.2 ε / ε - A (v q.1 q.2) q.1 q.2 ε / ε| ≤
      L_u * L_v * (parabolicDist p q) ^ (1 / 2 : ℝ) := by
    have h1 := hA_lip (v p.1 p.2) (v q.1 q.2) q (hB_closed hq)
      (hv.range p (hB_strip hp)) (hv.range q (hB_strip hq))
    exact h1.trans (by
      calc L_u * |v p.1 p.2 - v q.1 q.2| ≤ L_u * (L_v * (parabolicDist p q) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hv_lip p hp q hq) hLu0
        _ = L_u * L_v * (parabolicDist p q) ^ (1 / 2 : ℝ) := by ring)
  have hstep2 : |A (v p.1 p.2) p.1 p.2 ε / ε - A (v p.1 p.2) q.1 q.2 ε / ε| ≤
      C_x * (parabolicDist p q) ^ (1 / 2 : ℝ) := by
    let γ : ℝ → BoxPoint := fun τ => ((v p.1 p.2, ((1 - τ) * q.1 + τ * p.1, (1 - τ) * q.2 + τ * p.2)), ε)
    let w : BoxPoint := ((0, (p.1 - q.1, p.2 - q.2)), 0)
    have hγK : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ K := fun τ hτ => by
      have hx1 : (1 - τ) * q.1 + τ * p.1 ∈ Icc a₁ a₂ := ⟨by nlinarith [hq.1.1, hp.1.1, hτ.1, hτ.2],
        by nlinarith [hq.1.2, hp.1.2, hτ.1, hτ.2]⟩
      have hx2 : (1 - τ) * q.2 + τ * p.2 ∈ Icc t₁ t₂ := ⟨by nlinarith [hq.2.1, hp.2.1, hτ.1, hτ.2],
        by nlinarith [hq.2.2, hp.2.2, hτ.1, hτ.2]⟩
      exact ⟨⟨hv.range p (hB_strip hp), ⟨hx1, hx2⟩⟩, mem_singleton _⟩
    have hγd : ∀ τ, HasDerivAt γ w τ := fun τ => by
      have hd1 : HasDerivAt (fun s => (1 - s) * q.1 + s * p.1) (p.1 - q.1) τ := by
        have := (((hasDerivAt_const τ 1).sub (hasDerivAt_id τ)).mul_const q.1).add
          ((hasDerivAt_id τ).mul_const p.1)
        exact this.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s => (1 - s) * q.2 + s * p.2) (p.2 - q.2) τ := by
        have := (((hasDerivAt_const τ 1).sub (hasDerivAt_id τ)).mul_const q.2).add
          ((hasDerivAt_id τ).mul_const p.2)
        exact this.congr_deriv (by ring)
      exact ((hasDerivAt_const τ (v p.1 p.2)).prodMk (hd1.prodMk hd2)).prodMk (hasDerivAt_const τ ε)
    have hseg := h_seg γ w 0 1 zero_le_one hγK hγd
    have hγ0 : γ 0 = ((v p.1 p.2, q), ε) := by simp [γ]
    have hγ1 : γ 1 = ((v p.1 p.2, p), ε) := by simp [γ]
    rw [hγ1, hγ0, sub_zero, mul_one] at hseg
    have hdiv : |A (v p.1 p.2) p.1 p.2 ε / ε - A (v p.1 p.2) q.1 q.2 ε / ε| ≤
        (L_seg / ε) * ‖w‖ := by
      rw [← sub_div, abs_div, abs_of_pos hs.eps_pos]
      exact (div_le_div_of_nonneg_right hseg hs.eps_pos.le).trans_eq (by ring)
    have hw_le : ‖w‖ ≤ max 1 (Real.sqrt (t₂ - t₁)) * parabolicDist p q := by
      have hnw : ‖w‖ = max |p.1 - q.1| |p.2 - q.2| := by
        change max (max ‖(0 : ℝ)‖ (max ‖p.1 - q.1‖ ‖p.2 - q.2‖)) ‖(0 : ℝ)‖ = _
        simp [Real.norm_eq_abs]
      rw [hnw]
      have h1 : |p.1 - q.1| ≤ max 1 (Real.sqrt (t₂ - t₁)) * parabolicDist p q := by
        have hpd : |p.1 - q.1| ≤ parabolicDist p q :=
          le_add_of_nonneg_right (Real.sqrt_nonneg |p.2 - q.2|)
        calc |p.1 - q.1| ≤ 1 * parabolicDist p q := by simpa using hpd
          _ ≤ max 1 (Real.sqrt (t₂ - t₁)) * parabolicDist p q :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      have h2 : |p.2 - q.2| ≤ max 1 (Real.sqrt (t₂ - t₁)) * parabolicDist p q := by
        have hlen : |p.2 - q.2| ≤ t₂ - t₁ := abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
        have hs' : Real.sqrt |p.2 - q.2| ≤ Real.sqrt (t₂ - t₁) := Real.sqrt_le_sqrt hlen
        have hsq : |p.2 - q.2| ≤ Real.sqrt (t₂ - t₁) * Real.sqrt |p.2 - q.2| := by
          conv_lhs => rw [← Real.mul_self_sqrt (abs_nonneg (p.2 - q.2))]
          exact mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg _)
        exact hsq.trans (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (abs_nonneg _))
          (Real.sqrt_nonneg _) (by positivity))
      exact max_le h1 h2
    have hpd_rpow : parabolicDist p q ≤ Real.sqrt (max D_B 1) * (parabolicDist p q) ^ (1 / 2 : ℝ) := by
      have hpd_le_DB : parabolicDist p q ≤ max D_B 1 := by
        have hx : |p.1 - q.1| ≤ a₂ - a₁ := abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
        have ht' : Real.sqrt |p.2 - q.2| ≤ Real.sqrt (t₂ - t₁) :=
          Real.sqrt_le_sqrt (abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩)
        exact (add_le_add hx ht').trans (le_max_left _ _)
      have hpd_nn : 0 ≤ parabolicDist p q := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have hsqrt_le : Real.sqrt (parabolicDist p q) ≤ Real.sqrt (max D_B 1) := Real.sqrt_le_sqrt hpd_le_DB
      conv_lhs => rw [← Real.mul_self_sqrt hpd_nn]
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
    calc |A (v p.1 p.2) p.1 p.2 ε / ε - A (v p.1 p.2) q.1 q.2 ε / ε|
        ≤ (L_seg / ε) * ‖w‖ := hdiv
      _ ≤ (L_seg / ε) * (max 1 (Real.sqrt (t₂ - t₁)) * parabolicDist p q) :=
          mul_le_mul_of_nonneg_left hw_le (div_nonneg hL_seg0 hs.eps_pos.le)
      _ ≤ (L_seg / ε) * (max 1 (Real.sqrt (t₂ - t₁)) *
            (Real.sqrt (max D_B 1) * (parabolicDist p q) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpd_rpow (by positivity))
            (div_nonneg hL_seg0 hs.eps_pos.le)
      _ = C_x * (parabolicDist p q) ^ (1 / 2 : ℝ) := by dsimp [C_x]; ring
  calc |A (v p.1 p.2) p.1 p.2 ε / ε - A (v q.1 q.2) q.1 q.2 ε / ε|
      ≤ |A (v p.1 p.2) p.1 p.2 ε / ε - A (v p.1 p.2) q.1 q.2 ε / ε| +
        |A (v p.1 p.2) q.1 q.2 ε / ε - A (v q.1 q.2) q.1 q.2 ε / ε| := by
        have := abs_add_le (A (v p.1 p.2) p.1 p.2 ε / ε - A (v p.1 p.2) q.1 q.2 ε / ε)
          (A (v p.1 p.2) q.1 q.2 ε / ε - A (v q.1 q.2) q.1 q.2 ε / ε)
        simpa [sub_add_sub_cancel] using this
    _ ≤ (L_u * L_v + C_x) * (parabolicDist p q) ^ (1 / 2 : ℝ) := by linarith

theorem d3_linData {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v : Field} (hv : D3Admissible P v) (hv_loc : D3LocalHolder P v) :
    LinData P (d3Bm P ε v) (d3Bp P ε v) (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) c.bounds.M where
  toLinMeasData := d3_linMeasData hs c hv
  local_holder := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun a₁ a₂ t₁ t₂ ha ht => ?_⟩
    have mk_H : ∀ {g : Field}, ParabolicHolderOn v (1 / 2) (Icc a₁ a₂ ×ˢ Icc t₁ t₂) →
        ParabolicHolderOn g (1 / 2) (Icc a₁ a₂ ×ˢ Icc t₁ t₂) →
        ParabolicHolderOn (fun x t => c.lam * v x t - g x t) (1 / 2) (Icc a₁ a₂ ×ˢ Icc t₁ t₂) := by
      rintro g ⟨Lv, hLv, hvl⟩ ⟨Lg, hLg, hgl⟩
      refine ⟨c.lam * Lv + Lg, add_nonneg (mul_nonneg c.lam_pos.le hLv) hLg, fun p hp q hq => ?_⟩
      have heq : (c.lam * v p.1 p.2 - g p.1 p.2) - (c.lam * v q.1 q.2 - g q.1 q.2) =
          c.lam * (v p.1 p.2 - v q.1 q.2) - (g p.1 p.2 - g q.1 q.2) := by ring
      rw [heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos c.lam_pos]
      calc c.lam * |v p.1 p.2 - v q.1 q.2| + |g p.1 p.2 - g q.1 q.2|
          ≤ c.lam * (Lv * (parabolicDist p q) ^ (1 / 2 : ℝ)) + Lg * (parabolicDist p q) ^ (1 / 2 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left (hvl p hp q hq) c.lam_pos.le) (hgl p hp q hq)
        _ = (c.lam * Lv + Lg) * (parabolicDist p q) ^ (1 / 2 : ℝ) := by ring
    constructor
    · intro hL
      have hB_closed : Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ leftClosed P.x0 := fun p hp => ⟨(hL hp).1.le, (hL hp).2.le⟩
      have hB_strip : Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ closedStrip := fun p hp =>
        ⟨⟨(hL hp).1.le, (hL hp).2.le.trans (hs.geometry.interface_inside p.2).2.le⟩, mem_univ _⟩
      have hvB := hv_loc a₁ a₂ t₁ t₂ ha ht (Or.inl hL)
      exact ⟨d3_side_box_holder hs hs.Am_c1 c.bounds.Lb c.bounds.Lb_nn c.bounds.Am_lip
          hv ha ht hB_closed hB_strip hvB,
        mk_H hvB (d3_side_box_holder hs hs.fm_c1 c.bounds.Lk c.bounds.Lk_nn c.bounds.fm_lip
          hv ha ht hB_closed hB_strip hvB)⟩
    · intro hR
      have hB_closed : Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ rightClosed P.x0 := fun p hp => ⟨(hR hp).1.le, (hR hp).2.le⟩
      have hB_strip : Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ closedStrip := fun p hp =>
        ⟨⟨(hs.geometry.interface_inside p.2).1.le.trans (hR hp).1.le, (hR hp).2.le⟩, mem_univ _⟩
      have hvB := hv_loc a₁ a₂ t₁ t₂ ha ht (Or.inr hR)
      exact ⟨d3_side_box_holder hs hs.Ap_c1 c.bounds.Lb c.bounds.Lb_nn c.bounds.Ap_lip
          hv ha ht hB_closed hB_strip hvB,
        mk_H hvB (d3_side_box_holder hs hs.fp_c1 c.bounds.Lk c.bounds.Lk_nn c.bounds.fp_lip
          hv ha ht hB_closed hB_strip hvB)⟩

theorem mildMap_linPeriodic {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v : Field} (hv : D3Admissible P v) (hv_loc : D3LocalHolder P v) :
    LinPeriodic P (d3Bm P ε v) (d3Bp P ε v) (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) c.lam
      (mildMap hs c hv) :=
  linPeriodic_of_fixedPoint (d3_linData hs c hv hv_loc) c.lam_pos c.lam_sqrt_bd

noncomputable def mildMapLipConst {P : EquationData} {E ε : ℝ} {α β : Field}
    (c : D3Constants P E ε α β) : ℝ :=
  2 * ((c.lam + c.bounds.Lk) + c.bounds.Lb * (c.Mdx + c.K_lam)) / c.lam

lemma mildMap_strip_lipschitz {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v₁ v₂ : Field} (hv₁ : D3Admissible P v₁) (hv₂ : D3Admissible P v₂) :
    ∀ x t : ℝ, |mildMap hs c hv₁ x t - mildMap hs c hv₂ x t| ≤
      mildMapLipConst c * stripSupNorm (fun x t => v₁ x t - v₂ x t) closedStrip := by
  let fp₁ := mildMapFP hs c hv₁
  let fp₂ := mildMapFP hs c hv₂
  let D := stripSupNorm (fun x t => v₁ x t - v₂ x t) closedStrip
  let Pdiff := stripSupNorm (fun x t => fp₁.p x t - fp₂.p x t) closedStrip
  have hS_ne : (closedStrip : Set (ℝ × ℝ)).Nonempty :=
    ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ 0⟩⟩
  have hD_nn : 0 ≤ D := stripSupNorm_nonneg hS_ne
  have hP_nn : 0 ≤ Pdiff := stripSupNorm_nonneg hS_ne
  have hv_raw : ∀ p ∈ closedStrip, |v₁ p.1 p.2 - v₂ p.1 p.2| ≤ 2 * c.Umax := fun p hp =>
    (abs_sub _ _).trans (by linarith [c.Umax_bd _ (hv₁.range p hp), c.Umax_bd _ (hv₂.range p hp)])
  have hv_sup : ∀ p ∈ closedStrip, |v₁ p.1 p.2 - v₂ p.1 p.2| ≤ D := fun p hp =>
    abs_le_stripSupNorm (f := fun x t => v₁ x t - v₂ x t) hv_raw hp
  have hp2_le_K : ∀ x t : ℝ, |fp₂.p x t| ≤ c.K_lam := fun x t => by
    have hS_F_bd : stripSupNorm (affineLiftRHS P (d3Bm P ε v₂) (d3Bp P ε v₂)
        (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) c.lam) closedStrip ≤
        (c.Umax + c.Md) * c.lam + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx) := by
      have hB0 : 0 ≤ (c.Umax + c.Md) * c.lam + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx) :=
        add_nonneg (mul_nonneg (add_nonneg c.Umax_nn c.Md_nn) c.lam_pos.le)
          (add_nonneg (add_nonneg c.bounds.N_nn c.Mdt_nn) (mul_nonneg c.bounds.M_nn c.Mdx_nn))
      refine stripSupNorm_le hS_ne hB0 fun q hq => ?_
      have h_comb_h : |combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2| ≤
          c.lam * c.Umax + c.bounds.N := by
        dsimp [combinedSide]; split_ifs with hL hR
        · have h1 : |c.lam * v₂ q.1 q.2| ≤ c.lam * c.Umax := by
            rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (c.Umax_bd _ (hv₂.range q hq)) c.lam_pos.le
          exact (abs_sub _ _).trans (add_le_add h1 (c.bounds.fm_bd _ q ⟨hL.1.le, hL.2.le⟩ (hv₂.range q hq)))
        · have h1 : |c.lam * v₂ q.1 q.2| ≤ c.lam * c.Umax := by
            rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (c.Umax_bd _ (hv₂.range q hq)) c.lam_pos.le
          exact (abs_sub _ _).trans (add_le_add h1 (c.bounds.fp_bd _ q ⟨hR.1.le, hR.2.le⟩ (hv₂.range q hq)))
        · rw [abs_zero]; exact add_nonneg (mul_nonneg c.lam_pos.le c.Umax_nn) c.bounds.N_nn
      have h_comb_b : |combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2| ≤ c.bounds.M := by
        dsimp [combinedSide]; split_ifs with hL hR
        · exact c.bounds.Am_bd _ q ⟨hL.1.le, hL.2.le⟩ (hv₂.range q hq)
        · exact c.bounds.Ap_bd _ q ⟨hR.1.le, hR.2.le⟩ (hv₂.range q hq)
        · simpa using c.bounds.M_nn
      dsimp [affineLiftRHS]
      have t1 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2 -
        affineLiftDt P q.1 q.2 - combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2 *
        affineLiftDx P q.1 q.2) (c.lam * affineLift P q.1 q.2)
      have t2 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2 -
        affineLiftDt P q.1 q.2) (combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2 *
        affineLiftDx P q.1 q.2)
      have t3 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2)
        (affineLiftDt P q.1 q.2)
      have hm1 : |combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2 * affineLiftDx P q.1 q.2| ≤
          c.bounds.M * c.Mdx := by
        rw [abs_mul]; exact mul_le_mul h_comb_b (c.Mdx_bd q hq) (abs_nonneg _) c.bounds.M_nn
      have hm2 : |c.lam * affineLift P q.1 q.2| ≤ c.lam * c.Md := by
        rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (c.Md_bd q hq) c.lam_pos.le
      linarith [c.Mdt_bd q hq]
    let s := Real.sqrt c.lam
    have hs_pos : 0 < s := Real.sqrt_pos.mpr c.lam_pos
    have hlam_sq : c.lam = s * s := (Real.mul_self_sqrt c.lam_pos.le).symm
    have hC0 : 0 ≤ c.bounds.N + c.Mdt + c.bounds.M * c.Mdx :=
      add_nonneg (add_nonneg c.bounds.N_nn c.Mdt_nn) (mul_nonneg c.bounds.M_nn c.Mdx_nn)
    have hnum : stripSupNorm (affineLiftRHS P (d3Bm P ε v₂) (d3Bp P ε v₂)
        (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) c.lam) closedStrip ≤
        (c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s) := by
      have h1 : (c.Umax + c.Md) * c.lam + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx) ≤
          (c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s) := by
        rw [← hlam_sq]; nlinarith [c.lam_ge_one]
      exact hS_F_bd.trans h1
    have hdiv1 : stripSupNorm (affineLiftRHS P (d3Bm P ε v₂) (d3Bp P ε v₂)
        (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) c.lam) closedStrip / (s - c.bounds.M) ≤
        ((c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s)) / (s / 2) :=
      (div_le_div_of_nonneg_left (stripSupNorm_nonneg hS_ne) (by linarith) (by linarith [c.lam_sqrt_bd])).trans
        (div_le_div_of_nonneg_right hnum (by linarith))
    have hdiv2 : ((c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s)) / (s / 2) =
        (2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s := by
      field_simp [hs_pos.ne']
    rw [c.K_lam_def]
    have hMdx0 : 0 ≤ c.Mdx * s := mul_nonneg c.Mdx_nn hs_pos.le
    calc |fp₂.p x t| ≤ _ := fp₂.p_bound x t
      _ ≤ (2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s :=
          hdiv1.trans_eq hdiv2
      _ ≤ (c.Mdx + 2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s := by
          linarith
  have hp_raw : ∀ p ∈ closedStrip, |fp₁.p p.1 p.2 - fp₂.p p.1 p.2| ≤
      stripSupNorm (affineLiftRHS P (d3Bm P ε v₁) (d3Bp P ε v₁)
        (d3Hm P ε c.lam v₁) (d3Hp P ε c.lam v₁) c.lam) closedStrip / (Real.sqrt c.lam - c.bounds.M) +
      stripSupNorm (affineLiftRHS P (d3Bm P ε v₂) (d3Bp P ε v₂)
        (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) c.lam) closedStrip / (Real.sqrt c.lam - c.bounds.M) :=
    fun p _ => (abs_sub _ _).trans (add_le_add (fp₁.p_bound p.1 p.2) (fp₂.p_bound p.1 p.2))
  let C_D := (c.lam + c.bounds.Lk) + c.bounds.Lb * (c.Mdx + c.K_lam)
  have hCD0 : 0 ≤ C_D :=
    add_nonneg (add_nonneg c.lam_pos.le c.bounds.Lk_nn)
      (mul_nonneg c.bounds.Lb_nn (add_nonneg c.Mdx_nn c.K_lam_nn))
  have hg_diff_bd : ∀ q ∈ closedStrip, |fp₁.g_eff q.1 q.2 - fp₂.g_eff q.1 q.2| ≤ C_D * D + c.bounds.M * Pdiff := by
    intro q hq
    have hh : |combinedSide P.x0 (d3Hm P ε c.lam v₁) (d3Hp P ε c.lam v₁) q.1 q.2 -
        combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2| ≤ (c.lam + c.bounds.Lk) * D := by
      dsimp [combinedSide]; split_ifs with hL hR
      · have heq : d3Hm P ε c.lam v₁ q.1 q.2 - d3Hm P ε c.lam v₂ q.1 q.2 =
            c.lam * (v₁ q.1 q.2 - v₂ q.1 q.2) - (d3Km P ε v₁ q.1 q.2 - d3Km P ε v₂ q.1 q.2) := by
          dsimp [d3Hm]; ring
        rw [heq]
        have h1 : |c.lam * (v₁ q.1 q.2 - v₂ q.1 q.2)| ≤ c.lam * D := by
          rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (hv_sup q hq) c.lam_pos.le
        have h2 : |d3Km P ε v₁ q.1 q.2 - d3Km P ε v₂ q.1 q.2| ≤ c.bounds.Lk * D :=
          (c.bounds.fm_lip (v₁ q.1 q.2) (v₂ q.1 q.2) q ⟨hL.1.le, hL.2.le⟩
            (hv₁.range q hq) (hv₂.range q hq)).trans (mul_le_mul_of_nonneg_left (hv_sup q hq) c.bounds.Lk_nn)
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      · have heq : d3Hp P ε c.lam v₁ q.1 q.2 - d3Hp P ε c.lam v₂ q.1 q.2 =
            c.lam * (v₁ q.1 q.2 - v₂ q.1 q.2) - (d3Kp P ε v₁ q.1 q.2 - d3Kp P ε v₂ q.1 q.2) := by
          dsimp [d3Hp]; ring
        rw [heq]
        have h1 : |c.lam * (v₁ q.1 q.2 - v₂ q.1 q.2)| ≤ c.lam * D := by
          rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (hv_sup q hq) c.lam_pos.le
        have h2 : |d3Kp P ε v₁ q.1 q.2 - d3Kp P ε v₂ q.1 q.2| ≤ c.bounds.Lk * D :=
          (c.bounds.fp_lip (v₁ q.1 q.2) (v₂ q.1 q.2) q ⟨hR.1.le, hR.2.le⟩
            (hv₁.range q hq) (hv₂.range q hq)).trans (mul_le_mul_of_nonneg_left (hv_sup q hq) c.bounds.Lk_nn)
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      · rw [sub_self, abs_zero]; exact mul_nonneg (add_nonneg c.lam_pos.le c.bounds.Lk_nn) hD_nn
    have hb_diff : |combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 -
        combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2| ≤ c.bounds.Lb * D := by
      dsimp [combinedSide]; split_ifs with hL hR
      · exact (c.bounds.Am_lip _ _ q ⟨hL.1.le, hL.2.le⟩ (hv₁.range q hq) (hv₂.range q hq)).trans
          (mul_le_mul_of_nonneg_left (hv_sup q hq) c.bounds.Lb_nn)
      · exact (c.bounds.Ap_lip _ _ q ⟨hR.1.le, hR.2.le⟩ (hv₁.range q hq) (hv₂.range q hq)).trans
          (mul_le_mul_of_nonneg_left (hv_sup q hq) c.bounds.Lb_nn)
      · rw [sub_self, abs_zero]; exact mul_nonneg c.bounds.Lb_nn hD_nn
    have hb1 : |combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2| ≤ c.bounds.M := by
      dsimp [combinedSide]; split_ifs with hL hR
      · exact c.bounds.Am_bd _ q ⟨hL.1.le, hL.2.le⟩ (hv₁.range q hq)
      · exact c.bounds.Ap_bd _ q ⟨hR.1.le, hR.2.le⟩ (hv₁.range q hq)
      · simpa using c.bounds.M_nn
    have hp_sup : |fp₁.p q.1 q.2 - fp₂.p q.1 q.2| ≤ Pdiff :=
      abs_le_stripSupNorm (f := fun x t => fp₁.p x t - fp₂.p x t) hp_raw hq
    rw [fp₁.g_eff_eq q.1 q.2, fp₂.g_eff_eq q.1 q.2]
    dsimp [affineLiftRHS]
    have hsplit : (combinedSide P.x0 (d3Hm P ε c.lam v₁) (d3Hp P ε c.lam v₁) q.1 q.2 -
        affineLiftDt P q.1 q.2 - combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 *
        affineLiftDx P q.1 q.2 - c.lam * affineLift P q.1 q.2 -
        combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 * fp₁.p q.1 q.2) -
        (combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2 -
        affineLiftDt P q.1 q.2 - combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2 *
        affineLiftDx P q.1 q.2 - c.lam * affineLift P q.1 q.2 -
        combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2 * fp₂.p q.1 q.2) =
        (combinedSide P.x0 (d3Hm P ε c.lam v₁) (d3Hp P ε c.lam v₁) q.1 q.2 -
          combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2) -
        (combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 -
          combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2) *
          (affineLiftDx P q.1 q.2 + fp₂.p q.1 q.2) -
        combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 * (fp₁.p q.1 q.2 - fp₂.p q.1 q.2) := by
      ring
    rw [hsplit]
    have t1 := abs_sub ((combinedSide P.x0 (d3Hm P ε c.lam v₁) (d3Hp P ε c.lam v₁) q.1 q.2 -
      combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2) -
      (combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 -
      combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2) * (affineLiftDx P q.1 q.2 + fp₂.p q.1 q.2))
      (combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 * (fp₁.p q.1 q.2 - fp₂.p q.1 q.2))
    have t2 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v₁) (d3Hp P ε c.lam v₁) q.1 q.2 -
      combinedSide P.x0 (d3Hm P ε c.lam v₂) (d3Hp P ε c.lam v₂) q.1 q.2)
      ((combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 -
      combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2) * (affineLiftDx P q.1 q.2 + fp₂.p q.1 q.2))
    have hmul1 : |(combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 -
        combinedSide P.x0 (d3Bm P ε v₂) (d3Bp P ε v₂) q.1 q.2) * (affineLiftDx P q.1 q.2 + fp₂.p q.1 q.2)| ≤
        (c.bounds.Lb * D) * (c.Mdx + c.K_lam) := by
      rw [abs_mul]
      exact mul_le_mul hb_diff ((abs_add_le _ _).trans (add_le_add (c.Mdx_bd q hq) (hp2_le_K q.1 q.2)))
        (abs_nonneg _) (mul_nonneg c.bounds.Lb_nn hD_nn)
    have hmul2 : |combinedSide P.x0 (d3Bm P ε v₁) (d3Bp P ε v₁) q.1 q.2 * (fp₁.p q.1 q.2 - fp₂.p q.1 q.2)| ≤
        c.bounds.M * Pdiff := by
      rw [abs_mul]; exact mul_le_mul hb1 hp_sup (abs_nonneg _) c.bounds.M_nn
    dsimp [C_D]; linarith
  have hg_diff_mb : MeasBounded (fun x t => fp₁.g_eff x t - fp₂.g_eff x t) (C_D * D + c.bounds.M * Pdiff) :=
    ⟨add_nonneg (mul_nonneg hCD0 hD_nn) (mul_nonneg c.bounds.M_nn hP_nn),
      fp₁.g_eff_meas.meas.sub fp₂.g_eff_meas.meas, hg_diff_bd⟩
  have hP_le : Pdiff ≤ (C_D * D + c.bounds.M * Pdiff) / Real.sqrt c.lam := by
    refine stripSupNorm_le hS_ne (div_nonneg hg_diff_mb.nonneg (Real.sqrt_nonneg _)) fun q _ => ?_
    rw [fp₁.p_fixed q.1 q.2, fp₂.p_fixed q.1 q.2, Plam_eq_GderivXPot_one, Plam_eq_GderivXPot_one,
      ← GderivXPot_sub 1 c.lam_pos le_rfl fp₁.g_eff_meas fp₂.g_eff_meas q.1 q.2, ← Plam_eq_GderivXPot_one]
    exact Plam_abs_le c.lam_pos hg_diff_mb q.1 q.2
  have hP_bound : c.bounds.M * Pdiff ≤ C_D * D := by
    have hlp : 0 < Real.sqrt c.lam := Real.sqrt_pos.mpr c.lam_pos
    have hmul : Pdiff * Real.sqrt c.lam ≤ C_D * D + c.bounds.M * Pdiff := (le_div_iff₀ hlp).mp hP_le
    nlinarith [c.lam_sqrt_bd]
  have hg_diff_mb2 : MeasBounded (fun x t => fp₁.g_eff x t - fp₂.g_eff x t) (2 * C_D * D) :=
    ⟨mul_nonneg (mul_nonneg zero_le_two hCD0) hD_nn,
      hg_diff_mb.meas, fun q hq => (hg_diff_bd q hq).trans (by linarith)⟩
  intro x t
  change |fp₁.u x t - fp₂.u x t| ≤ _
  rw [fp₁.u_eq x t, fp₂.u_eq x t, fp₁.z_eq x t, fp₂.z_eq x t]
  have heq : (affineLift P x t + Rlam c.lam fp₁.g_eff x t) - (affineLift P x t + Rlam c.lam fp₂.g_eff x t) =
      GderivXPot 0 c.lam (fun y s => fp₁.g_eff y s - fp₂.g_eff y s) x t := by
    rw [GderivXPot_sub 0 c.lam_pos (by norm_num) fp₁.g_eff_meas fp₂.g_eff_meas x t,
      ← Rlam_eq_GderivXPot_zero, ← Rlam_eq_GderivXPot_zero]
    ring
  rw [heq, ← Rlam_eq_GderivXPot_zero]
  exact (Rlam_abs_le c.lam_pos hg_diff_mb2 x t).trans_eq (by dsimp [mildMapLipConst, C_D]; ring)

end Rev129PeriodicTransmission
