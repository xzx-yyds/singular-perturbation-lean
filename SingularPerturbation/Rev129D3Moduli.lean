import SingularPerturbation.Rev129D3Bounds

set_option autoImplicit false

namespace Rev129PeriodicTransmission

open MeasureTheory Set Filter DiplomPhysical DiplomPhysical.Pullback.FirstJet
  DiplomPhysical.Pullback.RegularData Rev126ReviewPlanD4
open scoped Topology Interval ContDiff Classical

private lemma rlam_space_lip {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) (x₁ x₂ t : ℝ) :
    |Rlam lam g x₁ t - Rlam lam g x₂ t| ≤ (G0 / Real.sqrt lam) * |x₁ - x₂| := by
  have h_ord : ∀ a b : ℝ, a ≤ b → |Rlam lam g b t - Rlam lam g a t| ≤ (G0 / Real.sqrt lam) * (b - a) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    have hcont : ContinuousOn (fun x => Rlam lam g x t) (Icc a b) := fun x _ =>
      (Rlam_hasDerivAt_x hlam hg x t).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun y => Rlam lam g y t) (Plam lam g x t) x :=
      fun x _ => Rlam_hasDerivAt_x hlam hg x t
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => Rlam lam g x t)
      (fun x => Plam lam g x t) hlt hcont hderiv
    have hsub : 0 < b - a := sub_pos.mpr hlt
    have heq : Rlam lam g b t - Rlam lam g a t = Plam lam g c t * (b - a) := by
      have h1 := hc.symm; rw [div_eq_iff hsub.ne'] at h1; exact h1
    rw [heq, abs_mul, abs_of_pos hsub]
    exact mul_le_mul_of_nonneg_right (Plam_abs_le hlam hg c t) hsub.le
  rcases le_total x₁ x₂ with hle | hle
  · rw [abs_sub_comm x₁ x₂, abs_sub_comm (Rlam lam g x₁ t), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h_ord x₁ x₂ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h_ord x₂ x₁ hle

lemma rlam_parabolicHolder_explicit {lam : ℝ} (hlam : 0 < lam) {g : Field} {G0 : ℝ}
    (hg : MeasBounded g G0) :
    ∀ p q : ℝ × ℝ, |Rlam lam g p.1 p.2 - Rlam lam g q.1 q.2| ≤
      (G0 / Real.sqrt lam + G0 * (4 + 1 / lam) + 2 * (G0 / lam)) * (parabolicDist p q) ^ (1 / 2 : ℝ) := by
  have hG0 : 0 ≤ G0 := hg.nonneg
  let Cx := G0 / Real.sqrt lam
  let Ct := G0 * (4 + 1 / lam)
  let Cbig := 2 * (G0 / lam)
  let L := Cx + Ct + Cbig
  have hCx : 0 ≤ Cx := by positivity
  have hCt : 0 ≤ Ct := by positivity
  have hCbig : 0 ≤ Cbig := by positivity
  intro p q
  let d : ℝ := parabolicDist p q
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hx_le_d : |p.1 - q.1| ≤ d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hs_le_d : Real.sqrt |p.2 - q.2| ≤ d := le_add_of_nonneg_left (abs_nonneg _)
  by_cases hbig : 1 ≤ d
  · have h1 := Rlam_abs_le hlam hg p.1 p.2
    have h2 := Rlam_abs_le hlam hg q.1 q.2
    have hd_rpow : (1 : ℝ) ≤ d ^ (1 / 2 : ℝ) := Real.one_le_rpow hbig (by norm_num)
    calc |Rlam lam g p.1 p.2 - Rlam lam g q.1 q.2|
        ≤ |Rlam lam g p.1 p.2| + |Rlam lam g q.1 q.2| := abs_sub _ _
      _ ≤ Cbig := by dsimp [Cbig]; linarith
      _ = Cbig * 1 := (mul_one _).symm
      _ ≤ Cbig * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hd_rpow hCbig
      _ ≤ L * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith)
          (Real.rpow_nonneg hd_nn _)
  · push Not at hbig
    have hd_pos_le : d ≤ d ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le hd_nn with h0 | hd_pos
      · rw [← h0]; norm_num
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hd_pos hbig.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simpa [Real.rpow_one] using h1
    have hspace : |Rlam lam g p.1 q.2 - Rlam lam g q.1 q.2| ≤ Cx * d ^ (1 / 2 : ℝ) :=
      (rlam_space_lip hlam hg p.1 q.1 q.2).trans
        (mul_le_mul_of_nonneg_left (hx_le_d.trans hd_pos_le) hCx)
    have htime : |Rlam lam g p.1 p.2 - Rlam lam g p.1 q.2| ≤ Ct * d ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le (abs_nonneg (p.2 - q.2)) with ht0 | htpos
      · have heq : p.2 = q.2 := sub_eq_zero.mp (abs_eq_zero.mp ht0.symm)
        rw [heq, sub_self, abs_zero]
        exact mul_nonneg hCt (Real.rpow_nonneg hd_nn _)
      · let s : ℝ := Real.sqrt |p.2 - q.2|
        have hs_pos : 0 < s := Real.sqrt_pos.mpr htpos
        have hs_le1 : s ≤ 1 := hs_le_d.trans hbig.le
        have hs2 : s * s = |p.2 - q.2| := Real.mul_self_sqrt htpos.le
        have h_tm : |Rlam lam g p.1 p.2 - Rlam lam g p.1 q.2| ≤
            G0 * (2 * s + 2 * |p.2 - q.2| + |p.2 - q.2| * (1 / (lam * s))) := by
          rcases le_total q.2 p.2 with hle | hle
          · have h1 := GderivXPot_time_diff_le (m := 0) (by norm_num) hlam hs_pos hg p.1 hle
            simp only [↓reduceIte] at h1
            calc |Rlam lam g p.1 p.2 - Rlam lam g p.1 q.2|
                = |GderivXPot 0 lam g p.1 p.2 - GderivXPot 0 lam g p.1 q.2| := by
                  simp [Rlam_eq_GderivXPot_zero]
              _ ≤ G0 * (2 * s + (p.2 - q.2) * 1 + (p.2 - q.2) * 1 +
                    (p.2 - q.2) * (1 / (lam * s))) := h1
              _ = G0 * (2 * s + 2 * |p.2 - q.2| + |p.2 - q.2| * (1 / (lam * s))) := by
                  rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
          · have h1 := GderivXPot_time_diff_le (m := 0) (by norm_num) hlam hs_pos hg p.1 hle
            simp only [↓reduceIte] at h1
            calc |Rlam lam g p.1 p.2 - Rlam lam g p.1 q.2|
                = |GderivXPot 0 lam g p.1 q.2 - GderivXPot 0 lam g p.1 p.2| := by
                  rw [abs_sub_comm]; simp [Rlam_eq_GderivXPot_zero]
              _ ≤ G0 * (2 * s + (q.2 - p.2) * 1 + (q.2 - p.2) * 1 +
                    (q.2 - p.2) * (1 / (lam * s))) := h1
              _ = G0 * (2 * s + 2 * |p.2 - q.2| + |p.2 - q.2| * (1 / (lam * s))) := by
                  rw [abs_sub_comm p.2 q.2, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        have h_alg : 2 * s + 2 * |p.2 - q.2| + |p.2 - q.2| * (1 / (lam * s)) ≤ (4 + 1 / lam) * s := by
          have hs2_le : s * s ≤ s := by nlinarith
          have h_id : |p.2 - q.2| * (1 / (lam * s)) = s / lam := by
            rw [← hs2]; field_simp [hs_pos.ne', hlam.ne']
          have h2s : 2 * (s * s) ≤ 2 * s := by linarith
          have h4 : (4 + 1 / lam) * s = 4 * s + s / lam := by ring
          rw [h_id, ← hs2, h4]; linarith
        calc |Rlam lam g p.1 p.2 - Rlam lam g p.1 q.2|
            ≤ G0 * ((4 + 1 / lam) * s) := h_tm.trans (mul_le_mul_of_nonneg_left h_alg hG0)
          _ = Ct * s := by dsimp [Ct]; ring
          _ ≤ Ct * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left (hs_le_d.trans hd_pos_le) hCt
    calc |Rlam lam g p.1 p.2 - Rlam lam g q.1 q.2|
        ≤ |Rlam lam g p.1 p.2 - Rlam lam g p.1 q.2| + |Rlam lam g p.1 q.2 - Rlam lam g q.1 q.2| := by
          have := abs_add_le (Rlam lam g p.1 p.2 - Rlam lam g p.1 q.2)
            (Rlam lam g p.1 q.2 - Rlam lam g q.1 q.2)
          simpa [sub_add_sub_cancel] using this
      _ ≤ Ct * d ^ (1 / 2 : ℝ) + Cx * d ^ (1 / 2 : ℝ) := add_le_add htime hspace
      _ ≤ L * d ^ (1 / 2 : ℝ) := by
          dsimp [L]; nlinarith [mul_nonneg hCbig (Real.rpow_nonneg hd_nn (1 / 2 : ℝ))]

lemma mvt_box_diff {f fx ft : Field} {B : Set (ℝ × ℝ)}
    {a₁ a₂ t₁ t₂ Kx Kt : ℝ} (hB_eq : B = Icc a₁ a₂ ×ˢ Icc t₁ t₂)
    (hx : ∀ q ∈ B, HasDerivAt (fun x => f x q.2) (fx q.1 q.2) q.1 ∧ |fx q.1 q.2| ≤ Kx)
    (ht : ∀ q ∈ B, HasDerivAt (fun t => f q.1 t) (ft q.1 q.2) q.2 ∧ |ft q.1 q.2| ≤ Kt)
    {p q : ℝ × ℝ} (hp : p ∈ B) (hq : q ∈ B) :
    |f p.1 p.2 - f q.1 q.2| ≤ Kx * |p.1 - q.1| + Kt * |p.2 - q.2| := by
  subst hB_eq
  have hspace : |f p.1 q.2 - f q.1 q.2| ≤ Kx * |p.1 - q.1| := by
    have hstep : ∀ x y : ℝ, x ≤ y → x ∈ Icc a₁ a₂ → y ∈ Icc a₁ a₂ →
        |f y q.2 - f x q.2| ≤ Kx * (y - x) := by
      intro x y hxy hxI hyI
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      have hcont : ContinuousOn (fun z => f z q.2) (Icc x y) := fun z hz =>
        (hx (z, q.2) ⟨⟨hxI.1.trans hz.1, hz.2.trans hyI.2⟩, hq.2⟩).1.continuousAt.continuousWithinAt
      have hdrv : ∀ z ∈ Ioo x y, HasDerivAt (fun w => f w q.2) (fx z q.2) z := fun z hz =>
        (hx (z, q.2) ⟨⟨hxI.1.trans hz.1.le, hz.2.le.trans hyI.2⟩, hq.2⟩).1
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun z => f z q.2) (fun z => fx z q.2) hlt hcont hdrv
      have hsub : 0 < y - x := sub_pos.mpr hlt
      have heq : f y q.2 - f x q.2 = fx c q.2 * (y - x) := by
        have h1 := hce.symm; rw [div_eq_iff hsub.ne'] at h1; exact h1
      rw [heq, abs_mul, abs_of_pos hsub]
      exact mul_le_mul_of_nonneg_right
        (hx (c, q.2) ⟨⟨hxI.1.trans hc.1.le, hc.2.le.trans hyI.2⟩, hq.2⟩).2 hsub.le
    rcases le_total p.1 q.1 with hle | hle
    · rw [abs_sub_comm (f p.1 q.2), abs_sub_comm p.1 q.1, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep p.1 q.1 hle hp.1 hq.1
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep q.1 p.1 hle hq.1 hp.1
  have htime : |f p.1 p.2 - f p.1 q.2| ≤ Kt * |p.2 - q.2| := by
    have hstep : ∀ s t : ℝ, s ≤ t → s ∈ Icc t₁ t₂ → t ∈ Icc t₁ t₂ →
        |f p.1 t - f p.1 s| ≤ Kt * (t - s) := by
      intro s t hst hsI htI
      rcases eq_or_lt_of_le hst with rfl | hlt
      · simp
      have hcont : ContinuousOn (fun w => f p.1 w) (Icc s t) := fun w hw =>
        (ht (p.1, w) ⟨hp.1, ⟨hsI.1.trans hw.1, hw.2.trans htI.2⟩⟩).1.continuousAt.continuousWithinAt
      have hdrv : ∀ w ∈ Ioo s t, HasDerivAt (fun z => f p.1 z) (ft p.1 w) w := fun w hw =>
        (ht (p.1, w) ⟨hp.1, ⟨hsI.1.trans hw.1.le, hw.2.le.trans htI.2⟩⟩).1
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun w => f p.1 w) (fun w => ft p.1 w) hlt hcont hdrv
      have hsub : 0 < t - s := sub_pos.mpr hlt
      have heq : f p.1 t - f p.1 s = ft p.1 c * (t - s) := by
        have h1 := hce.symm; rw [div_eq_iff hsub.ne'] at h1; exact h1
      rw [heq, abs_mul, abs_of_pos hsub]
      exact mul_le_mul_of_nonneg_right
        (ht (p.1, c) ⟨hp.1, ⟨hsI.1.trans hc.1.le, hc.2.le.trans htI.2⟩⟩).2 hsub.le
    rcases le_total p.2 q.2 with hle | hle
    · rw [abs_sub_comm (f p.1 p.2), abs_sub_comm p.2 q.2, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep p.2 q.2 hle hp.2 hq.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep q.2 p.2 hle hq.2 hp.2
  calc |f p.1 p.2 - f q.1 q.2|
      ≤ |f p.1 p.2 - f p.1 q.2| + |f p.1 q.2 - f q.1 q.2| := by
        have := abs_add_le (f p.1 p.2 - f p.1 q.2) (f p.1 q.2 - f q.1 q.2)
        simpa [sub_add_sub_cancel] using this
    _ ≤ Kt * |p.2 - q.2| + Kx * |p.1 - q.1| := add_le_add htime hspace
    _ = Kx * |p.1 - q.1| + Kt * |p.2 - q.2| := by ring

lemma affineLift_parabolicHolder {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β) :
    ∀ p ∈ closedStrip, ∀ q ∈ closedStrip,
      |affineLift P p.1 p.2 - affineLift P q.1 q.2| ≤
        max (c.Mdx + c.Mdt) (2 * c.Md) * (parabolicDist p q) ^ (1 / 2 : ℝ) := by
  let L := max (c.Mdx + c.Mdt) (2 * c.Md)
  have hL : 0 ≤ L := le_max_of_le_left (add_nonneg c.Mdx_nn c.Mdt_nn)
  intro p hp q hq
  let d := parabolicDist p q
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  by_cases hbig : 1 ≤ d
  · have hd_rpow : (1 : ℝ) ≤ d ^ (1 / 2 : ℝ) := Real.one_le_rpow hbig (by norm_num)
    calc |affineLift P p.1 p.2 - affineLift P q.1 q.2|
        ≤ |affineLift P p.1 p.2| + |affineLift P q.1 q.2| := abs_sub _ _
      _ ≤ 2 * c.Md := by linarith [c.Md_bd p hp, c.Md_bd q hq]
      _ ≤ L * 1 := by dsimp [L]; linarith [le_max_right (c.Mdx + c.Mdt) (2 * c.Md)]
      _ ≤ L * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hd_rpow hL
  · push Not at hbig
    have hd_le : d ≤ d ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le hd_nn with h0' | hd_pos
      · rw [← h0']; norm_num
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hd_pos hbig.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simpa [Real.rpow_one] using h1
    have h_diff_x : |affineLift P p.1 q.2 - affineLift P q.1 q.2| ≤ c.Mdx * |p.1 - q.1| := by
      have hdx_eq : affineLift P p.1 q.2 - affineLift P q.1 q.2 = affineLiftDx P 0 q.2 * (p.1 - q.1) := by
        dsimp [affineLift, affineLiftDx]; ring
      rw [hdx_eq, abs_mul]
      exact mul_le_mul_of_nonneg_right (c.Mdx_bd (0, q.2) ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩) (abs_nonneg _)
    have h_diff_t : |affineLift P p.1 p.2 - affineLift P p.1 q.2| ≤ c.Mdt * |p.2 - q.2| := by
      let B := Icc (-1 : ℝ) 1 ×ˢ Icc (min p.2 q.2) (max p.2 q.2)
      have hpB : p ∈ B := ⟨hp.1, ⟨min_le_left _ _, le_max_left _ _⟩⟩
      have hqB : (p.1, q.2) ∈ B := ⟨hp.1, ⟨min_le_right _ _, le_max_right _ _⟩⟩
      have hdt_at : ∀ w : ℝ × ℝ, HasDerivAt (fun t => affineLift P w.1 t) (affineLiftDt P w.1 w.2) w.2 := by
        intro w
        have hum : HasDerivAt P.um (deriv P.um w.2) w.2 :=
          ((hs.um_c2.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).differentiable (by decide : (1 : ℕ∞ω) ≠ 0) w.2).hasDerivAt
        have hup : HasDerivAt P.up (deriv P.up w.2) w.2 :=
          ((hs.up_c2.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).differentiable (by decide : (1 : ℕ∞ω) ≠ 0) w.2).hasDerivAt
        exact (((hum.const_mul (1 - w.1)).add (hup.const_mul (1 + w.1))).div_const 2).congr_deriv rfl
      have hdx_at : ∀ w : ℝ × ℝ, HasDerivAt (fun x => affineLift P x w.2) (affineLiftDx P w.1 w.2) w.1 := by
        intro w
        have h1 := (((hasDerivAt_const w.1 (1 : ℝ)).sub (hasDerivAt_id w.1)).mul_const (P.um w.2)).add
          (((hasDerivAt_const w.1 (1 : ℝ)).add (hasDerivAt_id w.1)).mul_const (P.up w.2))
        exact (h1.div_const 2).congr_deriv (by dsimp [affineLiftDx]; ring)
      have hmvt := mvt_box_diff (B := B) rfl
        (fun w hw => ⟨hdx_at w, c.Mdx_bd w ⟨hw.1, mem_univ _⟩⟩)
        (fun w hw => ⟨hdt_at w, c.Mdt_bd w ⟨hw.1, mem_univ _⟩⟩)
        hpB hqB
      simpa using hmvt
    have hs_lt1 : Real.sqrt |p.2 - q.2| ≤ 1 :=
      (le_add_of_nonneg_left (abs_nonneg (p.1 - q.1))).trans hbig.le
    have ht_le_s : |p.2 - q.2| ≤ Real.sqrt |p.2 - q.2| := by
      have hsq : Real.sqrt |p.2 - q.2| * Real.sqrt |p.2 - q.2| = |p.2 - q.2| :=
        Real.mul_self_sqrt (abs_nonneg _)
      nlinarith [Real.sqrt_nonneg |p.2 - q.2|]
    have hsum : c.Mdx * |p.1 - q.1| + c.Mdt * |p.2 - q.2| ≤ (c.Mdx + c.Mdt) * d := by
      have h1 : |p.1 - q.1| ≤ d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have h2 : |p.2 - q.2| ≤ d := ht_le_s.trans (le_add_of_nonneg_left (abs_nonneg _))
      nlinarith [c.Mdx_nn, c.Mdt_nn]
    calc |affineLift P p.1 p.2 - affineLift P q.1 q.2|
        ≤ |affineLift P p.1 p.2 - affineLift P p.1 q.2| + |affineLift P p.1 q.2 - affineLift P q.1 q.2| := by
          have := abs_add_le (affineLift P p.1 p.2 - affineLift P p.1 q.2)
            (affineLift P p.1 q.2 - affineLift P q.1 q.2)
          simpa [sub_add_sub_cancel] using this
      _ ≤ (c.Mdx + c.Mdt) * d := by linarith
      _ ≤ L * d ^ (1 / 2 : ℝ) := mul_le_mul (le_max_left _ _) hd_le hd_nn hL

noncomputable def mildMapHolderConst {P : EquationData} {E ε : ℝ} {α β : Field}
    (c : D3Constants P E ε α β) : ℝ :=
  let Smax := (c.Umax + c.Md) * c.lam + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)
  let Gmax := Smax + c.bounds.M * c.K_lam
  max (c.Mdx + c.Mdt) (2 * c.Md) +
    (Gmax / Real.sqrt c.lam + Gmax * (4 + 1 / c.lam) + 2 * (Gmax / c.lam))

lemma mildMap_uniform_parabolicHolder {P : EquationData} {E ε : ℝ} {α β : Field}
    (hs : SideSmoothInputs P E ε) (c : D3Constants P E ε α β)
    {v : Field} (hv : D3Admissible P v) :
    ∀ p ∈ closedStrip, ∀ q ∈ closedStrip,
      |mildMap hs c hv p.1 p.2 - mildMap hs c hv q.1 q.2| ≤
        mildMapHolderConst c * (parabolicDist p q) ^ (1 / 2 : ℝ) := by
  let fp := mildMapFP hs c hv
  let S_F := stripSupNorm (affineLiftRHS P (d3Bm P ε v) (d3Bp P ε v)
    (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) c.lam) closedStrip
  let Smax := (c.Umax + c.Md) * c.lam + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)
  let Gmax := Smax + c.bounds.M * c.K_lam
  have hS_ne : (closedStrip : Set (ℝ × ℝ)).Nonempty :=
    ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ 0⟩⟩
  have hS_le : S_F ≤ Smax := by
    have hB0 : 0 ≤ Smax := add_nonneg (mul_nonneg (add_nonneg c.Umax_nn c.Md_nn) c.lam_pos.le)
      (add_nonneg (add_nonneg c.bounds.N_nn c.Mdt_nn) (mul_nonneg c.bounds.M_nn c.Mdx_nn))
    refine stripSupNorm_le hS_ne hB0 fun q hq => ?_
    have h_comb_h : |combinedSide P.x0 (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) q.1 q.2| ≤
        c.lam * c.Umax + c.bounds.N := by
      dsimp [combinedSide]; split_ifs with hL hR
      · have hmul : |c.lam * v q.1 q.2| ≤ c.lam * c.Umax := by
          rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (c.Umax_bd _ (hv.range q hq)) c.lam_pos.le
        exact (abs_sub _ _).trans (add_le_add hmul (c.bounds.fm_bd _ q ⟨hL.1.le, hL.2.le⟩ (hv.range q hq)))
      · have hmul : |c.lam * v q.1 q.2| ≤ c.lam * c.Umax := by
          rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (c.Umax_bd _ (hv.range q hq)) c.lam_pos.le
        exact (abs_sub _ _).trans (add_le_add hmul (c.bounds.fp_bd _ q ⟨hR.1.le, hR.2.le⟩ (hv.range q hq)))
      · rw [abs_zero]; exact add_nonneg (mul_nonneg c.lam_pos.le c.Umax_nn) c.bounds.N_nn
    have h_comb_b : |combinedSide P.x0 (d3Bm P ε v) (d3Bp P ε v) q.1 q.2| ≤ c.bounds.M := by
      dsimp [combinedSide]; split_ifs with hL hR
      · exact c.bounds.Am_bd _ q ⟨hL.1.le, hL.2.le⟩ (hv.range q hq)
      · exact c.bounds.Ap_bd _ q ⟨hR.1.le, hR.2.le⟩ (hv.range q hq)
      · simpa using c.bounds.M_nn
    dsimp [affineLiftRHS]
    have t1 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) q.1 q.2 -
      affineLiftDt P q.1 q.2 - combinedSide P.x0 (d3Bm P ε v) (d3Bp P ε v) q.1 q.2 *
      affineLiftDx P q.1 q.2) (c.lam * affineLift P q.1 q.2)
    have t2 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) q.1 q.2 -
      affineLiftDt P q.1 q.2) (combinedSide P.x0 (d3Bm P ε v) (d3Bp P ε v) q.1 q.2 *
      affineLiftDx P q.1 q.2)
    have t3 := abs_sub (combinedSide P.x0 (d3Hm P ε c.lam v) (d3Hp P ε c.lam v) q.1 q.2)
      (affineLiftDt P q.1 q.2)
    have hm1 : |combinedSide P.x0 (d3Bm P ε v) (d3Bp P ε v) q.1 q.2 * affineLiftDx P q.1 q.2| ≤
        c.bounds.M * c.Mdx := by
      rw [abs_mul]; exact mul_le_mul h_comb_b (c.Mdx_bd q hq) (abs_nonneg _) c.bounds.M_nn
    have hm2 : |c.lam * affineLift P q.1 q.2| ≤ c.lam * c.Md := by
      rw [abs_mul, abs_of_pos c.lam_pos]; exact mul_le_mul_of_nonneg_left (c.Md_bd q hq) c.lam_pos.le
    linarith [c.Mdt_bd q hq]
  have hp_le_K : S_F / (Real.sqrt c.lam - c.bounds.M) ≤ c.K_lam := by
    let s := Real.sqrt c.lam
    have hs_pos : 0 < s := Real.sqrt_pos.mpr c.lam_pos
    have hlam_sq : c.lam = s * s := (Real.mul_self_sqrt c.lam_pos.le).symm
    have hnum : S_F ≤ (c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s) := by
      have hC0 : 0 ≤ c.bounds.N + c.Mdt + c.bounds.M * c.Mdx :=
        add_nonneg (add_nonneg c.bounds.N_nn c.Mdt_nn) (mul_nonneg c.bounds.M_nn c.Mdx_nn)
      have h1 : c.bounds.N + c.Mdt + c.bounds.M * c.Mdx ≤
          (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx) * (s * s) := by nlinarith [c.lam_ge_one, hlam_sq]
      dsimp [Smax] at hS_le; rw [hlam_sq] at hS_le; linarith
    have hdiv1 : S_F / (s - c.bounds.M) ≤ S_F / (s / 2) :=
      div_le_div_of_nonneg_left (stripSupNorm_nonneg hS_ne) (by linarith) (by linarith [c.lam_sqrt_bd])
    have hdiv2 : S_F / (s / 2) ≤
        ((c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s)) / (s / 2) :=
      div_le_div_of_nonneg_right hnum (by linarith)
    have hdiv3 : ((c.Umax + c.Md + (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * (s * s)) / (s / 2) =
        (2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s := by
      field_simp [hs_pos.ne']
    rw [c.K_lam_def]
    have hMdx0 : 0 ≤ c.Mdx * s := mul_nonneg c.Mdx_nn hs_pos.le
    calc S_F / (s - c.bounds.M)
        ≤ (2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s :=
          hdiv1.trans (hdiv2.trans_eq hdiv3)
      _ ≤ (c.Mdx + 2 * (c.Umax + c.Md) + 2 * (c.bounds.N + c.Mdt + c.bounds.M * c.Mdx)) * s := by
          linarith
  have hg_mb : MeasBounded fp.g_eff Gmax :=
    ⟨add_nonneg (add_nonneg (mul_nonneg (add_nonneg c.Umax_nn c.Md_nn) c.lam_pos.le)
        (add_nonneg (add_nonneg c.bounds.N_nn c.Mdt_nn) (mul_nonneg c.bounds.M_nn c.Mdx_nn)))
        (mul_nonneg c.bounds.M_nn c.K_lam_nn),
      fp.g_eff_meas.meas,
      fun q hq => (fp.g_eff_meas.bound q hq).trans
        (add_le_add hS_le (mul_le_mul_of_nonneg_left hp_le_K c.bounds.M_nn))⟩
  have hR := rlam_parabolicHolder_explicit c.lam_pos hg_mb
  have hA := affineLift_parabolicHolder hs c
  intro p hp q hq
  change |fp.u p.1 p.2 - fp.u q.1 q.2| ≤ _
  rw [fp.u_eq p.1 p.2, fp.u_eq q.1 q.2, fp.z_eq p.1 p.2, fp.z_eq q.1 q.2]
  have hsub : (affineLift P p.1 p.2 + Rlam c.lam fp.g_eff p.1 p.2) -
      (affineLift P q.1 q.2 + Rlam c.lam fp.g_eff q.1 q.2) =
      (affineLift P p.1 p.2 - affineLift P q.1 q.2) +
        (Rlam c.lam fp.g_eff p.1 p.2 - Rlam c.lam fp.g_eff q.1 q.2) := by ring
  rw [hsub]
  refine (abs_add_le _ _).trans ?_
  calc |affineLift P p.1 p.2 - affineLift P q.1 q.2| +
        |Rlam c.lam fp.g_eff p.1 p.2 - Rlam c.lam fp.g_eff q.1 q.2|
      ≤ max (c.Mdx + c.Mdt) (2 * c.Md) * (parabolicDist p q) ^ (1 / 2 : ℝ) +
        (Gmax / Real.sqrt c.lam + Gmax * (4 + 1 / c.lam) + 2 * (Gmax / c.lam)) *
          (parabolicDist p q) ^ (1 / 2 : ℝ) := add_le_add (hA p hp q hq) (hR p q)
    _ = mildMapHolderConst c * (parabolicDist p q) ^ (1 / 2 : ℝ) := by
        dsimp [mildMapHolderConst]; ring

def D3LocalHolder (P : EquationData) (v : Field) : Prop :=
  ∀ (a₁ a₂ t₁ t₂ : ℝ), a₁ ≤ a₂ → t₁ ≤ t₂ →
    (Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ leftOpen P.x0 ∨ Icc a₁ a₂ ×ˢ Icc t₁ t₂ ⊆ rightOpen P.x0) →
    ParabolicHolderOn v (1 / 2) (Icc a₁ a₂ ×ˢ Icc t₁ t₂)

lemma d3_localHolder_of_global {P : EquationData} {v : Field}
    (hv : ParabolicHolderOn v (1 / 2) closedStrip) (hgeom : PhysicalGeometry P) :
    D3LocalHolder P v := by
  obtain ⟨L, hL, hv_hol⟩ := hv
  intro a₁ a₂ t₁ t₂ _ _ hsub
  have mem_strip : ∀ r, r ∈ Icc a₁ a₂ ×ˢ Icc t₁ t₂ → r ∈ closedStrip := fun r hr => by
    rcases hsub with hL_sub | hR_sub
    · exact ⟨⟨(hL_sub hr).1.le, (hL_sub hr).2.le.trans (hgeom.interface_inside r.2).2.le⟩, mem_univ _⟩
    · exact ⟨⟨(hgeom.interface_inside r.2).1.le.trans (hR_sub hr).1.le, (hR_sub hr).2.le⟩, mem_univ _⟩
  exact ⟨L, hL, fun p hp q hq => hv_hol p (mem_strip p hp) q (mem_strip q hq)⟩

lemma d3_parabolicC21_local_holder {P : EquationData} {w : Field}
    (hw : ParabolicC21On w (leftOpen P.x0 ∪ rightOpen P.x0)) :
    D3LocalHolder P w := by
  intro a₁ a₂ t₁ t₂ ha ht hsub
  let B := Icc a₁ a₂ ×ˢ Icc t₁ t₂
  have hB_cpt : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_ne : B.Nonempty := ⟨(a₁, t₁), ⟨left_mem_Icc.mpr ha, left_mem_Icc.mpr ht⟩⟩
  have hB_sub : B ⊆ leftOpen P.x0 ∪ rightOpen P.x0 := by
    rcases hsub with hL | hR
    · exact hL.trans subset_union_left
    · exact hR.trans subset_union_right
  obtain ⟨px, _, hpx⟩ := hB_cpt.exists_isMaxOn hB_ne (hw.continuous_dx.mono hB_sub).abs
  obtain ⟨pt, _, hpt⟩ := hB_cpt.exists_isMaxOn hB_ne (hw.continuous_dt.mono hB_sub).abs
  obtain ⟨pw, _, hpw⟩ := hB_cpt.exists_isMaxOn hB_ne (hw.continuous.mono hB_sub).abs
  let Kx := |dx w px.1 px.2|; let Kt := |dt w pt.1 pt.2|; let Kw := |w pw.1 pw.2|
  let L := max (Kx + Kt * max 1 (Real.sqrt (t₂ - t₁))) (2 * Kw)
  have hL : 0 ≤ L := le_max_of_le_right (mul_nonneg zero_le_two (abs_nonneg _))
  refine ⟨L, hL, fun p hp q hq => ?_⟩
  let d := parabolicDist p q
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  by_cases hbig : 1 ≤ d
  · have h1 : |w p.1 p.2| ≤ Kw := hpw hp
    have h2 : |w q.1 q.2| ≤ Kw := hpw hq
    have hd_rpow : (1 : ℝ) ≤ d ^ (1 / 2 : ℝ) := Real.one_le_rpow hbig (by norm_num)
    calc |w p.1 p.2 - w q.1 q.2| ≤ 2 * Kw := (abs_sub _ _).trans (by linarith)
      _ ≤ L * 1 := by dsimp [L]; linarith [le_max_right (Kx + Kt * max 1 (Real.sqrt (t₂ - t₁))) (2 * Kw)]
      _ ≤ L * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hd_rpow hL
  · push Not at hbig
    have hd_le : d ≤ d ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le hd_nn with h0 | hd_pos
      · rw [← h0]; norm_num
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hd_pos hbig.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simpa [Real.rpow_one] using h1
    have hmvt := mvt_box_diff (B := B) rfl
      (fun r hr => ⟨hw.has_dx r (hB_sub hr), hpx hr⟩)
      (fun r hr => ⟨hw.has_dt r (hB_sub hr), hpt hr⟩) hp hq
    have hdt_le : |p.2 - q.2| ≤ Real.sqrt (t₂ - t₁) * Real.sqrt |p.2 - q.2| := by
      have hlen : |p.2 - q.2| ≤ t₂ - t₁ := abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
      have hs : Real.sqrt |p.2 - q.2| ≤ Real.sqrt (t₂ - t₁) := Real.sqrt_le_sqrt hlen
      conv_lhs => rw [← Real.mul_self_sqrt (abs_nonneg (p.2 - q.2))]
      exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    have h1 : |p.1 - q.1| ≤ d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have h2 : Real.sqrt |p.2 - q.2| ≤ d := le_add_of_nonneg_left (abs_nonneg _)
    have h_m : |p.2 - q.2| ≤ max 1 (Real.sqrt (t₂ - t₁)) * d :=
      hdt_le.trans (mul_le_mul (le_max_right _ _) h2 (Real.sqrt_nonneg _) (by positivity))
    calc |w p.1 p.2 - w q.1 q.2| ≤ Kx * d + Kt * (max 1 (Real.sqrt (t₂ - t₁)) * d) := by
          nlinarith [abs_nonneg (dx w px.1 px.2), abs_nonneg (dt w pt.1 pt.2)]
      _ = (Kx + Kt * max 1 (Real.sqrt (t₂ - t₁))) * d := by ring
      _ ≤ L * d ^ (1 / 2 : ℝ) := mul_le_mul (le_max_left _ _) hd_le hd_nn hL

lemma d3_barriers_local {P : EquationData} {ε : ℝ} {α β : Field}
    (hb : OrderedBarrierPair P ε α β) :
    D3LocalHolder P α ∧ D3LocalHolder P β :=
  ⟨d3_parabolicC21_local_holder hb.parabolic_lower, d3_parabolicC21_local_holder hb.parabolic_upper⟩

end Rev129PeriodicTransmission
