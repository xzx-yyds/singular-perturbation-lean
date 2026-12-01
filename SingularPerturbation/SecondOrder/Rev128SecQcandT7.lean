import SingularPerturbation.SecondOrder.Rev128SecQcandT6

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem exists_V2fun_psi_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d) (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
      |V2fun P φm φp p₀ side (ξ, t)|
        ≤ (M₀ + M₁ * (1 + |ξ|) ^ 2)
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by
  obtain ⟨Mv₀, Mv₁, hMv₀, hMv₁, hV1⟩ :=
    exists_V1fun_psi_bound (p₀ := p₀) i hq hq' hgap hd hr htube hPhi
  obtain ⟨Cv, κv, hCv, hκv, hv1t⟩ := exists_QcandField_t_tail (p₀ := p₀) i
  obtain ⟨B2, hB2, hB2d⟩ := p0_deriv2_bound i (contDiff_p0 i)
  obtain ⟨Cm, hCm, hrm⟩ := exists_ratio i hq hq' hgap .minus
  obtain ⟨Cp, hCp, hrp⟩ := exists_ratio i hq hq' hgap .plus
  obtain ⟨Mf2m, hMf2m0, hMf2bm⟩ := exists_outer_deriv2_bound i .minus
  obtain ⟨Mf2p, hMf2p0, hMf2bp⟩ := exists_outer_deriv2_bound i .plus
  set Mf2 : ℝ := max Mf2m Mf2p with hMf2def
  have hMf20 : 0 ≤ Mf2 := le_trans hMf2m0 (le_max_left _ _)
  set κe : ℝ := min Cm Cp with hκedef
  have hκe0 : 0 < κe := lt_min hCm hCp

  have hV1b : ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
      |V1fun P φm φp p₀ side (ξ, t)| ≤ Cv := by
    intro sd ξ t hξ
    have h := hv1t sd ξ t hξ
    have h2 : Real.exp (-κv * |ξ|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := abs_nonneg ξ; nlinarith [hκv])
    calc |V1fun P φm φp p₀ sd (ξ, t)|
        = |deriv (fun r => QcandField P φm φp p₀ sd ξ r) t| := by
          rw [V1fun_eq_deriv (p₀ := p₀) i sd hξ]
      _ ≤ Cv * Real.exp (-κv * |ξ|) := h
      _ ≤ Cv * 1 := mul_le_mul_of_nonneg_left h2 hCv.le
      _ = Cv := mul_one Cv
  have rot1 : ∀ (t u : ℝ), phiTrace P φm φp .minus t < u → u ≤ pmTrace P φm φp .minus t →
      κe * (u - phiTrace P φm φp .minus t)
        ≤ Diplom.FF (famCoeff P .minus t) (phiTrace P φm φp .minus t) u :=
    fun t u h1 h2 => ratio_mono (min_le_left _ _) (hrm t u h1 h2) h1
  have rot2 : ∀ (t u : ℝ), phiTrace P φm φp .plus t < u → u ≤ pmTrace P φm φp .plus t →
      κe * (u - phiTrace P φm φp .plus t)
        ≤ Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t) u :=
    fun t u h1 h2 => ratio_mono (min_le_right _ _) (hrp t u h1 h2) h1
  have hzero : ∀ t : ℝ, |p₀ t - p₀ t| < min r (min (q / 2) (q' / 2)) := by
    intro t
    rw [sub_self, abs_zero]
    exact lt_min hr (lt_min (by linarith) (by linarith))

  have hQm : ∀ (a b : ℝ), a ∈ layerDomain .minus →
      |QcandCurve P φm φp p₀ .minus a b|
        ≤ (1 / κe) * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) a b (p₀ b)| := by
    intro a b hb
    have hp : 0 < familyXi (layerDomain .minus) (Q0cand P φm φp .minus) a b (p₀ b) :=
      familyXi_Q0cand_pos i hq hq' hgap htube (hzero b) .minus hb
    have h := Q0cand_abs_le_of_ratio i .minus hκe0 rot1 hq hq' hgap htube b (p₀ b) (hzero b) a hb
    calc |QcandCurve P φm φp p₀ .minus a b| = |Q0cand P φm φp .minus a b (p₀ b)| := rfl
      _ ≤ familyXi (layerDomain .minus) (Q0cand P φm φp .minus) a b (p₀ b) / κe := by
          rw [le_div_iff₀ hκe0, mul_comm]
          exact h
      _ = (1 / κe) * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) a b (p₀ b)| := by
          rw [abs_of_pos hp]; ring
  have hQp : ∀ (a b : ℝ), a ∈ layerDomain .plus →
      |QcandCurve P φm φp p₀ .plus a b|
        ≤ (1 / κe) * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) a b (p₀ b)| := by
    intro a b hb
    have hp : 0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) a b (p₀ b) :=
      familyXi_Q0cand_pos i hq hq' hgap htube (hzero b) .plus hb
    have h := Q0cand_abs_le_of_ratio i .plus hκe0 rot2 hq hq' hgap htube b (p₀ b) (hzero b) a hb
    calc |QcandCurve P φm φp p₀ .plus a b| = |Q0cand P φm φp .plus a b (p₀ b)| := rfl
      _ ≤ familyXi (layerDomain .plus) (Q0cand P φm φp .plus) a b (p₀ b) / κe := by
          rw [le_div_iff₀ hκe0, mul_comm]
          exact h
      _ = (1 / κe) * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) a b (p₀ b)| := by
          rw [abs_of_pos hp]; ring

  obtain ⟨C2m, hC2m0, hC2m⟩ := exists_R2_bound (p₀ := p₀) i .minus
    (M₀ := Mv₀) (M₁ := Mv₁) (Cv := Cv) (κQ := 1 / κe) hMv₀ hMv₁ hCv.le (by positivity)
    (fun a b hb => hV1 .minus a b hb) (fun a b hb => hV1b .minus a b hb) hQm
  obtain ⟨C2p, hC2p0, hC2p⟩ := exists_R2_bound (p₀ := p₀) i .plus
    (M₀ := Mv₀) (M₁ := Mv₁) (Cv := Cv) (κQ := 1 / κe) hMv₀ hMv₁ hCv.le (by positivity)
    (fun a b hb => hV1 .plus a b hb) (fun a b hb => hV1b .plus a b hb) hQp
  set MR : ℝ := max C2m C2p with hMRdef
  have hMR0 : 0 ≤ MR := le_trans hC2m0 (le_max_left _ _)
  refine ⟨(B2 + Mf2) / d, MR, by positivity, hMR0, ?_⟩

  have hsideM : ∀ (ξ t : ℝ), ξ ∈ layerDomain .minus →
      |V2fun P φm φp p₀ .minus (ξ, t)|
        ≤ ((B2 + Mf2) / d + MR * (1 + |ξ|) ^ 2)
            * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) ξ t (p₀ t)| := by
    intro ξ t hξ
    have hpr : |p₀ t - p₀ t| < r := by simpa using hr
    have hlo := (htube t (p₀ t) hpr).1
    have hhi := (htube t (p₀ t) hpr).2
    have hψpos : ∀ s ∈ Iic (0 : ℝ),
        0 < familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t) :=
      fun s hs => familyXi_Q0cand_pos i hq hq' hgap htube (hzero t) .minus hs
    have hRle : ∀ s ∈ Iic (0 : ℝ),
        |R2fun P φm φp p₀ .minus s t|
          ≤ MR * (1 + |s|) ^ 1
              * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t)| := by
      intro s hs
      refine (hC2m s t hs).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (abs_nonneg _)
    have hdv : ∀ s ∈ Iic (0 : ℝ),
        HasDerivWithinAt (fun y => V2fun P φm φp p₀ .minus (y, t))
          (Acoef P φm φp p₀ .minus s t * V2fun P φm φp p₀ .minus (s, t)
            + R2fun P φm φp p₀ .minus s t) (Iic 0) s :=
      fun s hs => V2fun_xi_ode' (p₀ := p₀) i .minus hr htube hs
    have hdψ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt
        (fun y => familyXi (layerDomain .minus) (Q0cand P φm φp .minus) y t (p₀ t))
        (coefPair P .minus (outer φm φp .minus (P.x0 t) t
            + Q0cand P φm φp .minus s t (p₀ t), t)
          * familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t (p₀ t)) (Iic 0) s := by
      intro s hs
      have hx := (Q0cand_familyClass i htube .minus).has_xixi s t (p₀ t) hs hpr
      have hode := Q0cand_ode i .minus s t (p₀ t) hs hlo hhi
      rw [hode] at hx
      have hamp := Q0cand_amp_mem i (side := .minus) hlo hhi hs
      have hA : sideA P .minus (outer φm φp .minus (P.x0 t) t
            + Q0cand P φm φp .minus s t (p₀ t)) (P.x0 t) t 0
          = coefPair P .minus (outer φm φp .minus (P.x0 t) t
              + Q0cand P φm φp .minus s t (p₀ t), t) := by
        rw [coefPair_eq_sideCoeff P .minus (Ioo_subset_Icc_self hamp)]
        exact (sideCoeff_eq_sideA (Ioo_subset_Icc_self hamp)).symm
      rw [hA] at hx
      exact hx
    have hM0' : |V2fun P φm φp p₀ .minus (0, t)|
        ≤ ((B2 + Mf2) / d)
            * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t (p₀ t)| := by
      have hIV : |V2fun P φm φp p₀ .minus (0, t)| ≤ B2 + Mf2 := by
        rw [V2fun_zero_eq (p₀ := p₀) i .minus t]
        exact (abs_sub _ _).trans
          (add_le_add (hB2d t) (le_trans (hMf2bm t) (le_max_left _ _)))
      have hΦ := hPhi .minus t (p₀ t) hpr
      have hψ0pos : 0 < familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t (p₀ t) :=
        lt_of_lt_of_le hd hΦ
      have h3 : (B2 + Mf2) / d * d = B2 + Mf2 := by field_simp
      rw [abs_of_pos hψ0pos]
      refine hIV.trans ?_
      calc B2 + Mf2 = (B2 + Mf2) / d * d := h3.symm
        _ ≤ (B2 + Mf2) / d * familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t (p₀ t) :=
            mul_le_mul_of_nonneg_left hΦ (by positivity)
    have hres := abs_ratio_le_of_ode_within (k := 1)
      (M₀ := (B2 + Mf2) / d) (M₁ := MR) hdv hdψ
      (R2fun_continuousOn (p₀ := p₀) i .minus hr htube t)
      (ne_of_gt (hψpos 0 (mem_Iic.mpr le_rfl))) (fun s hs => ne_of_gt (hψpos s hs))
      hM0' hMR0 (fun s hs => hRle s hs) ξ hξ
    simpa only [show (1 : ℕ) + 1 = 2 from rfl] using hres

  have hsideP : ∀ (ξ t : ℝ), ξ ∈ layerDomain .plus →
      |V2fun P φm φp p₀ .plus (ξ, t)|
        ≤ ((B2 + Mf2) / d + MR * (1 + |ξ|) ^ 2)
            * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) ξ t (p₀ t)| := by
    intro ξ t hξ
    have hpr : |p₀ t - p₀ t| < r := by simpa using hr
    have hlo := (htube t (p₀ t) hpr).1
    have hhi := (htube t (p₀ t) hpr).2
    have hψpos' : ∀ s ∈ Ici (0 : ℝ),
        0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t (p₀ t) :=
      fun s hs => familyXi_Q0cand_pos i hq hq' hgap htube (hzero t) .plus hs
    have hdv : ∀ s ∈ Iic (0 : ℝ),
        HasDerivWithinAt (fun y => V2fun P φm φp p₀ .plus (-y, t))
          ((-Acoef P φm φp p₀ .plus (-s) t) * V2fun P φm φp p₀ .plus (-s, t)
            + (-R2fun P φm φp p₀ .plus (-s) t)) (Iic 0) s := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by have h0 : s ≤ 0 := hs; linarith
      have hbase := V2fun_xi_ode' (p₀ := p₀) i .plus hr htube (t := t) hs'
      have hrefl := hasDerivWithinAt_neg_comp_neg hbase
      refine hrefl.congr_deriv ?_
      ring
    have hdψ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt
        (fun y => familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-y) t (p₀ t))
        ((-coefPair P .plus (outer φm φp .plus (P.x0 t) t
            + Q0cand P φm φp .plus (-s) t (p₀ t), t))
          * familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t (p₀ t)) (Iic 0) s := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by have h0 : s ≤ 0 := hs; linarith
      have hx := (Q0cand_familyClass i htube .plus).has_xixi (-s) t (p₀ t) hs' hpr
      have hode := Q0cand_ode i .plus (-s) t (p₀ t) hs' hlo hhi
      rw [hode] at hx
      have hamp := Q0cand_amp_mem i (side := .plus) hlo hhi hs'
      have hA : sideA P .plus (outer φm φp .plus (P.x0 t) t
            + Q0cand P φm φp .plus (-s) t (p₀ t)) (P.x0 t) t 0
          = coefPair P .plus (outer φm φp .plus (P.x0 t) t
              + Q0cand P φm φp .plus (-s) t (p₀ t), t) := by
        rw [coefPair_eq_sideCoeff P .plus (Ioo_subset_Icc_self hamp)]
        exact (sideCoeff_eq_sideA (Ioo_subset_Icc_self hamp)).symm
      rw [hA] at hx
      have hrefl := hasDerivWithinAt_neg_comp_neg hx
      refine hrefl.congr_deriv ?_
      ring
    have hM0' : |V2fun P φm φp p₀ .plus (0, t)|
        ≤ ((B2 + Mf2) / d)
            * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t (p₀ t)| := by
      have hIV : |V2fun P φm φp p₀ .plus (0, t)| ≤ B2 + Mf2 := by
        rw [V2fun_zero_eq (p₀ := p₀) i .plus t]
        exact (abs_sub _ _).trans
          (add_le_add (hB2d t) (le_trans (hMf2bp t) (le_max_right _ _)))
      have hΦ := hPhi .plus t (p₀ t) hpr
      have hψ0pos : 0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t (p₀ t) :=
        lt_of_lt_of_le hd hΦ
      have h3 : (B2 + Mf2) / d * d = B2 + Mf2 := by field_simp
      rw [abs_of_pos hψ0pos]
      refine hIV.trans ?_
      calc B2 + Mf2 = (B2 + Mf2) / d * d := h3.symm
        _ ≤ (B2 + Mf2) / d * familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t (p₀ t) :=
            mul_le_mul_of_nonneg_left hΦ (by positivity)
    have hRcP : ContinuousOn (fun s => -R2fun P φm φp p₀ .plus (-s) t) (Iic (0 : ℝ)) := by
      have h0 := R2fun_continuousOn (p₀ := p₀) i .plus hr htube t
      have hmap : MapsTo (fun y : ℝ => -y) (Iic 0) (Ici 0) := fun y hy => by
        simp only [mem_Iic, mem_Ici] at hy ⊢
        linarith
      exact (h0.comp continuous_neg.continuousOn hmap).neg
    have hRle' : ∀ s ∈ Iic (0 : ℝ),
        |(-R2fun P φm φp p₀ .plus (-s) t)|
        ≤ MR * (1 + |s|) ^ 1
            * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t (p₀ t)| := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by have h0 : s ≤ 0 := hs; linarith
      have h : |R2fun P φm φp p₀ .plus (-s) t|
          ≤ C2p * (1 + |s|) ^ 1
              * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t (p₀ t)| := by
        simpa only [abs_neg] using hC2p (-s) t hs'
      rw [abs_neg]
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg _)
    have hψposP : ∀ s ∈ Iic (0 : ℝ),
        0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t (p₀ t) := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by have h0 : s ≤ 0 := hs; linarith
      exact hψpos' (-s) hs'
    have hres := abs_ratio_le_of_ode_within (k := 1)
      (M₀ := (B2 + Mf2) / d) (M₁ := MR) hdv hdψ hRcP
      (by simpa only [neg_zero] using ne_of_gt (hψposP 0 (mem_Iic.mpr le_rfl)))
      (fun s hs => by simpa only [neg_zero] using ne_of_gt (hψposP s hs))
      (by simpa only [neg_zero] using hM0') hMR0
      (fun s hs => by simpa only [abs_neg] using hRle' s hs) (-ξ)
      (mem_Iic.mpr (by have hs0 : (0 : ℝ) ≤ ξ := hξ; linarith))
    simpa only [show (1 : ℕ) + 1 = 2 from rfl, neg_neg, abs_neg] using hres
  intro side ξ t hξ
  cases side
  · exact hsideM ξ t hξ
  · exact hsideP ξ t hξ
theorem exists_QcandField_tt_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
        |V2fun P φm φp p₀ side (ξ, t)| ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨q, q', d, r, hq, hq', hgap, hd, hr, htube, hPhi⟩ := exists_layer_tail_data i
  obtain ⟨M₀, M₁, hM₀, hM₁, hV2⟩ := exists_V2fun_psi_bound (p₀ := p₀) i hq hq' hgap hd hr htube hPhi
  obtain ⟨Cψ, κψ, hCψ, hκψ, hψt⟩ := exists_Q0cand_deriv_tail i hq hq' hgap
  obtain ⟨Cp, hCp, hpe⟩ := pow_mul_exp_abs_le hκψ 2
  have hz0 : ∀ t : ℝ, |p₀ t - p₀ t| < min (q / 2) (q' / 2) := by
    intro t
    rw [sub_self, abs_zero]
    exact lt_min (by linarith) (by linarith)
  refine ⟨(M₀ + M₁) * Cψ * Cp + 1, κψ / 2, by positivity, half_pos hκψ, ?_⟩
  intro side ξ t hξ
  have hpr : |p₀ t - p₀ t| < r := by simpa using hr
  have hlo := (htube t (p₀ t) hpr).1
  have hhi := (htube t (p₀ t) hpr).2
  have hψtail : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|
      ≤ Cψ * Real.exp (-κψ * |ξ|) := by
    have hde : familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)
        = deriv (fun y => Q0cand P φm φp side y t (p₀ t)) ξ := by
      have h1 := derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff side hξ)
        (Q0slice_xi_hasDerivAt i side hξ ⟨hlo, hhi⟩)
      show derivWithin (fun z => Q0cand P φm φp side z t (p₀ t)) (layerDomain side) ξ = _
      rw [h1]
    rw [hde]
    exact hψt side t ξ (p₀ t) hξ (hz0 t)
  have h1ξ : (1 : ℝ) ≤ (1 + |ξ|) ^ 2 := by
    have h0 : (0 : ℝ) ≤ |ξ| := abs_nonneg ξ
    nlinarith [h0, sq_nonneg (1 + |ξ|)]
  have hbig : M₀ + M₁ * (1 + |ξ|) ^ 2 ≤ (M₀ + M₁) * (1 + |ξ|) ^ 2 := by
    have hA : M₀ ≤ M₀ * (1 + |ξ|) ^ 2 := le_mul_of_one_le_right hM₀ h1ξ
    nlinarith [hA, le_refl (M₁ * (1 + |ξ|) ^ 2)]
  have hnn : (0 : ℝ) ≤ (M₀ + M₁) * Cψ := by positivity
  calc |V2fun P φm φp p₀ side (ξ, t)|
      ≤ (M₀ + M₁ * (1 + |ξ|) ^ 2)
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := hV2 side ξ t hξ
    _ ≤ ((M₀ + M₁) * (1 + |ξ|) ^ 2) * (Cψ * Real.exp (-κψ * |ξ|)) :=
        mul_le_mul hbig hψtail (abs_nonneg _) (by positivity)
    _ = (M₀ + M₁) * Cψ * ((1 + |ξ|) ^ 2 * Real.exp (-κψ * |ξ|)) := by ring
    _ ≤ (M₀ + M₁) * Cψ * (Cp * Real.exp (-(κψ / 2) * |ξ|)) :=
        mul_le_mul_of_nonneg_left (hpe ξ) hnn
    _ = ((M₀ + M₁) * Cψ * Cp) * Real.exp (-(κψ / 2) * |ξ|) := by ring
    _ ≤ (((M₀ + M₁) * Cψ * Cp) + 1) * Real.exp (-(κψ / 2) * |ξ|) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith
theorem exists_R2_tail_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
      |R2fun P φm φp p₀ side ξ t|
        ≤ C2 * (1 + |ξ|) ^ 1
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by
  obtain ⟨q, q', d, r, hq, hq', hgap, hd, hr, htube, hPhi⟩ := exists_layer_tail_data i
  obtain ⟨Mv₀, Mv₁, hMv₀, hMv₁, hV1⟩ :=
    exists_V1fun_psi_bound (p₀ := p₀) i hq hq' hgap hd hr htube hPhi
  obtain ⟨Cv, κv, hCv, hκv, hv1t⟩ := exists_QcandField_t_tail (p₀ := p₀) i
  obtain ⟨Cm, hCm, hrm⟩ := exists_ratio i hq hq' hgap .minus
  obtain ⟨Cp, hCp, hrp⟩ := exists_ratio i hq hq' hgap .plus
  set κe : ℝ := min Cm Cp with hκedef
  have hκe0 : 0 < κe := lt_min hCm hCp
  have hV1b : ∀ (sd : Side) (ξ t : ℝ), ξ ∈ layerDomain sd →
      |V1fun P φm φp p₀ sd (ξ, t)| ≤ Cv := by
    intro sd ξ t hξ
    have h := hv1t sd ξ t hξ
    have h2 : Real.exp (-κv * |ξ|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := abs_nonneg ξ; nlinarith [hκv])
    calc |V1fun P φm φp p₀ sd (ξ, t)|
        = |deriv (fun r' => QcandField P φm φp p₀ sd ξ r') t| := by
          rw [V1fun_eq_deriv (p₀ := p₀) i sd hξ]
      _ ≤ Cv * Real.exp (-κv * |ξ|) := h
      _ ≤ Cv * 1 := mul_le_mul_of_nonneg_left h2 hCv.le
      _ = Cv := mul_one Cv
  have rot1 : ∀ (t u : ℝ), phiTrace P φm φp .minus t < u → u ≤ pmTrace P φm φp .minus t →
      κe * (u - phiTrace P φm φp .minus t)
        ≤ Diplom.FF (famCoeff P .minus t) (phiTrace P φm φp .minus t) u :=
    fun t u h1 h2 => ratio_mono (min_le_left _ _) (hrm t u h1 h2) h1
  have rot2 : ∀ (t u : ℝ), phiTrace P φm φp .plus t < u → u ≤ pmTrace P φm φp .plus t →
      κe * (u - phiTrace P φm φp .plus t)
        ≤ Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t) u :=
    fun t u h1 h2 => ratio_mono (min_le_right _ _) (hrp t u h1 h2) h1
  have hzero : ∀ t : ℝ, |p₀ t - p₀ t| < min r (min (q / 2) (q' / 2)) := by
    intro t
    rw [sub_self, abs_zero]
    exact lt_min hr (lt_min (by linarith) (by linarith))
  have hQ : ∀ (sd : Side) (a b : ℝ), a ∈ layerDomain sd →
      |QcandCurve P φm φp p₀ sd a b|
        ≤ (1 / κe) * |familyXi (layerDomain sd) (Q0cand P φm φp sd) a b (p₀ b)| := by
    intro sd a b hb
    have hp : 0 < familyXi (layerDomain sd) (Q0cand P φm φp sd) a b (p₀ b) :=
      familyXi_Q0cand_pos i hq hq' hgap htube (hzero b) sd hb
    have h : κe * |Q0cand P φm φp sd a b (p₀ b)|
        ≤ familyXi (layerDomain sd) (Q0cand P φm φp sd) a b (p₀ b) := by
      cases sd
      · exact Q0cand_abs_le_of_ratio i .minus hκe0 rot1 hq hq' hgap htube b (p₀ b) (hzero b) a hb
      · exact Q0cand_abs_le_of_ratio i .plus hκe0 rot2 hq hq' hgap htube b (p₀ b) (hzero b) a hb
    calc |QcandCurve P φm φp p₀ sd a b| = |Q0cand P φm φp sd a b (p₀ b)| := rfl
      _ ≤ familyXi (layerDomain sd) (Q0cand P φm φp sd) a b (p₀ b) / κe := by
          rw [le_div_iff₀ hκe0, mul_comm]
          exact h
      _ = (1 / κe) * |familyXi (layerDomain sd) (Q0cand P φm φp sd) a b (p₀ b)| := by
          rw [abs_of_pos hp]; ring
  obtain ⟨C2m, hC2m0, hC2m⟩ := exists_R2_bound (p₀ := p₀) i .minus
    (M₀ := Mv₀) (M₁ := Mv₁) (Cv := Cv) (κQ := 1 / κe) hMv₀ hMv₁ hCv.le (by positivity)
    (fun a b hb => hV1 .minus a b hb) (fun a b hb => hV1b .minus a b hb)
    (fun a b hb => hQ .minus a b hb)
  obtain ⟨C2p, hC2p0, hC2p⟩ := exists_R2_bound (p₀ := p₀) i .plus
    (M₀ := Mv₀) (M₁ := Mv₁) (Cv := Cv) (κQ := 1 / κe) hMv₀ hMv₁ hCv.le (by positivity)
    (fun a b hb => hV1 .plus a b hb) (fun a b hb => hV1b .plus a b hb)
    (fun a b hb => hQ .plus a b hb)
  refine ⟨max C2m C2p, le_trans hC2m0 (le_max_left _ _), ?_⟩
  intro sd ξ t hξ
  cases sd
  · exact (hC2m ξ t hξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (abs_nonneg _))
  · exact (hC2p ξ t hξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg _))
theorem V1xi_eq_psi_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {r : ℝ}
    (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    V1xi P φm φp p₀ side (ξ, t)
      = deriv (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s (p₀ s)) t := by
  have ht := i.tr.in_interval t
  have hamp : outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t (p₀ t)
      ∈ Ioo P.stateLo P.stateHi := Q0cand_amp_mem i ht.1 ht.2 hξ
  have hfam : familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t (p₀ t)
      = Acoef P φm φp p₀ side ξ t * familyP (Q0cand P φm φp side) ξ t (p₀ t) := by
    rw [familyXi_familyP_Q0cand i side t ⟨ht.1, ht.2⟩ hξ]
    have haux : sideA P side (outer φm φp side (P.x0 t) t
          + Q0cand P φm φp side ξ t (p₀ t)) (P.x0 t) t 0 = Acoef P φm φp p₀ side ξ t := by
      rw [Acoef_eq_q0At, q0At, q0W, coefPair_eq_sideCoeff P side (Ioo_subset_Icc_self hamp)]
      exact (sideCoeff_eq_sideA (Ioo_subset_Icc_self hamp)).symm
    rw [haux]
  rw [(familyXi_Q0cand_hasDerivAt_t (p₀ := p₀) i side hr htube hξ).deriv,
    (V1xi_eq_ode (p₀ := p₀) i side hr htube hξ), hfam]
  simp only [q0Wxi, Acoef_eq_q0At, V1fun]
  ring
theorem V2fun_xi_eq_psi_tt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {r : ℝ}
    (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    deriv (fun s => deriv (fun u => familyXi (layerDomain side) (Q0cand P φm φp side) ξ u (p₀ u))
        s) t
      = Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t)
        + R2fun P φm φp p₀ side ξ t := by
  have hfun : (fun u => deriv (fun v => familyXi (layerDomain side) (Q0cand P φm φp side) ξ v
        (p₀ v)) u) = fun u => V1xi P φm φp p₀ side (ξ, u) :=
    funext (fun u => (V1xi_eq_psi_t (p₀ := p₀) i side hr htube hξ).symm)
  rw [hfun, ← V2fun_xi_value (p₀ := p₀) i side hξ]
  have hu := layerDomain_uniqueDiff side hξ
  have hd2 : DifferentiableAt ℝ (V2fun P φm φp p₀ side) (ξ, t) :=
    (V2fun_contDiffAt_one (p₀ := p₀) i side (t := t) hξ).differentiableAt (by norm_num)
  have hamb : HasDerivAt (fun s => V2fun P φm φp p₀ side (s, t))
      ((fderiv ℝ (V2fun P φm φp p₀ side) (ξ, t)) (1, 0)) ξ :=
    hd2.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) (x := ξ)
      ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ t))
  have hone : deriv (fun s => V2fun P φm φp p₀ side (s, t)) ξ
      = (fderiv ℝ (V2fun P φm φp p₀ side) (ξ, t)) (1, 0) := hamb.deriv
  have hdw := (V2fun_xi_ode' (p₀ := p₀) i side hr htube (t := t) hξ).derivWithin hu
  rw [derivWithin_eq_deriv_of_hasDerivAt hu hamb] at hdw
  rw [← hone]
  exact hdw
theorem exists_Acoef_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ MA : ℝ, 0 ≤ MA ∧ ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
      |Acoef P φm φp p₀ side ξ t| ≤ MA := by
  obtain ⟨MAm, hMAm0, hMAbm⟩ := exists_coef_value_bound i .minus
  obtain ⟨MAp, hMAp0, hMApb⟩ := exists_coef_value_bound i .plus
  refine ⟨max MAm MAp, le_trans hMAm0 (le_max_left _ _), ?_⟩
  intro side ξ t hξ
  have hamp : AcoefW P φm φp p₀ side ξ t ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i (i.tr.in_interval t).1 (i.tr.in_interval t).2 hξ
  have hIcc := Ioo_subset_Icc_self hamp
  have haux : Acoef P φm φp p₀ side ξ t
      = sideA P side (AcoefW P φm φp p₀ side ξ t) (P.x0 t) t 0 := by
    show coefPair P side (AcoefW P φm φp p₀ side ξ t, t)
      = sideA P side (AcoefW P φm φp p₀ side ξ t) (P.x0 t) t 0
    rw [coefPair_eq_sideCoeff P side hIcc]
    exact sideCoeff_eq_sideA hIcc
  rw [haux]
  cases side
  · exact (hMAbm t _ hIcc).trans (le_max_left _ _)
  · exact (hMApb t _ hIcc).trans (le_max_right _ _)
theorem exists_familyXi_Q0cand_tt_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (ξ t : ℝ), ξ ∈ layerDomain side →
        |deriv (fun s => deriv (fun u =>
            familyXi (layerDomain side) (Q0cand P φm φp side) ξ u (p₀ u)) s) t|
          ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨q, q', d, r, hq, hq', hgap, hd, hr, htube, hPhi⟩ := exists_layer_tail_data i
  obtain ⟨M₀, M₁, hM₀, hM₁, hV2⟩ := exists_V2fun_psi_bound (p₀ := p₀) i hq hq' hgap hd hr htube hPhi
  obtain ⟨C2, hC20, hC2⟩ := exists_R2_tail_bound (p₀ := p₀) i
  obtain ⟨MA, hMA0, hMA⟩ := exists_Acoef_bound (p₀ := p₀) i
  obtain ⟨Cψ, κψ, hCψ, hκψ, hψt⟩ := exists_Q0cand_deriv_tail i hq hq' hgap
  obtain ⟨Cp, hCp, hpe⟩ := pow_mul_exp_abs_le hκψ 2
  have hz0 : ∀ t : ℝ, |p₀ t - p₀ t| < min (q / 2) (q' / 2) := by
    intro t
    rw [sub_self, abs_zero]
    exact lt_min (by linarith) (by linarith)
  refine ⟨(((MA * (M₀ + M₁) + C2) * Cψ) * Cp) + 1, κψ / 2, by positivity,
    half_pos hκψ, ?_⟩
  intro side ξ t hξ
  have hpr : |p₀ t - p₀ t| < r := by simpa using hr
  have hlo := (htube t (p₀ t) hpr).1
  have hhi := (htube t (p₀ t) hpr).2
  have hψtail : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|
      ≤ Cψ * Real.exp (-κψ * |ξ|) := by
    have hde : familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)
        = deriv (fun y => Q0cand P φm φp side y t (p₀ t)) ξ := by
      have h1 := derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff side hξ)
        (Q0slice_xi_hasDerivAt i side hξ ⟨hlo, hhi⟩)
      show derivWithin (fun z => Q0cand P φm φp side z t (p₀ t)) (layerDomain side) ξ = _
      rw [h1]
    rw [hde]
    exact hψt side t ξ (p₀ t) hξ (hz0 t)

  have hcomb : |Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t)
      + R2fun P φm φp p₀ side ξ t|
      ≤ (MA * (M₀ + M₁) + C2) * (1 + |ξ|) ^ 2
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by
    have hx0 : (0 : ℝ) ≤ |ξ| := abs_nonneg ξ
    have h1ξ0 : (1 : ℝ) ≤ 1 + |ξ| := by linarith
    have hsq : (1 + |ξ|) ≤ (1 + |ξ|) ^ 2 := by
      have h := mul_nonneg (show (0 : ℝ) ≤ 1 + |ξ| by linarith)
        (show (0 : ℝ) ≤ 1 + |ξ| - 1 by linarith)
      nlinarith [h, sq_nonneg (1 + |ξ|)]
    have hψnn : (0 : ℝ) ≤ |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| :=
      abs_nonneg _
    have hA1 : M₀ + M₁ * (1 + |ξ|) ^ 2 ≤ (M₀ + M₁) * (1 + |ξ|) ^ 2 := by
      have hA2 : M₀ ≤ M₀ * (1 + |ξ|) ^ 2 := le_mul_of_one_le_right hM₀ (by nlinarith [h1ξ0, sq_nonneg (1 + |ξ|)])
      nlinarith [hA2, le_refl (M₁ * (1 + |ξ|) ^ 2)]
    have h1 : |Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t)|
        ≤ MA * ((M₀ + M₁ * (1 + |ξ|) ^ 2)
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|) := by
      rw [abs_mul]
      exact mul_le_mul (hMA side ξ t hξ) (hV2 side ξ t hξ) (abs_nonneg _) hMA0
    have h2 : |R2fun P φm φp p₀ side ξ t|
        ≤ C2 * ((1 + |ξ|) ^ 2
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|) := by
      refine (hC2 side ξ t hξ).trans ?_
      calc C2 * (1 + |ξ|) ^ 1
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|
          = C2 * ((1 + |ξ|)
              * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|) := by
            rw [pow_one]; ring
        _ ≤ C2 * ((1 + |ξ|) ^ 2
              * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|) := by
            refine mul_le_mul_of_nonneg_left ?_ hC20
            exact mul_le_mul_of_nonneg_right hsq hψnn
    refine (abs_add_le (Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t))
      (R2fun P φm φp p₀ side ξ t)).trans ((add_le_add h1 h2).trans ?_)
    calc MA * ((M₀ + M₁ * (1 + |ξ|) ^ 2)
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
        + C2 * ((1 + |ξ|) ^ 2
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
        = (MA * (M₀ + M₁ * (1 + |ξ|) ^ 2) + C2 * (1 + |ξ|) ^ 2)
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by ring
      _ ≤ (MA * ((M₀ + M₁) * (1 + |ξ|) ^ 2) + C2 * (1 + |ξ|) ^ 2)
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by
          refine mul_le_mul_of_nonneg_right ?_ hψnn
          have := mul_le_mul_of_nonneg_left hA1 hMA0
          linarith
      _ = ((MA * (M₀ + M₁) + C2) * (1 + |ξ|) ^ 2)
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by ring
  have hnn : (0 : ℝ) ≤ (MA * (M₀ + M₁) + C2) * Cψ := by positivity
  calc |deriv (fun s => deriv (fun u =>
        familyXi (layerDomain side) (Q0cand P φm φp side) ξ u (p₀ u)) s) t|
      = |Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t)
          + R2fun P φm φp p₀ side ξ t| := by
        rw [V2fun_xi_eq_psi_tt (p₀ := p₀) i side hr htube hξ]
    _ ≤ (MA * (M₀ + M₁) + C2) * (1 + |ξ|) ^ 2
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := hcomb
    _ ≤ ((MA * (M₀ + M₁) + C2) * (1 + |ξ|) ^ 2) * (Cψ * Real.exp (-κψ * |ξ|)) :=
        mul_le_mul_of_nonneg_left hψtail (by positivity)
    _ = (MA * (M₀ + M₁) + C2) * Cψ * ((1 + |ξ|) ^ 2 * Real.exp (-κψ * |ξ|)) := by ring
    _ ≤ (MA * (M₀ + M₁) + C2) * Cψ * (Cp * Real.exp (-(κψ / 2) * |ξ|)) :=
        mul_le_mul_of_nonneg_left (hpe ξ) hnn
    _ = (((MA * (M₀ + M₁) + C2) * Cψ) * Cp) * Real.exp (-(κψ / 2) * |ξ|) := by ring
    _ ≤ ((((MA * (M₀ + M₁) + C2) * Cψ) * Cp) + 1) * Real.exp (-(κψ / 2) * |ξ|) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith
end Rev128SecondOrderBarrier
