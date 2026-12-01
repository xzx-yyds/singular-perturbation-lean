import SingularPerturbation.SecondOrder.Rev128SecQcandT5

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
noncomputable def R2fun (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side)
    (ξ t : ℝ) : ℝ :=
  (coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
      * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
    + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t)) * V1fun P φm φp p₀ side (ξ, t)
  + deriv (fun s => q0R P φm φp side (p₀ s) ξ s) t
theorem V2fun_xi_ode' (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {r : ℝ}
    (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    HasDerivWithinAt (fun s => V2fun P φm φp p₀ side (s, t))
      (Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t)
        + R2fun P φm φp p₀ side ξ t) (layerDomain side) ξ := by
  have hdq : HasDerivAt (fun s => q0R P φm φp side (p₀ s) ξ s)
      (deriv (fun s => q0R P φm φp side (p₀ s) ξ s) t) t := by
    have h := q0R_hasDerivAt_t (p₀ := p₀) i side (t := t) hξ
    rw [h.deriv]
    exact h
  refine (V2fun_xi_ode (p₀ := p₀) i side hr htube hξ hdq).congr_deriv ?_
  simp only [R2fun]
  abel
theorem exists_R2_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {M₀ M₁ Cv κQ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hCv : 0 ≤ Cv) (hκQ : 0 ≤ κQ)
    (hV1 : ∀ (ξ t : ℝ), ξ ∈ layerDomain side →
      |V1fun P φm φp p₀ side (ξ, t)|
        ≤ (M₀ + M₁ * (1 + |ξ|))
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
    (hV1b : ∀ (ξ t : ℝ), ξ ∈ layerDomain side → |V1fun P φm φp p₀ side (ξ, t)| ≤ Cv)
    (hQ : ∀ (ξ t : ℝ), ξ ∈ layerDomain side →
      |QcandCurve P φm φp p₀ side ξ t|
        ≤ κQ * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ t : ℝ), ξ ∈ layerDomain side →
      |R2fun P φm φp p₀ side ξ t|
        ≤ C * (1 + |ξ|) ^ 1
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by
  obtain ⟨M1b, hM1b, hb1⟩ := exists_coef_deriv_bound i side
  obtain ⟨MT, hMT, hbT⟩ := exists_coef_t_bound i side
  obtain ⟨MP, MG, hMP, hMG, hdq⟩ := exists_q0R_t_bound (p₀ := p₀) i side
  obtain ⟨Mf, hMf, hbf⟩ := exists_outer_deriv_bound i side
  set B : ℝ := M1b * (Mf + Cv) + MT with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  refine ⟨(B + MP) * (M₀ + M₁) + MG * κQ + 1, by positivity, fun ξ t hξ => ?_⟩
  have hψnn : (0 : ℝ) ≤ |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| :=
    abs_nonneg _
  have h1ξ : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  have h1ξ0 : (0 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  have hv1 := hV1 ξ t hξ
  have hv1b := hV1b ξ t hξ
  have hq := hQ ξ t hξ
  have hdqv := hdq ξ t hξ
  have hamp : outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t
      ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i (i.tr.in_interval t).1 (i.tr.in_interval t).2 hξ
  have hampI : outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t
      ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self hamp
  have hA : |coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
      * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
      + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t)| ≤ B := by
    rw [hBdef]
    have hAu : |coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)| ≤ M1b := by
      have h := hb1 t _ hampI
      rw [← coefPairU_eq_derivWithin i side hampI t] at h
      exact h
    have hT : |coefPairT P side (AcoefW P φm φp p₀ side ξ t, t)| ≤ MT := hbT t _ hampI
    refine (abs_add_le _ _).trans (add_le_add ?_ hT)
    rw [abs_mul]
    refine mul_le_mul hAu ?_ (abs_nonneg _) hM1b
    calc |q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t)|
        ≤ |q0Phi P φm φp side t| + |V1fun P φm φp p₀ side (ξ, t)| := abs_add_le _ _
      _ ≤ Mf + Cv := add_le_add (hbf t) hv1b
  have hmain : |(coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
        * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
      + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t)) * V1fun P φm φp p₀ side (ξ, t)|
      ≤ B * ((M₀ + M₁ * (1 + |ξ|))
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|) := by
    rw [abs_mul]
    exact mul_le_mul hA hv1 (abs_nonneg _) hB0
  have hrest : |deriv (fun s => q0R P φm φp side (p₀ s) ξ s) t|
      ≤ (MP * ((M₀ + M₁ * (1 + |ξ|))
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
          + MG * (κQ * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)) := by
    refine hdqv.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hv1 hMP) (mul_le_mul_of_nonneg_left hq hMG)
  have hall : |R2fun P φm φp p₀ side ξ t|
      ≤ B * ((M₀ + M₁ * (1 + |ξ|))
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
        + (MP * ((M₀ + M₁ * (1 + |ξ|))
              * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
            + MG * (κQ * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)) := by
    have hsplit : R2fun P φm φp p₀ side ξ t
        = ((coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
              * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
            + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t))
              * V1fun P φm φp p₀ side (ξ, t))
          + deriv (fun s => q0R P φm φp side (p₀ s) ξ s) t := rfl
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hmain hrest)
  have hscal : B * (M₀ + M₁ * (1 + |ξ|)) + (MP * (M₀ + M₁ * (1 + |ξ|)) + MG * κQ)
      ≤ ((B + MP) * (M₀ + M₁) + MG * κQ + 1) * (1 + |ξ|) := by
    have h1 : M₀ + M₁ * (1 + |ξ|) ≤ (M₀ + M₁) * (1 + |ξ|) := by
      have hA1 : M₀ ≤ M₀ * (1 + |ξ|) := le_mul_of_one_le_right hM₀ h1ξ
      nlinarith [hA1, mul_nonneg hM₁ h1ξ0, le_refl (M₁ * (1 + |ξ|))]
    have hB2 : (0 : ℝ) ≤ B + MP := by linarith
    have hkey : B * (M₀ + M₁ * (1 + |ξ|)) + MP * (M₀ + M₁ * (1 + |ξ|))
        ≤ (B + MP) * ((M₀ + M₁) * (1 + |ξ|)) := by
      have := mul_le_mul_of_nonneg_left h1 hB2
      nlinarith [this]
    have hK : MG * κQ ≤ MG * κQ * (1 + |ξ|) :=
      le_mul_of_one_le_right (by positivity) h1ξ
    calc B * (M₀ + M₁ * (1 + |ξ|)) + (MP * (M₀ + M₁ * (1 + |ξ|)) + MG * κQ)
        = B * (M₀ + M₁ * (1 + |ξ|)) + MP * (M₀ + M₁ * (1 + |ξ|)) + MG * κQ := by ring
      _ ≤ (B + MP) * ((M₀ + M₁) * (1 + |ξ|)) + MG * κQ * (1 + |ξ|) := add_le_add hkey hK
      _ = ((B + MP) * (M₀ + M₁) + MG * κQ) * (1 + |ξ|) := by ring
      _ ≤ ((B + MP) * (M₀ + M₁) + MG * κQ + 1) * (1 + |ξ|) := by
          refine mul_le_mul_of_nonneg_right ?_ h1ξ0; linarith
  have hcombine : B * ((M₀ + M₁ * (1 + |ξ|))
        * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
      + (MP * ((M₀ + M₁ * (1 + |ξ|))
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
          + MG * (κQ * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|))
      ≤ ((B + MP) * (M₀ + M₁) + MG * κQ + 1) * (1 + |ξ|) ^ 1
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| := by
    rw [pow_one]
    rw [show B * ((M₀ + M₁ * (1 + |ξ|))
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
        + (MP * ((M₀ + M₁ * (1 + |ξ|))
              * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|)
            + MG * (κQ * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)|))
        = (B * (M₀ + M₁ * (1 + |ξ|)) + (MP * (M₀ + M₁ * (1 + |ξ|)) + MG * κQ))
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t (p₀ t)| from by ring]
    exact mul_le_mul_of_nonneg_right hscal hψnn
  exact hall.trans hcombine
theorem QcandCurve_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) : ContinuousOn (fun ξ => QcandCurve P φm φp p₀ side ξ t) (layerDomain side) := by
  intro ξ₀ hξ₀
  have h3 := Q0cand_contDiffAt (p₀ := p₀) i (side := side) hξ₀ (i.tr.in_interval t)
  have hc : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => Q0cand P φm φp side z.1 z.2.1 z.2.2)
      (ξ₀, (t, p₀ t)) := h3.continuousAt
  have hcurve : ContinuousAt (fun ξ : ℝ => (ξ, (t, p₀ t))) ξ₀ :=
    (continuous_id.prodMk continuous_const).continuousAt
  have := hc.comp (f := fun ξ : ℝ => (ξ, (t, p₀ t))) (x := ξ₀) hcurve
  simpa only [Function.comp_def, QcandCurve, QcandField] using this.continuousWithinAt
theorem V2fun_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (t : ℝ) : ContinuousOn (fun ξ => V2fun P φm φp p₀ side (ξ, t)) (layerDomain side) := by
  intro ξ₀ hξ₀
  have h1 : ContDiffAt ℝ 1 (V2fun P φm φp p₀ side) (ξ₀, t) :=
    V2fun_contDiffAt_one (p₀ := p₀) i side hξ₀
  have hc : ContinuousAt (fun z : ℝ × ℝ => V2fun P φm φp p₀ side z) (ξ₀, t) := h1.continuousAt
  have hcurve : ContinuousAt (fun ξ : ℝ => (ξ, t)) ξ₀ :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact (hc.comp (f := fun ξ : ℝ => (ξ, t)) (x := ξ₀) hcurve).continuousWithinAt
theorem Acoef_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    ContinuousOn (fun ξ => Acoef P φm φp p₀ side ξ t) (layerDomain side) := by
  have hcurve : ContinuousOn
      (fun ξ => (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t, t))
      (layerDomain side) :=
    (continuousOn_const.add (QcandCurve_continuousOn (p₀ := p₀) i side t)).prodMk
      continuousOn_const
  have hmap : MapsTo
      (fun ξ => (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t, t))
      (layerDomain side) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
    intro ξ hξ
    exact ⟨Ioo_subset_Icc_self (Q0cand_amp_mem i (i.tr.in_interval t).1 (i.tr.in_interval t).2 hξ),
      mem_univ t⟩
  have hcomp := (coefPair_contDiffOn (p₀ := p₀) i side).continuousOn.comp hcurve hmap
  have hA : ContinuousOn (fun ξ => coefPair P side
      (outer φm φp side (P.x0 t) t + QcandCurve P φm φp p₀ side ξ t, t)) (layerDomain side) :=
    hcomp
  exact hA
theorem R2fun_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {r : ℝ}
    (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) (t : ℝ) :
    ContinuousOn (fun ξ => R2fun P φm φp p₀ side ξ t) (layerDomain side) := by
  have hpt : ∀ ξ ∈ layerDomain side, R2fun P φm φp p₀ side ξ t
      = deriv (fun s => V2fun P φm φp p₀ side (s, t)) ξ
        - Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t) := by
    intro ξ hξ
    have hu := layerDomain_uniqueDiff side hξ
    have hode := V2fun_xi_ode' (p₀ := p₀) i side hr htube (t := t) hξ
    have hdw : derivWithin (fun s => V2fun P φm φp p₀ side (s, t)) (layerDomain side) ξ
        = Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t)
          + R2fun P φm φp p₀ side ξ t := hode.derivWithin hu
    have hd2 : DifferentiableAt ℝ (V2fun P φm φp p₀ side) (ξ, t) :=
      (V2fun_contDiffAt_one (p₀ := p₀) i side (t := t) hξ).differentiableAt (by norm_num)
    have hamb : HasDerivAt (fun s => V2fun P φm φp p₀ side (s, t))
        ((fderiv ℝ (V2fun P φm φp p₀ side) (ξ, t)) (1, 0)) ξ :=
      hd2.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) (x := ξ)
        ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ t))
    have h2 : deriv (fun s => V2fun P φm φp p₀ side (s, t)) ξ
        = derivWithin (fun s => V2fun P φm φp p₀ side (s, t)) (layerDomain side) ξ := by
      rw [derivWithin_eq_deriv_of_hasDerivAt hu hamb]
    rw [h2, hdw]
    ring
  refine ContinuousOn.congr ?_ hpt
  have hc1 : ContinuousOn (fun ξ => deriv (fun s => V2fun P φm φp p₀ side (s, t)) ξ)
      (layerDomain side) := by
    have hfun : ∀ ξ ∈ layerDomain side, deriv (fun s => V2fun P φm φp p₀ side (s, t)) ξ
        = (fderiv ℝ (V2fun P φm φp p₀ side) (ξ, t)) (1, 0) := by
      intro ξ hξ
      have hd2 : DifferentiableAt ℝ (V2fun P φm φp p₀ side) (ξ, t) :=
        (V2fun_contDiffAt_one (p₀ := p₀) i side (t := t) hξ).differentiableAt (by norm_num)
      exact (hd2.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) (x := ξ)
        ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ t))).deriv
    refine ContinuousOn.congr ?_ hfun
    intro ξ₀ hξ₀
    have h1 : ContDiffAt ℝ 1 (V2fun P φm φp p₀ side) (ξ₀, t) :=
      V2fun_contDiffAt_one (p₀ := p₀) i side (t := t) hξ₀
    have hcF : ContinuousAt (fderiv ℝ (V2fun P φm φp p₀ side)) (ξ₀, t) :=
      (h1.fderiv_right (m := 0) (n := 1) (by norm_num)).continuousAt
    have hcurve : ContinuousAt (fun ξ : ℝ => (ξ, t)) ξ₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hclm := hcF.comp (f := fun ξ : ℝ => (ξ, t)) (x := ξ₀) hcurve
    exact (hclm.clm_apply continuousAt_const).continuousWithinAt
  have hc2 : ContinuousOn
      (fun ξ => Acoef P φm φp p₀ side ξ t * V2fun P φm φp p₀ side (ξ, t))
      (layerDomain side) :=
    (Acoef_continuousOn (p₀ := p₀) i side t).mul (V2fun_continuousOn (p₀ := p₀) i side t)
  exact hc1.sub hc2
theorem V2fun_zero_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    V2fun P φm φp p₀ side (0, t) = deriv (deriv p₀) t - q0Phi2 P φm φp side t := by
  rw [V2fun_eq_iterated (p₀ := p₀) i side (layerDomain_zero side)]
  have hder : (fun u => QcandField P φm φp p₀ side 0 u)
      = fun u => p₀ u - outer φm φp side (P.x0 u) u := by
    funext u
    exact Q0cand_boundary i side u (p₀ u) (i.tr.in_interval u).1 (i.tr.in_interval u).2
  rw [hder]
  have hd : deriv (fun u => p₀ u - outer φm φp side (P.x0 u) u)
      = fun u => deriv p₀ u - deriv (fun v => outer φm φp side (P.x0 v) v) u := by
    funext u
    exact deriv_sub ((contDiff_p0 i).differentiable (by norm_num) u)
      ((outer_trace_contDiff i side).differentiable (by norm_num) u)
  rw [hd]
  have hdp : DifferentiableAt ℝ (deriv p₀) t := by
    have h2 : ContDiff ℝ (((1 : ℕ) : ℕ∞ω) + 1) (deriv p₀) := by
      rw [show (((1 : ℕ) : ℕ∞ω) + 1) = 2 from by norm_num]
      exact p0_deriv_contDiff (contDiff_p0 i)
    exact h2.differentiable (by norm_num) t
  have hdo : DifferentiableAt ℝ (deriv (fun v => outer φm φp side (P.x0 v) v)) t := by
    have h3 := outer_trace_contDiff i side
    have h2 : ContDiff ℝ (((1 : ℕ) : ℕ∞ω) + 1)
        (deriv (fun s => outer φm φp side (P.x0 s) s)) := by
      rw [show (((1 : ℕ) : ℕ∞ω) + 1) = 2 from by norm_num]
      exact ContDiff.deriv' (h3.of_le (by norm_num))
    exact h2.differentiable (by norm_num) t
  exact deriv_sub hdp hdo
end Rev128SecondOrderBarrier
