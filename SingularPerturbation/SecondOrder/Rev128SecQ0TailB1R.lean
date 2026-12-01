import SingularPerturbation.SecondOrder.Rev128SecQ0TailB0
import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1W
import SingularPerturbation.SecondOrder.Rev128SecQ0TailRatioWithin

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem layerDomain_zero (side : Side) : (0 : ℝ) ∈ layerDomain side := by
  cases side
  · exact mem_Iic.mpr le_rfl
  · exact mem_Ici.mpr le_rfl
theorem q0T_boundary (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {p t : ℝ}
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    q0T P φm φp side p 0 t = -deriv (fun s => outer φm φp side (P.x0 s) s) t := by
  have htube : traceM P φm t < p ∧ p < traceP P φp t := ⟨hlo, hhi⟩
  have hzero : HasDerivAt (fun s => Q0cand P φm φp side 0 s p) (q0T P φm φp side p 0 t) t :=
    Q0_sliceT_hasDerivAt i side (layerDomain_zero side) htube
  have hcm : Continuous (fun s => φm (P.x0 s) s) := (outer_trace_contDiff i .minus).continuous
  have hcp : Continuous (fun s => φp (P.x0 s) s) := (outer_trace_contDiff i .plus).continuous
  have hev : ∀ᶠ s in 𝓝 t, φm (P.x0 s) s < p ∧ p < φp (P.x0 s) s :=
    (hcm.continuousAt.eventually (Iio_mem_nhds hlo)).and
      (hcp.continuousAt.eventually (Ioi_mem_nhds hhi))
  have hbound : ∀ s, (φm (P.x0 s) s < p ∧ p < φp (P.x0 s) s) →
      Q0cand P φm φp side 0 s p = p - outer φm φp side (P.x0 s) s :=
    fun s hs => Q0cand_boundary i side s p hs.1 hs.2
  have hcongr : HasDerivAt (fun s => p - outer φm φp side (P.x0 s) s) (q0T P φm φp side p 0 t) t :=
    hzero.congr_of_eventuallyEq (Filter.eventually_of_mem hev (fun s hs => (hbound s hs).symm))
  have hlin : HasDerivAt (fun s => p - outer φm φp side (P.x0 s) s)
      (0 - deriv (fun s => outer φm φp side (P.x0 s) s) t) t :=
    (hasDerivAt_const t p).sub
      (((outer_trace_contDiff i side).differentiable (by norm_num) t).hasDerivAt)
  have hval := hcongr.unique hlin
  rw [hval]
  ring
noncomputable def q0R (P : EquationData) (φm φp : Field) (side : Side) (p : ℝ) (ξ t : ℝ) : ℝ :=
  Q0cand P φm φp side ξ t p
    * ∫ x in (0 : ℝ)..1, psiIntD P φm φp side (Q0cand P φm φp side ξ t p) t x
theorem q0R_eq_fderiv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {p t ξ : ℝ}
    (hξ : ξ ∈ layerDomain side) (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    q0R P φm φp side p ξ t
      = ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t))
            ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)))
        - q0T P φm φp side p ξ t
            * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t) := by
  have h := q0T_xi_value i side hξ htube
  simp only [q0R]
  linarith
theorem q0R_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {p t : ℝ}
    (htube : traceM P φm t < p ∧ p < traceP P φp t) :
    ContinuousOn (fun ξ => q0R P φm φp side p ξ t) (layerDomain side) := by
  have h1 : ContinuousOn
      (fun ξ => ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t))
        ((1 : ℝ), (0 : ℝ))) ((0 : ℝ), (1 : ℝ))) (layerDomain side) := by
    intro ξ hξ
    have h3 := Q0slice_contDiffAt i side hξ htube
    have h4 : ContDiffAt ℝ 2 (fderiv ℝ (Q0slice P φm φp side p)) (ξ, t) :=
      h3.fderiv_right (m := 2) (n := 3) (by norm_num)
    have h5 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p))) (ξ, t) :=
      h4.fderiv_right (m := 1) (n := 2) (by norm_num)
    have hc : ContinuousAt
        (fun z : ℝ × ℝ => ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) z)
          ((1 : ℝ), (0 : ℝ))) ((0 : ℝ), (1 : ℝ))) (ξ, t) :=
      (h5.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
    have hcurve : ContinuousAt (fun y : ℝ => (y, t)) ξ :=
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => t))).continuousAt
    have hcc : ContinuousAt
        (fun y : ℝ => ((fderiv ℝ (fderiv ℝ (Q0slice P φm φp side p)) (y, t))
          ((1 : ℝ), (0 : ℝ))) ((0 : ℝ), (1 : ℝ))) ξ := by
      have h := hc.comp (f := fun y : ℝ => (y, t)) (x := ξ) hcurve
      simpa only [Function.comp_def] using h
    exact hcc.continuousWithinAt
  have h2 : ContinuousOn
      (fun ξ => q0T P φm φp side p ξ t
        * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t))
      (layerDomain side) := by
    intro ξ hξ
    have hq0 : ContinuousAt (fun y => q0T P φm φp side p y t) ξ :=
      (q0T_xi_hasDerivAt i side hξ htube).continuousAt
    have hQ0 : ContinuousAt (fun y => Q0cand P φm φp side y t p) ξ :=
      ((Q0slice_xi_hasDerivAt i side hξ htube).continuousAt)
    have hamp := Q0cand_amp_mem i htube.1 htube.2 hξ
    have hmem : Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ) ∈ 𝓝
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Icc_mem_nhds hamp.1 hamp.2) univ_mem
    have hcp : ContinuousAt (coefPair P side)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t) :=
      ((coefPair_contDiffOn i side).contDiffAt hmem).continuousAt
    have hcurve : ContinuousAt
        (fun y : ℝ => (outer φm φp side (P.x0 t) t + Q0cand P φm φp side y t p, t)) ξ :=
      (continuousAt_const.add hQ0).prodMk continuousAt_const
    have hcomp := hcp.comp
      (f := fun y : ℝ => (outer φm φp side (P.x0 t) t + Q0cand P φm φp side y t p, t)) (x := ξ) hcurve
    exact (hq0.mul hcomp).continuousWithinAt
  exact ContinuousOn.congr (h1.sub h2) (fun ξ hξ => q0R_eq_fderiv i side hξ htube)
theorem Qloc_le_deriv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {q q' c : ℝ}
    (_hc : 0 < c)
    (hratio : ∀ t (u : ℝ), phiTrace P φm φp side t < u → u ≤ pmTrace P φm φp side t →
      c * (u - phiTrace P φm φp side t)
        ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u)
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∀ t (ξ : ℝ) (p : ℝ), ξ ≤ 0 →
      c * Qloc P φm φp q q' side ξ t p ≤ deriv (fun y => Qloc P φm φp q q' side y t p) ξ := by
  intro t ξ p hξ
  have hlt := pclamp_lt_pm i hq hq' hgap side t p
  have hcore := famCore_side i side t
  have hqmem := hcore.famQ0_mem (p := pclamp P φm φp q q' side t p) ⟨hlt.1, hlt.2⟩ hξ
  have hqmem' : Qloc P φm φp q q' side ξ t p
      ∈ Ioc 0 (pmTrace P φm φp side t - phiTrace P φm φp side t) := by
    rw [Qloc_eq_famQ0]; exact hqmem
  have hpp : phiTrace P φm φp side t
      < phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p := by linarith [hqmem'.1]
  have hpm : phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p
      ≤ pmTrace P φm φp side t := by linarith [hqmem'.2]
  rw [(Qloc_ode i hq hq' hgap side (ξ := ξ) (t := t) (p := p) hξ).deriv]
  have h := hratio t
    (phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p) hpp hpm
  rwa [show phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p
      - phiTrace P φm φp side t = Qloc P φm φp q q' side ξ t p from by ring] at h
theorem Q0cand_ioc (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    {r t p : ℝ} (hp : |p - p₀ t| < min r (min (q / 2) (q' / 2)))
    (side : Side) {ξ : ℝ} (hξ : ξ ∈ layerDomain side) :
    outer φm φp .minus (P.x0 t) t < outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p
      ∧ outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p
        < outer φm φp .plus (P.x0 t) t := by
  have hpc : |p - p₀ t| < min (q / 2) (q' / 2) :=
    lt_of_lt_of_le hp (min_le_right _ _)
  have hlt := pclamp_lt_pm i hq hq' hgap side t p
  cases side
  · have hQmem := (famCore_side i .minus t).famQ0_mem
      (p := pclamp P φm φp q q' .minus t p) ⟨hlt.1, hlt.2⟩ hξ
    have hQle := (famCore_side i .minus t).famQ0_le
      (p := pclamp P φm φp q q' .minus t p) ⟨hlt.1, hlt.2⟩ hξ
    have hpos : 0 < Qloc P φm φp q q' .minus ξ t p := by
      rw [Qloc_eq_famQ0]; exact hQmem.1
    have hlt2 : Qloc P φm φp q q' .minus ξ t p
        < outer φm φp .plus (P.x0 t) t - outer φm φp .minus (P.x0 t) t := by
      have heq : pmTrace P φm φp .minus t - phiTrace P φm φp .minus t
          = outer φm φp .plus (P.x0 t) t - outer φm φp .minus (P.x0 t) t := rfl
      rw [← heq, Qloc_eq_famQ0]
      linarith [hQle, hlt.2]
    have h1 : Q0cand P φm φp .minus ξ t p = Qloc P φm φp q q' .minus ξ t p :=
      Q0cand_minus_eq_Qloc i hq hq' hgap le_rfl hpc
    rw [h1]
    simp only [outer] at hlt2 ⊢
    exact ⟨by linarith [hpos], by linarith [hlt2]⟩
  · have hξ' : -ξ ≤ 0 := by
      have h0 : (0 : ℝ) ≤ ξ := hξ
      linarith
    have hQmem := (famCore_side i .plus t).famQ0_mem
      (p := pclamp P φm φp q q' .plus t p) ⟨hlt.1, hlt.2⟩ hξ'
    have hQle := (famCore_side i .plus t).famQ0_le
      (p := pclamp P φm φp q q' .plus t p) ⟨hlt.1, hlt.2⟩ hξ'
    have hpos : 0 < Qloc P φm φp q q' .plus (-ξ) t p := by
      rw [Qloc_eq_famQ0]; exact hQmem.1
    have hlt2 : Qloc P φm φp q q' .plus (-ξ) t p
        < outer φm φp .plus (P.x0 t) t - outer φm φp .minus (P.x0 t) t := by
      have heq : pmTrace P φm φp .plus t - phiTrace P φm φp .plus t
          = outer φm φp .plus (P.x0 t) t - outer φm φp .minus (P.x0 t) t := by
        simp only [pmTrace, phiTrace, traceM, traceP, outer]
        ring
      rw [← heq, Qloc_eq_famQ0]
      linarith [hQle, hlt.2]
    have h1 : Q0cand P φm φp .plus ξ t p = -Qloc P φm φp q q' .plus (-ξ) t p :=
      Q0cand_plus_eq_neg_Qloc i hq hq' hgap le_rfl hpc
    rw [h1]
    simp only [outer] at hlt2 ⊢
    exact ⟨by linarith [hlt2], by linarith [hpos]⟩
theorem familyXi_Q0cand_pos (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {t p : ℝ} (hp : |p - p₀ t| < min r (min (q / 2) (q' / 2)))
    (side : Side) {ξ : ℝ} (hξ : ξ ∈ layerDomain side) :
    0 < familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p := by
  obtain ⟨hloA, hhiA⟩ := Q0cand_ioc i hq hq' hgap hp side hξ
  obtain ⟨hlo, hhi⟩ := htube t p (lt_of_lt_of_le hp (min_le_left _ _))
  rw [familyXi_Q0cand_eq_all i hlo hhi hξ]
  exact phiS_pos i side t hloA hhiA
theorem ratio_tail {v ψ A R : ℝ → ℝ} {M₀ M₁ Cψ Cp κ : ℝ}
    (hM₀0 : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hCψ : 0 ≤ Cψ) (_hκ : 0 < κ)
    (hdv : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt v (A s * v s + R s) (Iic 0) s)
    (hdψ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt ψ (A s * ψ s) (Iic 0) s)
    (hRc : ContinuousOn R (Iic 0))
    (hψ0 : ψ 0 ≠ 0) (hψne : ∀ s ∈ Iic (0 : ℝ), ψ s ≠ 0)
    (hM₀ : |v 0| ≤ M₀ * |ψ 0|)
    (hR : ∀ s ∈ Iic (0 : ℝ), |R s| ≤ M₁ * |ψ s|)
    (hψt : ∀ s ∈ Iic (0 : ℝ), |ψ s| ≤ Cψ * Real.exp (-κ * |s|))
    (hexp : ∀ r : ℝ, 0 ≤ r → (1 + r) * Real.exp (-κ * r) ≤ Cp * Real.exp (-(κ / 2) * r)) :
    ∀ ξ ∈ Iic (0 : ℝ), |v ξ| ≤ (M₀ + M₁) * Cψ * Cp * Real.exp (-(κ / 2) * |ξ|) := by
  intro ξ hξ
  have hmain := abs_ratio_le_of_ode_within (k := 0) hdv hdψ hRc hψ0 hψne hM₀ hM₁
    (fun s hs => by simpa only [pow_zero, mul_one] using hR s hs) ξ hξ
  have h1 : M₀ + M₁ * (1 + |ξ|) ^ (0 + 1) ≤ (M₀ + M₁) * (1 + |ξ|) := by
    rw [Nat.zero_add, pow_one]
    nlinarith [abs_nonneg ξ]
  have h2 := hψt ξ hξ
  have h3 := hexp |ξ| (abs_nonneg ξ)
  have hnn : 0 ≤ (M₀ + M₁) * Cψ := by
    have : 0 ≤ M₀ + M₁ := by linarith
    exact mul_nonneg this hCψ
  calc |v ξ| ≤ (M₀ + M₁ * (1 + |ξ|) ^ (0 + 1)) * |ψ ξ| := hmain
    _ ≤ ((M₀ + M₁) * (1 + |ξ|)) * (Cψ * Real.exp (-κ * |ξ|)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by nlinarith [abs_nonneg ξ])
    _ = (M₀ + M₁) * Cψ * ((1 + |ξ|) * Real.exp (-κ * |ξ|)) := by ring
    _ ≤ (M₀ + M₁) * Cψ * (Cp * Real.exp (-(κ / 2) * |ξ|)) :=
        mul_le_mul_of_nonneg_left h3 hnn
    _ = (M₀ + M₁) * Cψ * Cp * Real.exp (-(κ / 2) * |ξ|) := by ring
theorem hasDerivWithinAt_neg_comp_neg {f : ℝ → ℝ} {c a : ℝ}
    (h : HasDerivWithinAt f c (Ici 0) (-a)) :
    HasDerivWithinAt (fun y => f (-y)) (-c) (Iic 0) a := by
  have hg : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Iic 0) a :=
    (hasDerivAt_neg a).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ => -y) (Iic 0) (Ici 0) := fun y hy => by
    simp only [mem_Iic, mem_Ici] at hy ⊢
    linarith
  have h1 := h.comp (h := fun y : ℝ => -y) (s := Iic 0) (s' := Ici 0) (x := a) hg hmap
  simpa only [Function.comp_def, mul_neg, mul_one] using h1
theorem hasDerivAt_neg_comp {f : ℝ → ℝ} {c a : ℝ} (h : HasDerivAt f c (-a)) :
    HasDerivAt (fun y => f (-y)) (-c) a := by
  have hg : HasDerivAt (fun y : ℝ => -y) (-1) a := hasDerivAt_neg a
  have h1 := h.comp a hg
  simpa only [Function.comp_def, mul_neg, mul_one] using h1
theorem Q0cand_plus_eq_neg_Qloc_all (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    {t p : ℝ} (hp : |p - p₀ t| < min (q / 2) (q' / 2)) :
    (fun y => Q0cand P φm φp .plus y t p) = fun y => -Qloc P φm φp q q' .plus (-y) t p := by
  funext y
  exact Q0cand_plus_eq_neg_Qloc i hq hq' hgap le_rfl hp
theorem q0R_abs_le (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {p t s MP : ℝ}
    (hMP : ∀ q t', outer φm φp side (P.x0 t') t' + q ∈ Ioo P.stateLo P.stateHi →
      |deriv (fun s' => psiTilde P φm φp side q s') t'| ≤ MP * |q|)
    (hamp : outer φm φp side (P.x0 t) t + Q0cand P φm φp side s t p ∈ Ioo P.stateLo P.stateHi) :
    |q0R P φm φp side p s t| ≤ MP * |Q0cand P φm φp side s t p| := by
  have h := psiTilde_hasDerivAt_t i side (q := Q0cand P φm φp side s t p) (t := t) hamp
  have hq : q0R P φm φp side p s t
      = deriv (fun s' => psiTilde P φm φp side (Q0cand P φm φp side s t p) s') t := by
    rw [h.deriv]; simp only [q0R]
  rw [hq]
  exact hMP _ t hamp
theorem Q0cand_abs_le_of_ratio (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {q q' c r : ℝ} (hc : 0 < c)
    (hratio : ∀ t (u : ℝ), phiTrace P φm φp side t < u → u ≤ pmTrace P φm φp side t →
      c * (u - phiTrace P φm φp side t)
        ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u)
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t) :
    ∀ t p, |p - p₀ t| < min r (min (q / 2) (q' / 2)) → ∀ s : ℝ, s ∈ layerDomain side →
      c * |Q0cand P φm φp side s t p|
        ≤ familyXi (layerDomain side) (Q0cand P φm φp side) s t p := by
  intro t p hp s hs
  have hpr : |p - p₀ t| < r := lt_of_lt_of_le hp (min_le_left _ _)
  have hpc : |p - p₀ t| < min (q / 2) (q' / 2) := lt_of_lt_of_le hp (min_le_right _ _)
  have hlo := (htube t p hpr).1
  have hhi := (htube t p hpr).2
  have hψderiv : familyXi (layerDomain side) (Q0cand P φm φp side) s t p
      = deriv (fun y => Q0cand P φm φp side y t p) s := by
    have h1 := derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff side hs)
      (Q0slice_xi_hasDerivAt i side hs ⟨hlo, hhi⟩)
    show derivWithin (fun z => Q0cand P φm φp side z t p) (layerDomain side) s = _
    rw [h1]
  cases side
  · have hs0 : s ≤ 0 := hs
    have hfun : (fun y => Q0cand P φm φp .minus y t p)
        = fun y => Qloc P φm φp q q' .minus y t p :=
      funext (fun y => Q0cand_minus_eq_Qloc i hq hq' hgap le_rfl hpc)
    have hQeq : Q0cand P φm φp .minus s t p = Qloc P φm φp q q' .minus s t p := congrFun hfun s
    have hdeq : deriv (fun y => Q0cand P φm φp .minus y t p) s
        = deriv (fun y => Qloc P φm φp q q' .minus y t p) s := by rw [hfun]
    have hQpos : 0 < Qloc P φm φp q q' .minus s t p := by
      have hmem := (famCore_side i .minus t).famQ0_mem
        (p := pclamp P φm φp q q' .minus t p) (pclamp_lt_pm i hq hq' hgap .minus t p) hs0
      rw [Qloc_eq_famQ0]; exact hmem.1
    have hQL := Qloc_le_deriv i .minus hc hratio hq hq' hgap t s p hs0
    rw [hψderiv, hdeq, hQeq, abs_of_pos hQpos]
    exact hQL
  · have hs0 : (0 : ℝ) ≤ s := hs
    have hs' : -s ≤ 0 := by linarith
    have hfun := Q0cand_plus_eq_neg_Qloc_all i hq hq' hgap hpc
    have hQeq : Q0cand P φm φp .plus s t p = -Qloc P φm φp q q' .plus (-s) t p := congrFun hfun s
    have hQpos : 0 < Qloc P φm φp q q' .plus (-s) t p := by
      have hmem := (famCore_side i .plus t).famQ0_mem
        (p := pclamp P φm φp q q' .plus t p) (pclamp_lt_pm i hq hq' hgap .plus t p) hs'
      rw [Qloc_eq_famQ0]; exact hmem.1
    have hQL := Qloc_le_deriv i .plus hc hratio hq hq' hgap t (-s) p hs'
    have hder : deriv (fun y => Q0cand P φm φp .plus y t p) s
        = deriv (fun y => Qloc P φm φp q q' .plus y t p) (-s) := by
      have hbase : HasDerivAt (fun y => Qloc P φm φp q q' .plus y t p)
          (deriv (fun y => Qloc P φm φp q q' .plus y t p) (-s)) (-s) :=
        ((Qloc_ode i hq hq' hgap .plus (ξ := -s) (t := t) (p := p) hs').differentiableAt).hasDerivAt
      have h2 : HasDerivAt (fun y => -Qloc P φm φp q q' .plus (-y) t p)
          (deriv (fun y => Qloc P φm φp q q' .plus y t p) (-s)) s :=
        hasDerivAt_neg_comp_neg hbase
      have h4 : HasDerivAt (fun y => Q0cand P φm φp .plus y t p)
          (deriv (fun y => Qloc P φm φp q q' .plus y t p) (-s)) s :=
        h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)
      exact h4.deriv
    rw [hψderiv, hder, hQeq, abs_neg, abs_of_pos hQpos]
    exact hQL
theorem exists_q0T_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
          |q0T P φm φp side p ξ t| ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨MFm, hMFm0, hMFm⟩ := exists_outer_deriv_bound i .minus
  obtain ⟨MFp, hMFp0, hMFp⟩ := exists_outer_deriv_bound i .plus
  obtain ⟨MPm, hMPm0, hMPm⟩ := exists_psiTilde_t_bound i .minus
  obtain ⟨MPp, hMPp0, hMPp⟩ := exists_psiTilde_t_bound i .plus
  obtain ⟨Cm, hCm, hrm⟩ := exists_ratio i hq hq' hgap .minus
  obtain ⟨Cp, hCp, hrp⟩ := exists_ratio i hq hq' hgap .plus
  obtain ⟨Cψ, κψ, hCψ, hκψ, hψt⟩ := exists_Q0cand_deriv_tail i hq hq' hgap
  obtain ⟨Cpe, hCpe, hpe⟩ := pow_mul_exp_abs_le hκψ 1
  set κe : ℝ := min Cm Cp with hκedef
  have hκe0 : 0 < κe := lt_min hCm hCp
  set MF : ℝ := max MFm MFp with hMFdef
  set MP : ℝ := max MPm MPp with hMPdef
  have hMP0 : 0 ≤ MP := le_trans hMPm0 (le_max_left _ _)
  set M₀ : ℝ := MF / d with hM0def
  have hM00 : 0 ≤ M₀ := by rw [hM0def]; positivity
  set M₁ : ℝ := MP / κe with hM1def
  have hM10 : 0 ≤ M₁ := by rw [hM1def]; positivity
  have hexpM : ∀ ρ : ℝ, 0 ≤ ρ → (1 + ρ) * Real.exp (-κψ * ρ)
      ≤ Cpe * Real.exp (-(κψ / 2) * ρ) := by
    intro ρ hρ
    have h := hpe ρ
    simpa only [pow_one, abs_of_nonneg hρ] using h
  have hratio : ∀ side : Side, ∀ t (u : ℝ),
      phiTrace P φm φp side t < u → u ≤ pmTrace P φm φp side t →
        κe * (u - phiTrace P φm φp side t)
          ≤ Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t) u := by
    intro side t u h1 h2
    cases side
    · exact ratio_mono (min_le_left _ _) (hrm t u h1 h2) h1
    · exact ratio_mono (min_le_right _ _) (hrp t u h1 h2) h1
  have hMPh : ∀ side : Side, ∀ kk t' : ℝ,
      outer φm φp side (P.x0 t') t' + kk ∈ Ioo P.stateLo P.stateHi →
        |deriv (fun s' => psiTilde P φm φp side kk s') t'| ≤ MP * |kk| := by
    intro side kk t' hh
    cases side
    · refine (hMPm kk t' hh).trans ?_
      exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_refl MP)) (abs_nonneg _)
    · refine (hMPp kk t' hh).trans ?_
      exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_refl MP)) (abs_nonneg _)
  have rot1 : ∀ (t u : ℝ), phiTrace P φm φp .minus t < u → u ≤ pmTrace P φm φp .minus t →
      κe * (u - phiTrace P φm φp .minus t)
        ≤ Diplom.FF (famCoeff P .minus t) (phiTrace P φm φp .minus t) u :=
    fun t u h1 h2 => ratio_mono (min_le_left _ _) (hrm t u h1 h2) h1
  have rot2 : ∀ (t u : ℝ), phiTrace P φm φp .plus t < u → u ≤ pmTrace P φm φp .plus t →
      κe * (u - phiTrace P φm φp .plus t)
        ≤ Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t) u :=
    fun t u h1 h2 => ratio_mono (min_le_right _ _) (hrp t u h1 h2) h1
  have hMP1 : ∀ kk t' : ℝ, outer φm φp .minus (P.x0 t') t' + kk ∈ Ioo P.stateLo P.stateHi →
      |deriv (fun s' => psiTilde P φm φp .minus kk s') t'| ≤ MP * |kk| := by
    intro kk t' hh
    refine (hMPm kk t' hh).trans ?_
    exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_refl MP)) (abs_nonneg _)
  have hMP2 : ∀ kk t' : ℝ, outer φm φp .plus (P.x0 t') t' + kk ∈ Ioo P.stateLo P.stateHi →
      |deriv (fun s' => psiTilde P φm φp .plus kk s') t'| ≤ MP * |kk| := by
    intro kk t' hh
    refine (hMPp kk t' hh).trans ?_
    exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_refl MP)) (abs_nonneg _)

  have hsideM : ∀ (t ξ p : ℝ), ξ ∈ layerDomain .minus →
      |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
        |q0T P φm φp .minus p ξ t|
          ≤ ((M₀ + M₁) * Cψ * Cpe) * Real.exp (-(κψ / 2) * |ξ|) := by
    intro t ξ p hξ hp
    have hpr : |p - p₀ t| < r := lt_of_lt_of_le hp (min_le_left _ _)
    have hpc : |p - p₀ t| < min (q / 2) (q' / 2) := lt_of_lt_of_le hp (min_le_right _ _)
    have hs0 : ξ ≤ 0 := hξ
    have hlo := (htube t p hpr).1
    have hhi := (htube t p hpr).2
    have habs := Q0cand_abs_le_of_ratio i .minus hκe0 rot1 hq hq' hgap htube
    have hψpos : ∀ s ∈ Iic (0 : ℝ),
        0 < familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p :=
      fun s hs => familyXi_Q0cand_pos i hq hq' hgap htube hp .minus hs
    have hψde : ∀ s ∈ Iic (0 : ℝ),
        familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p
          = deriv (fun y => Q0cand P φm φp .minus y t p) s := by
      intro s hs
      have h1 := derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff .minus hs)
        (Q0slice_xi_hasDerivAt i .minus hs ⟨hlo, hhi⟩)
      show derivWithin (fun z => Q0cand P φm φp .minus z t p) (layerDomain .minus) s = _
      rw [h1]
    have hQle : ∀ s ∈ Iic (0 : ℝ),
        |Q0cand P φm φp .minus s t p|
          ≤ familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p / κe := by
      intro s hs
      rw [le_div_iff₀ hκe0, mul_comm]
      exact habs t p hp s hs
    have hRle : ∀ s ∈ Iic (0 : ℝ), |q0R P φm φp .minus p s t|
        ≤ M₁ * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p| := by
      intro s hs
      have hb := q0R_abs_le i .minus (MP := MP) hMP1 (Q0cand_amp_mem i (side := .minus) hlo hhi hs)
      calc |q0R P φm φp .minus p s t| ≤ MP * |Q0cand P φm φp .minus s t p| := hb
        _ ≤ MP * (familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p / κe) :=
            mul_le_mul_of_nonneg_left (hQle s hs) hMP0
        _ = M₁ * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p| := by
            rw [hM1def, abs_of_pos (hψpos s hs)]
            ring
    have hψtail : ∀ s ∈ Iic (0 : ℝ),
        |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p|
          ≤ Cψ * Real.exp (-κψ * |s|) := by
      intro s hs
      have hde := hψde s hs
      have hb := hψt .minus t s p hs hpc
      rw [hde]
      have hpos : 0 < deriv (fun y => Q0cand P φm φp .minus y t p) s := by
        rw [← hde]; exact hψpos s hs
      rw [abs_of_pos hpos] at hb ⊢
      exact hb
    have hdv : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt (fun y => q0T P φm φp .minus p y t)
        (coefPair P .minus (outer φm φp .minus (P.x0 t) t + Q0cand P φm φp .minus s t p, t)
            * q0T P φm φp .minus p s t + q0R P φm φp .minus p s t) (Iic 0) s := by
      intro s hs
      have h := q0T_ode i .minus (p := p) (t := t) (ξ := s) hs (htube t p hpr)
      have hval : q0T P φm φp .minus p s t
            * coefPair P .minus (outer φm φp .minus (P.x0 t) t + Q0cand P φm φp .minus s t p, t)
            + Q0cand P φm φp .minus s t p
              * ∫ x in (0 : ℝ)..1, psiIntD P φm φp .minus (Q0cand P φm φp .minus s t p) t x
          = coefPair P .minus (outer φm φp .minus (P.x0 t) t + Q0cand P φm φp .minus s t p, t)
              * q0T P φm φp .minus p s t + q0R P φm φp .minus p s t := by
        simp only [q0R]; ring
      rwa [hval] at h
    have hdψ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt
        (fun y => familyXi (layerDomain .minus) (Q0cand P φm φp .minus) y t p)
        (coefPair P .minus (outer φm φp .minus (P.x0 t) t + Q0cand P φm φp .minus s t p, t)
          * familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p) (Iic 0) s := by
      intro s hs
      have hx := (Q0cand_familyClass i htube .minus).has_xixi s t p hs hpr
      have hode := Q0cand_ode i .minus s t p hs hlo hhi
      rw [hode] at hx
      have hamp := Q0cand_amp_mem i (side := .minus) hlo hhi hs
      have hA : sideA P .minus (outer φm φp .minus (P.x0 t) t + Q0cand P φm φp .minus s t p)
            (P.x0 t) t 0
          = coefPair P .minus (outer φm φp .minus (P.x0 t) t + Q0cand P φm φp .minus s t p, t) := by
        rw [coefPair_eq_sideCoeff P .minus (Ioo_subset_Icc_self hamp)]
        exact (sideCoeff_eq_sideA (Ioo_subset_Icc_self hamp)).symm
      rw [hA] at hx
      exact hx
    have hM0' : |q0T P φm φp .minus p 0 t|
        ≤ M₀ * |familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t p| := by
      have hb := q0T_boundary i .minus hlo hhi
      have hΦ := hPhi .minus t p hpr
      have hψ0pos : 0 < familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t p :=
        lt_of_lt_of_le hd hΦ
      have h1 : |deriv (fun s => outer φm φp .minus (P.x0 s) s) t| ≤ MF :=
        le_trans (hMFm t) (le_max_left _ _)
      have h2 : MF ≤ MF / d * familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t p := by
        have h3 : MF / d * d = MF := by field_simp
        calc MF = MF / d * d := h3.symm
          _ ≤ MF / d * familyXi (layerDomain .minus) (Q0cand P φm φp .minus) 0 t p :=
              mul_le_mul_of_nonneg_left hΦ (by positivity)
      rw [hb, abs_neg, abs_of_pos hψ0pos, hM0def]
      exact le_trans h1 h2
    have hres := ratio_tail (v := fun s => q0T P φm φp .minus p s t)
      (ψ := fun s => familyXi (layerDomain .minus) (Q0cand P φm φp .minus) s t p)
      (A := fun s => coefPair P .minus
        (outer φm φp .minus (P.x0 t) t + Q0cand P φm φp .minus s t p, t))
      (R := fun s => q0R P φm φp .minus p s t)
      (M₀ := M₀) (M₁ := M₁) (Cψ := Cψ) (Cp := Cpe) (κ := κψ)
      hM00 hM10 hCψ.le hκψ hdv hdψ (q0R_continuousOn i .minus (htube t p hpr))
      (ne_of_gt (hψpos 0 (mem_Iic.mpr le_rfl))) (fun s hs => ne_of_gt (hψpos s hs))
      hM0' hRle hψtail hexpM
    exact hres ξ hξ
  have hsideP : ∀ (t ξ p : ℝ), ξ ∈ layerDomain .plus →
      |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
        |q0T P φm φp .plus p ξ t|
          ≤ ((M₀ + M₁) * Cψ * Cpe) * Real.exp (-(κψ / 2) * |ξ|) := by
    intro t ξ p hξ hp
    have hpr : |p - p₀ t| < r := lt_of_lt_of_le hp (min_le_left _ _)
    have hpc : |p - p₀ t| < min (q / 2) (q' / 2) := lt_of_lt_of_le hp (min_le_right _ _)
    have hs0 : (0 : ℝ) ≤ ξ := hξ
    have hlo := (htube t p hpr).1
    have hhi := (htube t p hpr).2
    have hRle : ∀ s ∈ layerDomain .plus, |q0R P φm φp .plus p s t|
        ≤ M₁ * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t p| := by
      intro s hs
      have habs := Q0cand_abs_le_of_ratio i .plus hκe0 rot2 hq hq' hgap htube
      have hQle : |Q0cand P φm φp .plus s t p|
          ≤ familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t p / κe := by
        rw [le_div_iff₀ hκe0, mul_comm]
        exact habs t p hp s hs
      have hψpos := familyXi_Q0cand_pos i hq hq' hgap htube hp .plus hs
      have hb := q0R_abs_le i .plus (MP := MP) hMP2 (Q0cand_amp_mem i (side := .plus) hlo hhi hs)
      calc |q0R P φm φp .plus p s t| ≤ MP * |Q0cand P φm φp .plus s t p| := hb
        _ ≤ MP * (familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t p / κe) :=
            mul_le_mul_of_nonneg_left hQle hMP0
        _ = M₁ * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) s t p| := by
            rw [hM1def, abs_of_pos hψpos]
            ring
    have hψtailP : ∀ s ∈ Iic (0 : ℝ),
        |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t p|
          ≤ Cψ * Real.exp (-κψ * |s|) := by
      intro s hs
      have hs' : (-s) ∈ layerDomain .plus := by
        simp only [layerDomain, mem_Ici]
        have h0 : s ≤ 0 := hs
        linarith
      have hdpos := familyXi_Q0cand_pos i hq hq' hgap htube hp .plus hs'
      have hde : familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t p
          = deriv (fun y => Q0cand P φm φp .plus y t p) (-s) := by
        have h1 := derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff .plus hs')
          (Q0slice_xi_hasDerivAt i .plus hs' ⟨hlo, hhi⟩)
        show derivWithin (fun z => Q0cand P φm φp .plus z t p) (layerDomain .plus) (-s) = _
        rw [h1]
      have hb := hψt .plus t (-s) p hs' hpc
      rw [hde]
      rw [abs_neg] at hb
      have hpos : 0 < deriv (fun y => Q0cand P φm φp .plus y t p) (-s) := by
        rw [← hde]; exact hdpos
      rw [abs_of_pos hpos] at hb ⊢
      exact hb
    have hdv : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt (fun y => q0T P φm φp .plus p (-y) t)
        ((-coefPair P .plus (outer φm φp .plus (P.x0 t) t + Q0cand P φm φp .plus (-s) t p, t))
            * q0T P φm φp .plus p (-s) t + (-q0R P φm φp .plus p (-s) t)) (Iic 0) s := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by
        have h0 : s ≤ 0 := hs
        linarith
      have hbase : HasDerivAt (fun y => q0T P φm φp .plus p y t)
          (q0T P φm φp .plus p (-s) t
            * coefPair P .plus (outer φm φp .plus (P.x0 t) t + Q0cand P φm φp .plus (-s) t p, t)
            + q0R P φm φp .plus p (-s) t) (-s) := by
        have h := q0T_xi_hasDerivAt i .plus hs' (htube t p hpr)
        rw [q0T_xi_value i .plus hs' (htube t p hpr)] at h
        simpa only [q0R] using h
      have hrefl := hasDerivAt_neg_comp hbase
      refine hrefl.hasDerivWithinAt.congr_deriv ?_
      ring
    have hdψ : ∀ s ∈ Iic (0 : ℝ), HasDerivWithinAt
        (fun y => familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-y) t p)
        ((-coefPair P .plus (outer φm φp .plus (P.x0 t) t + Q0cand P φm φp .plus (-s) t p, t))
          * familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t p) (Iic 0) s := by
      intro s hs
      have hs' : (0 : ℝ) ≤ -s := by
        have h0 : s ≤ 0 := hs
        linarith
      have hx := (Q0cand_familyClass i htube .plus).has_xixi (-s) t p hs' hpr
      have hode := Q0cand_ode i .plus (-s) t p hs' hlo hhi
      rw [hode] at hx
      have hamp := Q0cand_amp_mem i (side := .plus) hlo hhi hs'
      have hA : sideA P .plus (outer φm φp .plus (P.x0 t) t + Q0cand P φm φp .plus (-s) t p)
            (P.x0 t) t 0
          = coefPair P .plus (outer φm φp .plus (P.x0 t) t + Q0cand P φm φp .plus (-s) t p, t) := by
        rw [coefPair_eq_sideCoeff P .plus (Ioo_subset_Icc_self hamp)]
        exact (sideCoeff_eq_sideA (Ioo_subset_Icc_self hamp)).symm
      rw [hA] at hx
      have hrefl := hasDerivWithinAt_neg_comp_neg hx
      refine hrefl.congr_deriv ?_
      ring
    have hM0' : |q0T P φm φp .plus p 0 t|
        ≤ M₀ * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t p| := by
      have hb := q0T_boundary i .plus hlo hhi
      have hΦ := hPhi .plus t p hpr
      have hψ0pos : 0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t p :=
        lt_of_lt_of_le hd hΦ
      have h1 : |deriv (fun s => outer φm φp .plus (P.x0 s) s) t| ≤ MF :=
        le_trans (hMFp t) (le_max_right _ _)
      have h2 : MF ≤ MF / d * familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t p := by
        have h3 : MF / d * d = MF := by field_simp
        calc MF = MF / d * d := h3.symm
          _ ≤ MF / d * familyXi (layerDomain .plus) (Q0cand P φm φp .plus) 0 t p :=
              mul_le_mul_of_nonneg_left hΦ (by positivity)
      rw [hb, abs_neg, abs_of_pos hψ0pos, hM0def]
      exact le_trans h1 h2
    have hRcP : ContinuousOn (fun s => -q0R P φm φp .plus p (-s) t) (Iic (0 : ℝ)) := by
      have h0 := q0R_continuousOn i .plus (htube t p hpr)
      have hmap : MapsTo (fun y : ℝ => -y) (Iic 0) (Ici 0) := fun y hy => by
        simp only [mem_Iic, mem_Ici] at hy ⊢
        linarith
      have h1 : ContinuousOn (fun s => q0R P φm φp .plus p (-s) t) (Iic 0) :=
        h0.comp continuous_neg.continuousOn hmap
      exact h1.neg
    have hRle' : ∀ s ∈ Iic (0 : ℝ), |(-q0R P φm φp .plus p (-s) t)|
        ≤ M₁ * |familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t p| := by
      intro s hs
      have hs' : (-s) ∈ layerDomain .plus := by
        simp only [layerDomain, mem_Ici]
        have h0 : s ≤ 0 := hs
        linarith
      rw [abs_neg]
      exact hRle (-s) hs'
    have hψposP : ∀ s ∈ Iic (0 : ℝ),
        0 < familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t p := by
      intro s hs
      have hs' : (-s) ∈ layerDomain .plus := by
        simp only [layerDomain, mem_Ici]
        have h0 : s ≤ 0 := hs
        linarith
      exact familyXi_Q0cand_pos i hq hq' hgap htube hp .plus hs'
    have hres := ratio_tail (v := fun s => q0T P φm φp .plus p (-s) t)
      (ψ := fun s => familyXi (layerDomain .plus) (Q0cand P φm φp .plus) (-s) t p)
      (A := fun s => -coefPair P .plus
        (outer φm φp .plus (P.x0 t) t + Q0cand P φm φp .plus (-s) t p, t))
      (R := fun s => -q0R P φm φp .plus p (-s) t)
      (M₀ := M₀) (M₁ := M₁) (Cψ := Cψ) (Cp := Cpe) (κ := κψ)
      hM00 hM10 hCψ.le hκψ hdv hdψ hRcP
      (by simpa only [neg_zero] using ne_of_gt (hψposP 0 (mem_Iic.mpr le_rfl)))
      (fun s hs => by simpa only [neg_zero] using ne_of_gt (hψposP s hs))
      (by simpa only [neg_zero] using hM0') hRle' hψtailP hexpM
    have hfinal := hres (-ξ) (mem_Iic.mpr (by linarith))
    rw [neg_neg, abs_neg] at hfinal
    exact hfinal
  refine ⟨((M₀ + M₁) * Cψ * Cpe) + 1, κψ / 2, by positivity, half_pos hκψ, ?_⟩
  intro side t ξ p hξ hp
  cases side
  · exact (hsideM t ξ p hξ hp).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  · exact (hsideP t ξ p hξ hp).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
end Rev128SecondOrderBarrier
