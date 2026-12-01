import SingularPerturbation.SecondOrder.Rev128SecFamRatio

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
theorem deriv_Qfam_eq_Qm_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    deriv (fun y => Qfam P φm φp q q' .minus (p₀ t) y t) 0 = deriv (fun y => Qm y t) 0 := by
  have hp0 : p₀ t ∈ Ioo (traceM P φm t) (traceP P φp t) := i.tr.in_interval t
  have hlt := pclamp_lt_pm i hq hq' hgap .minus t (p₀ t)
  have hpc : pclamp P φm φp q q' .minus t (p₀ t) = p₀ t := by
    have hp : |p₀ t - p₀ t| < r := by simpa using hr0
    exact pclamp_eq_minus i (fun s => (hgap s).1) (fun s => (hgap s).2) hr hp
  have h1 : HasDerivAt (fun y => Qm y t)
      (Diplom.FF (fun y => P.Am y (P.x0 t) t 0) (φm (P.x0 t) t) (φm (P.x0 t) t + Qm 0 t)) 0 :=
    (qf.L t).first_integral 0 le_rfl
  have h2 : HasDerivAt (fun y => Qfam P φm φp q q' .minus (p₀ t) y t)
      (Diplom.FF (famCoeff P .minus t) (phiTrace P φm φp .minus t)
        (phiTrace P φm φp .minus t + Qfam P φm φp q q' .minus (p₀ t) 0 t)) 0 := by
    have h := Qloc_ode i hq hq' hgap .minus (ξ := 0) (t := t) (p := p₀ t) le_rfl
    simpa only [Qfam, Qloc_eq_famQ0] using h
  rw [h1.deriv, h2.deriv]
  have hb := Qloc_boundary i hq hq' hgap .minus t (p₀ t)
  have hamp : traceM P φm t + Qfam P φm φp q q' .minus (p₀ t) 0 t = p₀ t := by
    have hb' : Qfam P φm φp q q' .minus (p₀ t) 0 t
        = pclamp P φm φp q q' .minus t (p₀ t) - traceM P φm t := by
      simpa only [Qfam, phiTrace] using hb
    rw [hb', hpc]; ring
  have hmatch : φm (P.x0 t) t + Qm 0 t = p₀ t := by
    have := (qf.L t).match_value
    linarith
  have hfamI : traceM P φm t ∈ sideIv P .minus := sliceA_mem i t .minus
  have hampI : p₀ t ∈ sideIv P .minus := by
    simp only [sideIv]
    have h1 : traceM P φm t ∈ Icc P.stateLo P.stateHi := rangeM i t
    have h2 : traceP P φp t ∈ Icc P.stateLo P.stateHi := rangeP i t
    exact ⟨by linarith [h1.1, hp0.1], by linarith [h2.2, hp0.2]⟩
  simp only [phiTrace]
  rw [hamp, hmatch]
  exact FF_famCoeff_eq i .minus t hfamI hampI
theorem deriv_Qfam_eq_Qm (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {z t : ℝ} (hz : z ≤ 0) :
    deriv (fun y => Qfam P φm φp q q' .minus (p₀ t) y t) z = deriv (fun y => Qm y t) z := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · have hev : (fun y => Qfam P φm φp q q' .minus (p₀ t) y t) =ᶠ[𝓝 z] (fun y => Qm y t) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt)
        (fun y hy => Qfam_eq_Qm i hq hq' hgap hr hr0 qf (t := t) hy)
    exact hev.deriv_eq
  · subst heq
    exact deriv_Qfam_eq_Qm_zero i hq hq' hgap hr hr0 qf t
theorem Qfam_eq_Qm_all (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {z t : ℝ} (hz : z ≤ 0) :
    Qfam P φm φp q q' .minus (p₀ t) z t = Qm z t := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact Qfam_eq_Qm i hq hq' hgap hr hr0 qf (t := t) hlt
  · subst heq
    have hpc : pclamp P φm φp q q' .minus t (p₀ t) = p₀ t := by
      have hp : |p₀ t - p₀ t| < r := by simpa using hr0
      exact pclamp_eq_minus i (fun s => (hgap s).1) (fun s => (hgap s).2) hr hp
    have hb := Qloc_boundary i hq hq' hgap .minus t (p₀ t)
    have hb' : Qfam P φm φp q q' .minus (p₀ t) 0 t
        = pclamp P φm φp q q' .minus t (p₀ t) - traceM P φm t := by
      simpa only [Qfam, phiTrace] using hb
    have hm : Qm 0 t = p₀ t - traceM P φm t := by
      have := (qf.L t).match_value
      have hφ : φm (P.x0 t) t = traceM P φm t := rfl
      linarith [this]
    rw [hb', hm, hpc]
theorem Hfam_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {ξ t : ℝ} (hξ : ξ ≤ 0) :
    Hfam (E := E) P φm φp q q' (p₀ t) ξ t
      = DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm ξ t := by
  have hval := Qfam_eq_Qm_all i hq hq' hgap hr hr0 qf (t := t) hξ
  have hderiv := deriv_Qfam_eq_Qm i hq hq' hgap hr hr0 qf (t := t) hξ
  simp only [Hfam, DiplomPhysical.Pullback.FirstMatch.Hm,
    DiplomPhysical.Pullback.WeightedSource.profileSource, hval, hderiv]
noncomputable def dOne (P : EquationData) (φm φp : Field) (E : ℝ) : ℝ → ℝ :=
  fun t => -regular1 P φm φp E .minus (P.x0 t) t
theorem dOne_eq (P : EquationData) (φm φp : Field) (E : ℝ) :
    dOne P φm φp E = fun t => -(DiplomPhysical.Pullback.FirstMatch.Vm P E φm t) := rfl
noncomputable def Q1coef (P : EquationData) (φm φp : Field) (q q' : ℝ) (p : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm (Qfam P φm φp q q' .minus p)
noncomputable def Q1coefX (P : EquationData) (φm φp : Field) (q q' : ℝ) (p : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm
    (Qfam P φm φp q q' .minus p)
noncomputable def Q1L (P : EquationData) (φm φp : Field) (q q' : ℝ) (E : ℝ) (p : ℝ) :
    ℝ → ℝ → ℝ :=
  fun ξ t => DiplomPhysical.Pullback.HalfLineResponse.leftY
    (Q1coef P φm φp q q' p) (Hfam (E := E) P φm φp q q' p) (dOne P φm φp E) ξ t
theorem dOne_continuous (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    Continuous (dOne P φm φp E) := by
  have h := (sideFacts_minus i hq hq' hgap p).cv
  have heq : dOne P φm φp E = fun t => -(DiplomPhysical.Pullback.FirstMatch.Vm P E φm t) := rfl
  rw [heq]
  exact h.neg
theorem dOne_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    Function.Periodic (dOne P φm φp E) P.T := by
  have h := (sideFacts_minus i hq hq' hgap p).pv
  have heq : dOne P φm φp E = fun t => -(DiplomPhysical.Pullback.FirstMatch.Vm P E φm t) := rfl
  rw [heq]
  intro t
  simp only [h t]
theorem Q1L_jets (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (_hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, ξ ≤ 0 → |Hfam (E := E) P φm φp q q' p ξ t| ≤ C * Real.exp (-k * |ξ|)) :
    ContinuousOn (Function.uncurry (Q1L P φm φp q q' E p)) leftStrip ∧
      ContinuousOn (Function.uncurry (fun ξ t =>
        DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' p)
          (Hfam (E := E) P φm φp q q' p) (dOne P φm φp E) ξ t)) leftStrip ∧
      (∀ ξ ≤ 0, Function.Periodic ((Q1L P φm φp q q' E p) ξ) P.T ∧
        Function.Periodic (fun t => DiplomPhysical.Pullback.HalfLineResponse.leftV
          (Q1coef P φm φp q q' p) (Hfam (E := E) P φm φp q q' p) (dOne P φm φp E) ξ t) P.T) ∧
      (∀ t, (Q1L P φm φp q q' E p) 0 t = dOne P φm φp E t) ∧
      (∀ t ξ, ξ ≤ 0 → HasDerivWithinAt (fun z => (Q1L P φm φp q q' E p) z t)
        (DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' p)
          (Hfam (E := E) P φm φp q q' p) (dOne P φm φp E) ξ t) (Iic 0) ξ) := by
  have h := sideFacts_minus i hq hq' hgap p
  have := DiplomPhysical.Pullback.HalfLineResponse.left_jet h.coeff.cont h.rhs.cont
    (dOne_continuous i hq hq' hgap p) h.coeff.per h.rhs.per (dOne_periodic i hq hq' hgap p)
    h.dx hk hbd
  refine ⟨this.1, this.2.1, this.2.2.1, fun t => (this.2.2.2.1 t).1, fun t ξ hξ => (this.2.2.2.2 t ξ hξ).1⟩
theorem Q1L_field (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (_hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, ξ ≤ 0 → |Hfam (E := E) P φm φp q q' p ξ t| ≤ C * Real.exp (-k * |ξ|)) :
    DiplomPhysical.Pullback.FirstMatch.Field (Iic 0) P.T (Q1L P φm φp q q' E p) := by
  obtain ⟨h1, -, h3, -, -⟩ := Q1L_jets i hq hq' hgap p _hC hk hbd
  exact ⟨h1, fun ξ hξ => (h3 ξ hξ).1⟩
theorem Q1L_value (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (_hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, ξ ≤ 0 → |Hfam (E := E) P φm φp q q' p ξ t| ≤ C * Real.exp (-k * |ξ|)) :
    ∀ t, Q1L P φm φp q q' E p 0 t = -regular1 P φm φp E .minus (P.x0 t) t := by
  obtain ⟨-, -, -, h4, -⟩ := Q1L_jets i hq hq' hgap p _hC hk hbd
  intro t
  rw [h4 t]
  rfl
theorem Q1L_equation (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (_hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, ξ ≤ 0 → |Hfam (E := E) P φm φp q q' p ξ t| ≤ C * Real.exp (-k * |ξ|)) :
    ∀ t ξ, ξ ≤ 0 → layerOp (Iic 0) (Q1coef P φm φp q q' p) (Q1coefX P φm φp q q' p)
      (fun ξ t => Q1L P φm φp q q' E p ξ t) ξ t
        = Hfam (E := E) P φm φp q q' p ξ t := by
  have h := sideFacts_minus i hq hq' hgap p
  exact leftY_layerOp h.coeff.cont h.rhs.cont (dOne_continuous i hq hq' hgap p) h.coeff.per
    h.rhs.per (dOne_periodic i hq hq' hgap p) h.dx hk hbd
theorem Q1coef_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ t ξ, ξ ≤ -R → μ ≤ Q1coef P φm φp q q' p ξ t := by
  obtain ⟨c, hc, hratio⟩ := exists_ratio i hq hq' hgap .minus
  have hQ := Qloc_tail_of i .minus hc hratio hq hq' hgap
  have h12 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  obtain ⟨δ, hδ, μ, hμ, H⟩ := DiplomPhysical.Pullback.LayerTailSign.positive_periodic_tube
    (A := fun y t => sliceA P .minus y t) i.h.geometry.period_pos
    ((contDiffOn_sliceA i .minus).of_le h12) (fun y hy t => sliceA_periodic i .minus hy t)
    (continuous_trace i .minus) (traceM_periodic i) (fun t => rangeM i t)
    (fun t => sliceA_phiTrace_pos i .minus t)
  obtain ⟨R, hR, small⟩ := DiplomPhysical.Pullback.LayerTailSign.tail_radius
    (C := P.stateHi - P.stateLo) hc hδ
  refine ⟨R, hR, μ, hμ, fun t ξ hξ => ?_⟩
  have hz : ξ ≤ 0 := by linarith
  have hsmall : (P.stateHi - P.stateLo) * Real.exp (c * ξ) ≤ δ := by
    have h2 := small (-ξ) (by linarith)
    rwa [neg_mul_neg] at h2
  have hdec := hQ t ξ p hz
  have hmem : traceM P φm t + Qloc P φm φp q q' .minus ξ t p ∈ sideIv P .minus :=
    Qloc_mem i hq hq' hgap .minus (ξ := ξ) (t := t) (p := p) hz
  have hampl : |traceM P φm t + Qloc P φm φp q q' .minus ξ t p - traceM P φm t| ≤ δ := by
    rw [show traceM P φm t + Qloc P φm φp q q' .minus ξ t p - traceM P φm t
        = Qloc P φm φp q q' .minus ξ t p from by ring]
    exact le_trans hdec hsmall
  exact H t (traceM P φm t + Qloc P φm φp q q' .minus ξ t p) hmem hampl
theorem Q1L_decay (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k)
    (hbd : ∀ t ξ, ξ ≤ 0 → |Hfam (E := E) P φm φp q q' p ξ t| ≤ C * Real.exp (-k * |ξ|)) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ l : ℝ, 0 < l ∧ ∀ t ξ, ξ ≤ 0 →
      |Q1L P φm φp q q' E p ξ t|
        + |DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' p)
            (Hfam (E := E) P φm φp q q' p) (dOne P φm φp E) ξ t|
        ≤ C' * Real.exp (-l * |ξ|) := by
  obtain ⟨A, hA0, hA⟩ := exists_sliceA_bound i .minus
  obtain ⟨R, hR, μ, hμ, htail⟩ := Q1coef_tail i hq hq' hgap p
  obtain ⟨D, hD0, hD⟩ := DiplomPhysical.Pullback.WeightedSource.bounded_phase i.h.geometry.period_pos
    (dOne_continuous i hq hq' hgap p) (dOne_periodic i hq hq' hgap p)
  have h := sideFacts_minus i hq hq' hgap p
  have cap : ∀ t x, x ≤ 0 → |Q1coef P φm φp q q' p x t| ≤ A := by
    intro t x hx
    have h1 : Q1coef P φm φp q q' p x t
        = sliceA P .minus (traceM P φm t + Qloc P φm φp q q' .minus x t p) t := rfl
    rw [h1]
    exact hA t _ (Qloc_mem i hq hq' hgap .minus (ξ := x) (t := t) (p := p) hx)
  have hmain := DiplomPhysical.Pullback.HalfLineResponse.left_decay (a := Q1coef P φm φp q q' p)
    (H := Hfam (E := E) P φm φp q q' p) (d := dOne P φm φp E) h.coeff.cont hA0 hC hD0 hR.le hμ hk
    cap htail hbd hD
  dsimp only at hmain
  refine ⟨max 1 (1 + (1 + A) * (Real.exp ((A + μ) * R) * (D + C / k / (μ - min μ k / 2))) + C / k),
    lt_of_lt_of_le one_pos (le_max_left _ _), min μ k / 2, half_pos (lt_min hμ hk), ?_⟩
  intro t ξ hξ
  exact le_trans (hmain t ξ hξ)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
theorem Q1coef_eq_fixed (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {z t : ℝ} (hz : z ≤ 0) :
    DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm (Qfam P φm φp q q' .minus (p₀ t)) z t
      = DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t := by
  have h1 := Qfam_eq_Qm_all i hq hq' hgap hr hr0 qf (t := t) hz
  simp only [DiplomPhysical.Pullback.FirstMatch.layerA]
  rw [h1]
theorem Q1coefX_eq_fixed (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {z t : ℝ} (hz : z ≤ 0) :
    DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm
        (Qfam P φm φp q q' .minus (p₀ t)) z t
      = DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t := by
  have h1 := Qfam_eq_Qm_all i hq hq' hgap hr hr0 qf (t := t) hz
  have h2 := deriv_Qfam_eq_Qm i hq hq' hgap hr hr0 qf (t := t) hz
  simp only [DiplomPhysical.Pullback.FirstMatch.layerAx]
  rw [h1, h2]
theorem Q1_bridge_fixed_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {C k : ℝ} (hC : 0 ≤ C)
    (hk : 0 < k)
    (t : ℝ)
    (hbd : ∀ s ξ, ξ ≤ 0 → |Hfam (E := E) P φm φp q q' (p₀ t) ξ s| ≤ C * Real.exp (-k * |ξ|)) :
    ∀ z ≤ 0, fixedLayer1 P φm φp Qm Qp E .minus z t
      = Q1L P φm φp q q' E (p₀ t) z t
        + p1 P φm φp Qm Qp E t * familyP (Q0cand P φm φp .minus) z t (p₀ t) := by
  have h := sideFacts_minus i hq hq' hgap (p₀ t)
  obtain ⟨-, -, -, -, hjet⟩ := DiplomPhysical.Pullback.HalfLineResponse.left_jet
    h.coeff.cont h.rhs.cont (dOne_continuous i hq hq' hgap (p₀ t)) h.coeff.per h.rhs.per
    (dOne_periodic i hq hq' hgap (p₀ t)) h.dx hk (B := C) (k := k) hbd
  obtain ⟨C', hC', l, hl, hb⟩ := Q1L_decay (C := C) (k := k) i hq hq' hgap (p₀ t) hC hk hbd
  have lQ1 : Tendsto (fun z => Q1L P φm φp q q' E (p₀ t) z t) atBot (𝓝 0) := by
    refine tendsto_zero_of_abs_exp_bound (C := C') hl (fun z hz => ?_)
    have h2 := hb t z hz
    have h3 : |Q1L P φm φp q q' E (p₀ t) z t| ≤ C' * Real.exp (-l * |z|) := by
      calc |Q1L P φm φp q q' E (p₀ t) z t|
          ≤ |Q1L P φm φp q q' E (p₀ t) z t|
            + |DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' (p₀ t))
                (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t| :=
            le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ C' * Real.exp (-l * |z|) := h2
    rw [abs_of_nonpos hz] at h3 ⊢
    exact h3
  have lV1 : Tendsto (fun z => DiplomPhysical.Pullback.HalfLineResponse.leftV
      (Q1coef P φm φp q q' (p₀ t)) (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t)
      atBot (𝓝 0) := by
    refine tendsto_zero_of_abs_exp_bound (C := C') hl (fun z hz => ?_)
    have h2 := hb t z hz
    have h3 : |DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' (p₀ t))
        (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t| ≤ C' * Real.exp (-l * |z|) := by
      calc |DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' (p₀ t))
            (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t|
          ≤ |Q1L P φm φp q q' E (p₀ t) z t|
            + |DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' (p₀ t))
                (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t| :=
            le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ C' * Real.exp (-l * |z|) := h2
    rw [abs_of_nonpos hz] at h3 ⊢
    exact h3
  have hQ1 : ∀ z ≤ 0, HasDerivWithinAt (fun z => Q1L P φm φp q q' E (p₀ t) z t)
      (DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' (p₀ t))
        (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t) (Iic 0) z :=
    fun z hz => (hjet t z hz).1
  have hV1 : ∀ z ≤ 0, HasDerivWithinAt (fun z => DiplomPhysical.Pullback.HalfLineResponse.leftV
      (Q1coef P φm φp q q' (p₀ t)) (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t)
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm Qm z t
        * Q1L P φm φp q q' E (p₀ t) z t
        + DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Qm z t
          * DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' (p₀ t))
            (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t
        + DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm z t) (Iic 0) z := by
    intro z hz
    have h2 := (hjet t z hz).2
    rw [Q1coefX_eq_fixed i hq hq' hgap hr hr0 qf (t := t) hz,
      Q1coef_eq_fixed i hq hq' hgap hr hr0 qf (t := t) hz,
      Hfam_p0 i hq hq' hgap hr hr0 qf (t := t) hz] at h2
    exact h2
  have h0 : Q1L P φm φp q q' E (p₀ t) 0 t = -regular1 P φm φp E .minus (P.x0 t) t :=
    Q1L_value i hq hq' hgap (p₀ t) hC hk hbd t
  have hbr := Q1_bridge_of_solves_minus i qf t
    (Q1 := fun z => Q1L P φm φp q q' E (p₀ t) z t)
    (V1 := fun z => DiplomPhysical.Pullback.HalfLineResponse.leftV (Q1coef P φm φp q q' (p₀ t))
      (Hfam (E := E) P φm φp q q' (p₀ t)) (dOne P φm φp E) z t) hQ1 hV1 h0 lQ1 lV1
  intro z hz
  have h1 := hbr z hz
  linarith
end Rev128SecondOrderBarrier
