import SingularPerturbation.SecondOrder.Rev128SecFamJoint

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
noncomputable def pclamp (P : EquationData) (φm φp : Field) (q q' : ℝ) : Side → ℝ → ℝ → ℝ
  | .minus => fun t p =>
      max (phiTrace P φm φp .minus t + q / 2) (min (pmTrace P φm φp .minus t - q' / 2) p)
  | .plus => fun t p =>
      max (phiTrace P φm φp .plus t + q' / 2) (min (pmTrace P φm φp .plus t - q / 2) (-p))
theorem continuous_pclamp (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Continuous (fun z : ℝ × ℝ => pclamp P φm φp q q' side z.1 z.2) := by
  have h1 : Continuous (fun z : ℝ × ℝ => phiTrace P φm φp side z.1) :=
    (continuous_phiTrace i side).comp continuous_fst
  have h2 : Continuous (fun z : ℝ × ℝ => pmTrace P φm φp side z.1) :=
    (continuous_pmTrace i side).comp continuous_fst
  cases side
  · exact (h1.add continuous_const).max (h2.sub continuous_const |>.min continuous_snd)
  · exact (h1.add continuous_const).max (h2.sub continuous_const |>.min continuous_snd.neg)
theorem pclamp_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (p : ℝ) :
    Function.Periodic (fun t => pclamp P φm φp q q' side t p) P.T := by
  intro t
  have h1 := traceM_periodic i t
  have h2 := traceP_periodic i t
  cases side
  · simp only [pclamp, phiTrace, pmTrace, h1, h2]
  · simp only [pclamp, phiTrace, pmTrace, h1, h2]
theorem pclamp_lt_pm (_i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) (t p : ℝ) :
    phiTrace P φm φp side t < pclamp P φm φp q q' side t p ∧
      pclamp P φm φp q q' side t p < pmTrace P φm φp side t := by
  have hg := hgap t
  have hlen : traceP P φp t - traceM P φm t ≥ q + q' := by linarith [hg.1, hg.2]
  cases side
  · have h1 : phiTrace P φm φp .minus t + q / 2 < pmTrace P φm φp .minus t - q' / 2 := by
      simp only [phiTrace, pmTrace]; linarith
    have h2 : pmTrace P φm φp .minus t - q' / 2 < pmTrace P φm φp .minus t := by linarith
    refine ⟨?_, ?_⟩
    · have : phiTrace P φm φp .minus t + q / 2 ≤ pclamp P φm φp q q' .minus t p := le_max_left _ _
      linarith
    · have h3 : pclamp P φm φp q q' .minus t p ≤ pmTrace P φm φp .minus t - q' / 2 :=
        max_le h1.le (min_le_left _ _)
      linarith
  · have h1 : phiTrace P φm φp .plus t + q' / 2 < pmTrace P φm φp .plus t - q / 2 := by
      simp only [phiTrace, pmTrace]; linarith
    have h2 : pmTrace P φm φp .plus t - q / 2 < pmTrace P φm φp .plus t := by linarith
    refine ⟨?_, ?_⟩
    · have : phiTrace P φm φp .plus t + q' / 2 ≤ pclamp P φm φp q q' .plus t p := le_max_left _ _
      linarith
    · have h3 : pclamp P φm φp q q' .plus t p ≤ pmTrace P φm φp .plus t - q / 2 :=
        max_le h1.le (min_le_left _ _)
      linarith
theorem pclamp_eq_minus (_i : SecondBarrierInputsSimple P φm φp p₀ E) (hgapm : ∀ t, traceM P φm t + q ≤ p₀ t)
    (hgapM : ∀ t, p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) {t p : ℝ} (hp : |p - p₀ t| < r) :
    pclamp P φm φp q q' .minus t p = p := by
  have hg1 : traceM P φm t + q ≤ p₀ t := hgapm t
  have hg2 : p₀ t + q' ≤ traceP P φp t := hgapM t
  have hr₁ : r ≤ q / 2 := le_trans hr (min_le_left _ _)
  have hr₂ : r ≤ q' / 2 := le_trans hr (min_le_right _ _)
  have hp' := abs_lt.mp hp
  have hlo : traceM P φm t + q / 2 < p := by linarith [hp'.1, hg1]
  have hhi : p < traceP P φp t - q' / 2 := by linarith [hp'.2, hg2]
  simp only [pclamp, phiTrace, pmTrace]
  rw [min_eq_right hhi.le, max_eq_right hlo.le]
theorem pclamp_eq_plus (_i : SecondBarrierInputsSimple P φm φp p₀ E) (hgapm : ∀ t, traceM P φm t + q ≤ p₀ t)
    (hgapM : ∀ t, p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) {t p : ℝ} (hp : |p - p₀ t| < r) :
    pclamp P φm φp q q' .plus t p = -p := by
  have hg1 : traceM P φm t + q ≤ p₀ t := hgapm t
  have hg2 : p₀ t + q' ≤ traceP P φp t := hgapM t
  have hr₁ : r ≤ q / 2 := le_trans hr (min_le_left _ _)
  have hr₂ : r ≤ q' / 2 := le_trans hr (min_le_right _ _)
  have hp' := abs_lt.mp hp
  have h1 : -traceP P φp t + q' / 2 < -p := by linarith [hp'.2, hg2]
  have h2 : -p < -traceM P φm t - q / 2 := by linarith [hp'.1, hg1]
  simp only [pclamp, phiTrace, pmTrace]
  rw [min_eq_right h2.le, max_eq_right h1.le]
noncomputable def Qcl (P : EquationData) (φm φp : Field) (q q' : ℝ) : Side → Family
  | .minus => fun ξ t p =>
      famQ0 (famCoeff P .minus t) (phiTrace P φm φp .minus t) (pmTrace P φm φp .minus t)
        ξ (pclamp P φm φp q q' .minus t p)
  | .plus => fun ξ t p =>
      -famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t)
        (-ξ) (pclamp P φm φp q q' .plus t p)
theorem Qcl_eq_Q0cand (i : SecondBarrierInputsSimple P φm φp p₀ E) (_hq : 0 < q) (_hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (side : Side) {ξ t p : ℝ} (hp : |p - p₀ t| < r) :
    Qcl P φm φp q q' side ξ t p = Q0cand P φm φp side ξ t p := by
  cases side
  · simp only [Qcl, Q0cand, pclamp_eq_minus i (fun t => (hgap t).1) (fun t => (hgap t).2) hr hp,
      famCoeff, phiTrace, pmTrace, traceM, traceP]
  · simp only [Qcl, Q0cand, pclamp_eq_plus i (fun t => (hgap t).1) (fun t => (hgap t).2) hr hp,
      famCoeff, phiTrace, pmTrace, traceM, traceP]
noncomputable def sliceA (P : EquationData) : Side → ℝ → ℝ → ℝ
  | .minus => fun y t => P.Am y (P.x0 t) t 0
  | .plus => fun y t => -P.Ap (-y) (P.x0 t) t 0
def sideIv (P : EquationData) : Side → Set ℝ
  | .minus => Icc P.stateLo P.stateHi
  | .plus => Icc (-P.stateHi) (-P.stateLo)
theorem mem_sideIv_minus (_i : SecondBarrierInputsSimple P φm φp p₀ E) {u : ℝ}
    (hu : u ∈ Icc P.stateLo P.stateHi) : u ∈ sideIv P .minus := hu
theorem mem_sideIv_plus (_i : SecondBarrierInputsSimple P φm φp p₀ E) {u : ℝ}
    (hu : u ∈ Icc P.stateLo P.stateHi) : -u ∈ sideIv P .plus := by
  simp only [sideIv]
  exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
theorem sliceA_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) (side : Side) :
    phiTrace P φm φp side t ∈ sideIv P side := by
  cases side
  · exact rangeM i t
  · simp only [sideIv, phiTrace, traceP]
    exact ⟨by linarith [(rangeP i t).2], by linarith [(rangeP i t).1]⟩
theorem sliceA_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {y : ℝ}
    (hy : y ∈ sideIv P side) : Function.Periodic (sliceA P side y) P.T := by
  intro t
  have hx : P.x0 (t + P.T) = P.x0 t := i.h.geometry.interface_periodic t
  cases side
  · simp only [sliceA, hx]
    have hz : (⟨(y, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) ∈ Kminus P E :=
      ⟨⟨hy, interface_mem_left i t⟩, ⟨le_rfl, i.hE.le⟩⟩
    have := i.pAm (⟨(y, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) hz
    simpa only [full] using this
  · simp only [sliceA, hx]
    have hy' : -y ∈ Icc P.stateLo P.stateHi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hz : (⟨(-y, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) ∈ Kplus P E :=
      ⟨⟨hy', interface_mem_right i t⟩, ⟨le_rfl, i.hE.le⟩⟩
    have := i.pAp (⟨(-y, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) hz
    simpa only [full, neg_inj] using this
theorem contDiffOn_sliceA (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (fun z : ℝ × ℝ => sliceA P side z.1 z.2) (sideIv P side ×ˢ univ) := by
  cases side
  · have h3 : ContDiffOn ℝ 3 (full P.Am) (Kminus P E) := i.hAm4.of_le (by norm_num)
    have hmap : ContDiff ℝ 3 (fun z : ℝ × ℝ => (⟨(z.1, P.x0 z.2, z.2), (0:ℝ)⟩ : BoxPoint)) := by
      refine ContDiff.prodMk ?_ contDiff_const
      refine ContDiff.prodMk contDiff_fst ?_
      exact ContDiff.prodMk ((i.hx.of_le (by norm_num)).comp contDiff_snd) contDiff_snd
    have hmem : ∀ z ∈ (sideIv P .minus ×ˢ univ : Set (ℝ × ℝ)),
        (⟨(z.1, P.x0 z.2, z.2), (0:ℝ)⟩ : BoxPoint) ∈ Kminus P E := by
      rintro ⟨y, t⟩ ⟨hy, -⟩
      exact ⟨⟨hy, interface_mem_left i t⟩, ⟨le_rfl, i.hE.le⟩⟩
    have := h3.comp hmap.contDiffOn hmem
    simpa only [sliceA, full, Function.comp_def] using this
  · have h3 : ContDiffOn ℝ 3 (full P.Ap) (Kplus P E) := i.hAp4.of_le (by norm_num)
    have hmap : ContDiff ℝ 3 (fun z : ℝ × ℝ => (⟨(-z.1, P.x0 z.2, z.2), (0:ℝ)⟩ : BoxPoint)) := by
      refine ContDiff.prodMk ?_ contDiff_const
      refine ContDiff.prodMk contDiff_fst.neg ?_
      exact ContDiff.prodMk ((i.hx.of_le (by norm_num)).comp contDiff_snd) contDiff_snd
    have hmem : ∀ z ∈ (sideIv P .plus ×ˢ univ : Set (ℝ × ℝ)),
        (⟨(-z.1, P.x0 z.2, z.2), (0:ℝ)⟩ : BoxPoint) ∈ Kplus P E := by
      rintro ⟨y, t⟩ ⟨hy, -⟩
      refine ⟨⟨?_, interface_mem_right i t⟩, ⟨le_rfl, i.hE.le⟩⟩
      simp only [sideIv] at hy
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hneg : ContDiffOn ℝ 3
        (fun z : ℝ × ℝ => -(full P.Ap (⟨(-z.1, P.x0 z.2, z.2), (0:ℝ)⟩ : BoxPoint)))
        (sideIv P .plus ×ˢ univ) := (h3.comp hmap.contDiffOn hmem).neg
    simpa only [sliceA, full, Function.comp_apply] using hneg
theorem famCoeff_eq_sliceA (_i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {y : ℝ} (hy : y ∈ sideIv P side) : famCoeff P side t y = sliceA P side y t := by
  cases side
  · simp only [famCoeff, sliceA, sideIv] at hy ⊢
    rw [sideCoeff, clampState_eq P hy]
    rfl
  · have hc : clampState P (-y) = -y :=
      clampState_eq P ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simp only [famCoeff, sliceA, reflCoeff, sideCoeff, sideSlice, hc]
theorem FF_famCoeff_eq (_i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ)
    {φ u : ℝ} (hφ : φ ∈ sideIv P side) (hu : u ∈ sideIv P side) :
    Diplom.FF (famCoeff P side t) φ u = Diplom.FF (fun y => sliceA P side y t) φ u := by
  cases side
  · have hφI : φ ∈ Icc P.stateLo P.stateHi := hφ
    have huI : u ∈ Icc P.stateLo P.stateHi := hu
    exact FF_sideCoeff_eq P .minus t hφI huI
  · have hφI : -φ ∈ Icc P.stateLo P.stateHi := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have huI : -u ∈ Icc P.stateLo P.stateHi := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have e1 : Diplom.FF (famCoeff P .plus t) φ u
        = Diplom.FF (sideCoeff P .plus t) (-φ) (-u) := by
      have h := FF_reflCoeff (sideCoeff P .plus t) (-φ) u
      simpa only [famCoeff, neg_neg] using h
    have e2 : Diplom.FF (fun y => sliceA P .plus y t) φ u
        = Diplom.FF (sideSlice P .plus t) (-φ) (-u) := by
      have h := FF_reflCoeff (sideSlice P .plus t) (-φ) u
      rw [show (fun y => sliceA P .plus y t) = reflCoeff (sideSlice P .plus t) from rfl]
      simpa only [neg_neg] using h
    rw [e1, e2]
    exact FF_sideCoeff_eq P .plus t hφI huI
noncomputable def Qloc (P : EquationData) (φm φp : Field) (q q' : ℝ) : Side → Family
  | .minus => fun ξ t p =>
      famQ0 (famCoeff P .minus t) (phiTrace P φm φp .minus t) (pmTrace P φm φp .minus t)
        ξ (pclamp P φm φp q q' .minus t p)
  | .plus => fun ξ t p =>
      famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t)
        ξ (pclamp P φm φp q q' .plus t p)
theorem Qloc_eq_Q0cand_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (_hq : 0 < q)
    (_hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) {ξ t p : ℝ} (hp : |p - p₀ t| < r) :
    Qloc P φm φp q q' .minus ξ t p = Q0cand P φm φp .minus ξ t p := by
  simp only [Qloc, Q0cand, pclamp_eq_minus i (fun t => (hgap t).1) (fun t => (hgap t).2) hr hp,
    famCoeff, phiTrace, pmTrace, traceM, traceP]
theorem continuousAt_Qloc_joint (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) {ξ₀ t₀ p₁ : ℝ} (hξ : ξ₀ ≤ 0) :
    ContinuousAt (fun z : ℝ × (ℝ × ℝ) => Qloc P φm φp q q' side z.1 z.2.1 z.2.2)
      (ξ₀, (t₀, p₁)) := by
  have hlt := pclamp_lt_pm i hq hq' hgap side t₀ p₁
  have hclamp : Continuous (fun z : ℝ × (ℝ × ℝ) => pclamp P φm φp q q' side z.2.1 z.2.2) :=
    (continuous_pclamp i side).comp (continuous_snd.fst.prodMk continuous_snd.snd)
  have hmap : ContinuousAt
      (fun z : ℝ × (ℝ × ℝ) => (z.1, (z.2.1, pclamp P φm φp q q' side z.2.1 z.2.2)))
      (ξ₀, (t₀, p₁)) :=
    continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk hclamp.continuousAt)
  cases side
  · have hb := continuousAt_famQ0_joint (A := famCoeff P .minus) (φ := phiTrace P φm φp .minus)
      (pm := pmTrace P φm φp .minus) (famCore_side i .minus) (continuous_phiTrace i .minus)
      (continuous_pmTrace i .minus) (fun t u h1 h2 => continuousAt_famPsi_side' i .minus h1 h2)
      (ξ₀ := ξ₀) (t₀ := t₀) (q₀ := pclamp P φm φp q q' .minus t₀ p₁) hξ hlt.1 hlt.2
    exact hb.comp (x := (ξ₀, (t₀, p₁)))
      (f := fun z : ℝ × (ℝ × ℝ) => (z.1, (z.2.1, pclamp P φm φp q q' .minus z.2.1 z.2.2))) hmap
  · have hb := continuousAt_famQ0_joint (A := famCoeff P .plus) (φ := phiTrace P φm φp .plus)
      (pm := pmTrace P φm φp .plus) (famCore_side i .plus) (continuous_phiTrace i .plus)
      (continuous_pmTrace i .plus) (fun t u h1 h2 => continuousAt_famPsi_side' i .plus h1 h2)
      (ξ₀ := ξ₀) (t₀ := t₀) (q₀ := pclamp P φm φp q q' .plus t₀ p₁) hξ hlt.1 hlt.2
    exact hb.comp (x := (ξ₀, (t₀, p₁)))
      (f := fun z : ℝ × (ℝ × ℝ) => (z.1, (z.2.1, pclamp P φm φp q q' .plus z.2.1 z.2.2))) hmap
theorem continuousOn_Qloc_joint (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => Qloc P φm φp q q' side z.1 z.2.1 z.2.2)
      (Iic 0 ×ˢ univ) := by
  rintro ⟨ξ, t, p⟩ ⟨hξ, -⟩
  exact (continuousAt_Qloc_joint i hq hq' hgap side (mem_Iic.mp hξ)).continuousWithinAt
theorem continuousOn_Qcl_joint (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => Qcl P φm φp q q' side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ univ) := by
  rintro ⟨ξ, t, p⟩ ⟨hξ, -⟩
  cases side
  · exact (continuousAt_Qloc_joint i hq hq' hgap .minus (mem_Iic.mp hξ)).continuousWithinAt
  · have hξ' : -ξ ≤ 0 := by
      have := mem_Ici.mp hξ
      linarith
    have h := continuousAt_Qloc_joint i hq hq' hgap .plus (ξ₀ := -ξ) (t₀ := t) (p₁ := p) hξ'
    have hmap : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => (-z.1, (z.2.1, z.2.2))) (ξ, (t, p)) := by
      fun_prop
    exact (h.comp (x := (ξ, (t, p)))
      (f := fun z : ℝ × (ℝ × ℝ) => (-z.1, (z.2.1, z.2.2))) hmap).neg.continuousWithinAt
theorem Qloc_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (ξ t p : ℝ) :
    Qloc P φm φp q q' side ξ (t + P.T) p = Qloc P φm φp q q' side ξ t p := by
  have hA : famCoeff P side (t + P.T) = famCoeff P side t := by
    cases side
    · simpa only [famCoeff] using sideCoeff_periodic i .minus t
    · simp only [famCoeff]
      rw [sideCoeff_periodic i .plus t]
  have hp1 : pclamp P φm φp q q' side (t + P.T) p = pclamp P φm φp q q' side t p :=
    pclamp_periodic i side p t
  have ht1 := traceM_periodic i t
  have ht2 := traceP_periodic i t
  cases side
  · simp only [Qloc, phiTrace, pmTrace, hA, hp1, ht1, ht2]
  · simp only [Qloc, phiTrace, pmTrace, hA, hp1, ht1, ht2]
theorem Qloc_field (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) (p : ℝ) :
    DiplomPhysical.Pullback.FirstMatch.Field (Iic 0) P.T (fun ξ t => Qloc P φm φp q q' side ξ t p) := by
  refine ⟨?_, fun ξ _ t => Qloc_periodic i side ξ t p⟩
  have h := continuousOn_Qloc_joint i hq hq' hgap side
  have hmap : Continuous (fun z : ℝ × ℝ => (z.1, (z.2, p))) := by fun_prop
  exact h.comp hmap.continuousOn (fun z hz => ⟨hz.1, trivial⟩)
theorem Qcl_field (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) (p : ℝ) :
    DiplomPhysical.Pullback.FirstMatch.Field (layerDomain side) P.T
      (fun ξ t => Qcl P φm φp q q' side ξ t p) := by
  refine ⟨?_, ?_⟩
  · have h := continuousOn_Qcl_joint i hq hq' hgap side
    have hmap : Continuous (fun z : ℝ × ℝ => (z.1, (z.2, p))) := by fun_prop
    exact h.comp hmap.continuousOn (fun z hz => ⟨hz.1, trivial⟩)
  · intro ξ _ t
    cases side
    · exact Qloc_periodic i .minus ξ t p
    · show -Qloc P φm φp q q' .plus (-ξ) (t + P.T) p = -Qloc P φm φp q q' .plus (-ξ) t p
      rw [Qloc_periodic i .plus (-ξ) t p]
theorem Qloc_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) {ξ t p : ℝ} (hξ : ξ ∈ Iic 0) :
    phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p ∈ sideIv P side := by
  have hlt := pclamp_lt_pm i hq hq' hgap side t p
  have hcm := rangeM i t
  have hcp := rangeP i t
  have hq0 := (famCore_side i side t).famQ0_mem (p := pclamp P φm φp q q' side t p)
    ⟨hlt.1, hlt.2⟩ hξ
  cases side
  · simp only [Qloc, sideIv, phiTrace, pmTrace, traceM, traceP] at hq0 ⊢
    exact ⟨by linarith [hq0.1, hcm.1], by linarith [hq0.2, hcp.2]⟩
  · simp only [Qloc, sideIv, phiTrace, pmTrace, traceM, traceP] at hq0 ⊢
    exact ⟨by linarith [hq0.1, hcp.2], by linarith [hq0.2, hcm.1]⟩
theorem Qloc_boundary (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (side : Side) (t p : ℝ) :
    Qloc P φm φp q q' side 0 t p = pclamp P φm φp q q' side t p - phiTrace P φm φp side t := by
  have hlt := pclamp_lt_pm i hq hq' hgap side t p
  cases side
  · exact (famCore_side i .minus t).famQ0_boundary ⟨hlt.1, hlt.2.le⟩
  · exact (famCore_side i .plus t).famQ0_boundary ⟨hlt.1, hlt.2.le⟩
theorem Qloc_ode (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) {ξ t p : ℝ} (hξ : ξ ≤ 0) :
    HasDerivAt (fun y => Qloc P φm φp q q' side y t p)
      (Diplom.FF (famCoeff P side t) (phiTrace P φm φp side t)
        (phiTrace P φm φp side t + Qloc P φm φp q q' side ξ t p)) ξ := by
  have hlt := pclamp_lt_pm i hq hq' hgap side t p
  cases side
  · exact (famCore_side i .minus t).famQ0_hasDerivAt ⟨hlt.1, hlt.2⟩ hξ
  · exact (famCore_side i .plus t).famQ0_hasDerivAt ⟨hlt.1, hlt.2⟩ hξ
theorem stateLt (i : SecondBarrierInputsSimple P φm φp p₀ E) : P.stateLo < P.stateHi :=
  DiplomPhysical.Pullback.state_interval_nondegenerate i.h
theorem sideIv_nondegenerate (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ l r : ℝ, sideIv P side = Icc l r ∧ l < r := by
  cases side
  · exact ⟨P.stateLo, P.stateHi, rfl, stateLt i⟩
  · exact ⟨-P.stateHi, -P.stateLo, rfl, by linarith [stateLt i]⟩
theorem contDiff_phiTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (phiTrace P φm φp side) := by
  cases side
  · have h := DiplomPhysical.Pullback.JointCThree.left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
    show ContDiff ℝ 3 (fun t => φm (P.x0 t) t)
    exact h
  · have h := DiplomPhysical.Pullback.JointCThree.right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
    have h2 : ContDiff ℝ 3 (fun t => -(traceOut P φm φp .plus t)) := h.neg
    have heq : phiTrace P φm φp .plus = fun t => -(traceOut P φm φp .plus t) := by
      funext t; simp only [phiTrace, traceP, traceOut]
    rw [heq]; exact h2
theorem Qloc_deriv_field (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (side : Side) (p : ℝ) :
    DiplomPhysical.Pullback.FirstMatch.Field (Iic 0) P.T
      (fun ξ t => deriv (fun y => Qloc P φm φp q q' side y t p) ξ) := by
  obtain ⟨l, r, hIv, hlr⟩ := sideIv_nondegenerate i side
  have hcf : ContDiffOn ℝ 3 (fun z : ℝ × ℝ => sliceA P side z.1 z.2) (Icc l r ×ˢ univ) := by
    rw [← hIv]; exact contDiffOn_sliceA i side
  have hpf : ∀ y ∈ Icc l r, Function.Periodic (sliceA P side y) P.T := by
    intro y hy
    rw [← hIv] at hy
    exact sliceA_periodic i side hy
  have hce : ContDiff ℝ 3 (phiTrace P φm φp side) := contDiff_phiTrace i side
  have hpe : Function.Periodic (phiTrace P φm φp side) P.T := by
    intro t
    cases side
    · exact traceM_periodic i t
    · have h := traceP_periodic i t
      simp only [phiTrace, h]
  have her : ∀ t, phiTrace P φm φp side t ∈ Icc l r := by
    intro t
    rw [← hIv]
    exact sliceA_mem i t side
  have hur : ∀ x ∈ Iic (0:ℝ), ∀ t, phiTrace P φm φp side t + Qloc P φm φp q q' side x t p ∈ Icc l r := by
    intro x hx t
    rw [← hIv]
    exact Qloc_mem i hq hq' hgap side hx
  refine DiplomPhysical.Pullback.FirstMatch.mode_field (Q := fun ξ t => Qloc P φm φp q q' side ξ t p)
    (A := sliceA P side) (e := phiTrace P φm φp side) (l := l) (r := r) (T := P.T)
    (J := Iic 0) hlr hcf hpf hce hpe her (Qloc_field i hq hq' hgap side p) hur ?_
  intro x hx t
  have hd := Qloc_ode i hq hq' hgap side (ξ := x) (t := t) (p := p) hx
  rw [← FF_famCoeff_eq i side t (sliceA_mem i t side) (Qloc_mem i hq hq' hgap side hx)]
  exact hd
end Rev128SecondOrderBarrier
