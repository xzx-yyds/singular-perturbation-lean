import SingularPerturbation.SecondOrder.Rev128SecQ0TailB0

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem sideCoeff_eq_sideA {side : Side} {t u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) :
    sideCoeff P side t u = sideA P side u (P.x0 t) t 0 :=
  (coefPair_eq_sideCoeff P side hu).symm
theorem phase_mem_state (i : SecondBarrierInputsSimple P φm φp p₀ E) {t p : ℝ}
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    p ∈ Icc P.stateLo P.stateHi :=
  ⟨(rangeM i t).1.trans hlo.le, hhi.le.trans (rangeP i t).2⟩
theorem phiS_pos (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) {p : ℝ}
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    0 < Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p := by
  rw [FF_sideCoeff_eq P side t (outer_mem_range i side t) (phase_mem_state i hlo hhi)]
  cases side
  · refine (i.ph.1 t p (show p ∈ Ioc (φm (P.x0 t) t) (φp (P.x0 t) t) from ⟨hlo, hhi.le⟩)).trans_eq ?_
    rfl
  · refine (i.ph.2 t p (show p ∈ Ico (φm (P.x0 t) t) (φp (P.x0 t) t) from ⟨hlo.le, hhi⟩)).trans_eq ?_
    rfl
theorem sideSlice_hasDerivAt_interior (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t u : ℝ} (hu : u ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (sideSlice P side t)
      (derivWithin (sideSlice P side t) (Icc P.stateLo P.stateHi) u) u := by
  have hcd := (sideSlice_contDiffOn i side t).contDiffAt (s := Icc P.stateLo P.stateHi)
    (Icc_mem_nhds hu.1 hu.2)
  have hd : DifferentiableAt ℝ (sideSlice P side t) u := hcd.differentiableAt (by norm_num)
  have hmem : Icc P.stateLo P.stateHi ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  have h := hd.hasDerivAt
  rwa [show deriv (sideSlice P side t) u
      = derivWithin (sideSlice P side t) (Icc P.stateLo P.stateHi) u
      from (derivWithin_of_mem_nhds hmem).symm] at h
theorem sideA_hasDerivAt_interior (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t u : ℝ} (hu : u ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun y => sideA P side y (P.x0 t) t 0)
      (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u) u := by
  cases side
  · simpa only [sideA, sideSlice] using sideSlice_hasDerivAt_interior (P := P) i .minus hu
  · simpa only [sideA, sideSlice] using sideSlice_hasDerivAt_interior (P := P) i .plus hu
theorem sideA_uu_hasDerivAt_interior (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t u : ℝ} (hu : u ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) y)
      (derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi) u) u := by
  have hU : UniqueDiffOn ℝ (Icc P.stateLo P.stateHi) := uniqueDiffOn_Icc (stateLo_lt_stateHi i)
  have h1 : ContDiffOn ℝ 2 (derivWithin (sideSlice P side t) (Icc P.stateLo P.stateHi))
      (Icc P.stateLo P.stateHi) :=
    (sideSlice_contDiffOn i side t).derivWithin hU (by norm_num)
  have hmem : Icc P.stateLo P.stateHi ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  have hd : DifferentiableAt ℝ (derivWithin (sideSlice P side t) (Icc P.stateLo P.stateHi)) u :=
    (h1.differentiableOn (by norm_num) u ⟨hu.1.le, hu.2.le⟩).differentiableAt hmem
  have h := hd.hasDerivAt
  have h' := h
  rw [show deriv (derivWithin (sideSlice P side t) (Icc P.stateLo P.stateHi)) u
      = derivWithin (derivWithin (sideSlice P side t) (Icc P.stateLo P.stateHi))
          (Icc P.stateLo P.stateHi) u
      from (derivWithin_of_mem_nhds hmem).symm] at h'
  cases side
  · simpa only [sideA, sideSlice] using h'
  · simpa only [sideA, sideSlice] using h'
theorem Q0cand_slice_differentiableAt (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    DifferentiableAt ℝ (fun q => Q0cand P φm φp side ξ t q) p := by
  cases side
  · exact ((famCoreM i t).famQ0_parameter_hasDerivAt (p := p) ⟨hlo, hhi⟩ hξ).differentiableAt
  · have hφ'e : phiTrace P φm φp .plus t = (-(φp (P.x0 t) t)) := rfl
    have hpme : pmTrace P φm φp .plus t = (-(φm (P.x0 t) t)) := rfl
    have hp' : (-p) ∈ Ioo (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) := by
      rw [hφ'e, hpme, mem_Ioo]
      exact ⟨neg_lt_neg_iff.mpr hhi, neg_lt_neg_iff.mpr hlo⟩
    have hf : HasDerivAt (fun w => famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
        (pmTrace P φm φp .plus t) (-ξ) w)
        (deriv (fun w => famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t)
          (pmTrace P φm φp .plus t) (-ξ) w) (-p)) (-p) :=
      ((famCoreP i t).famQ0_parameter_hasDerivAt (p := -p) hp' (ξ := -ξ)
        (by have hξ0 : (0 : ℝ) ≤ ξ := hξ; linarith)).differentiableAt.hasDerivAt
    have h2 := hasDerivAt_neg_comp_neg hf
    simpa only [Q0cand, famCoeff, phiTrace, pmTrace, traceP, traceM] using h2.differentiableAt
theorem Q0cand_slice_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun q => Q0cand P φm φp side ξ t q) (familyP (Q0cand P φm φp side) ξ t p) p := by
  have h := (Q0cand_slice_differentiableAt i hlo hhi hξ).hasDerivAt
  simpa only [familyP] using h
theorem Q0cand_amp_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p ∈ Ioo P.stateLo P.stateHi := by
  have hφm := rangeM i t
  have hφp := rangeP i t
  cases side
  · have hq := (famCoreM i t).famQ0_mem (p := p) ⟨hlo, hhi⟩ hξ
    have hqle := (famCoreM i t).famQ0_le (p := p) ⟨hlo, hhi⟩ hξ
    have e1 : outer φm φp .minus (P.x0 t) t = φm (P.x0 t) t := rfl
    have e2 : Q0cand P φm φp .minus ξ t p
        = famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) ξ p := rfl
    rw [e1, e2]
    exact ⟨by linarith [hq.1, hφm.1], by linarith [hqle, hhi, hφp.2]⟩
  · have hφ'e : phiTrace P φm φp .plus t = (-(φp (P.x0 t) t)) := rfl
    have hpme : pmTrace P φm φp .plus t = (-(φm (P.x0 t) t)) := rfl
    have hp' : (-p) ∈ Ioo (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) := by
      rw [hφ'e, hpme, mem_Ioo]
      exact ⟨neg_lt_neg_iff.mpr hhi, neg_lt_neg_iff.mpr hlo⟩
    have hξ0 : (0 : ℝ) ≤ ξ := hξ
    have hξ' : -ξ ≤ 0 := by linarith
    have hq := (famCoreP i t).famQ0_mem (p := -p) hp' (ξ := -ξ) hξ'
    have hqle := (famCoreP i t).famQ0_le (p := -p) hp' (ξ := -ξ) hξ'
    have e1 : outer φm φp .plus (P.x0 t) t = φp (P.x0 t) t := rfl
    have e2 : Q0cand P φm φp .plus ξ t p
        = - famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
            (-(φm (P.x0 t) t)) (-ξ) (-p) := rfl
    rw [e1, e2]
    constructor
    · linarith [hqle, hlo, hφm.1]
    · linarith [hq.1, hφp.2]
theorem familyP_Q0cand_slice_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun q => familyP (Q0cand P φm φp side) ξ t q)
      (familyP (Q0cand P φm φp side) ξ t p
        * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0 - sideA P side p (P.x0 t) t 0)
        / Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p) p := by
  set D : ℝ → ℝ := fun q => Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) q with hDdef
  set G : ℝ → ℝ := fun q => Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t)
    (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q) with hGdef
  have hQ0diff := Q0cand_slice_hasDerivAt i hlo hhi hξ
  have hcont := sideCoeff_continuous i side t
  have hpos := phiS_pos i side t hlo hhi
  have hne : D p ≠ 0 := by rw [hDdef]; exact ne_of_gt hpos
  have hev : (fun q => familyP (Q0cand P φm φp side) ξ t q) =ᶠ[𝓝 p] G / D := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with q hq
    exact familyP_Q0cand_eq_all i hq.1 hq.2 hξ
  have hG : HasDerivAt G (sideCoeff P side t (outer φm φp side (P.x0 t) t
      + Q0cand P φm φp side ξ t p) * familyP (Q0cand P φm φp side) ξ t p) p := by
    rw [hGdef]
    exact (Diplom.FF_hasDerivAt (sideCoeff P side t) (outer φm φp side (P.x0 t) t) _ hcont).comp p
      (hQ0diff.const_add _)
  have hD : HasDerivAt D (sideCoeff P side t p) p := by
    rw [hDdef]
    exact Diplom.FF_hasDerivAt (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p hcont
  have hquot := hG.div hD hne
  have hv := familyP_Q0cand_eq_all i hlo hhi hξ
  have hGval : G p = familyP (Q0cand P φm φp side) ξ t p * D p := by
    rw [hGdef, hDdef]
    rw [hv, div_mul_cancel₀ _ hne]
  have hval : (sideCoeff P side t (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p * D p
        - G p * sideCoeff P side t p) / D p ^ 2
      = familyP (Q0cand P φm φp side) ξ t p
        * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0 - sideA P side p (P.x0 t) t 0)
        / Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p := by
    rw [hGval, sideCoeff_eq_sideA ⟨(Q0cand_amp_mem i hlo hhi hξ).1.le, (Q0cand_amp_mem i hlo hhi hξ).2.le⟩,
      sideCoeff_eq_sideA (phase_mem_state i hlo hhi), hDdef]
    field_simp
  rw [← hval]
  exact (hev.hasDerivAt_iff).mpr hquot
theorem familyP_Q0cand_deriv_p (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p
      = familyP (Q0cand P φm φp side) ξ t p
        * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0 - sideA P side p (P.x0 t) t 0)
        / Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p :=
  (familyP_Q0cand_slice_hasDerivAt i hlo hhi hξ).deriv
theorem sideA_comp_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun q => sideA P side (outer φm φp side (P.x0 t) t
        + Q0cand P φm φp side ξ t q) (P.x0 t) t 0)
      (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p) p := by
  have hmem := Q0cand_amp_mem i hlo hhi hξ
  have hout := sideA_hasDerivAt_interior i side (t := t) hmem
  have hin : HasDerivAt (fun q => outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q)
      (familyP (Q0cand P φm φp side) ξ t p) p :=
    (Q0cand_slice_hasDerivAt i hlo hhi hξ).const_add _
  simpa only [Function.comp_def] using hout.comp p hin
theorem sideAu_comp_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun q => derivWithin (fun y => sideA P side y (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q))
      (derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
            (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p) p := by
  have hmem := Q0cand_amp_mem i hlo hhi hξ
  have hout := sideA_uu_hasDerivAt_interior i side (t := t) hmem
  have hin : HasDerivAt (fun q => outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q)
      (familyP (Q0cand P φm φp side) ξ t p) p :=
    (Q0cand_slice_hasDerivAt i hlo hhi hξ).const_add _
  simpa only [Function.comp_def] using hout.comp p hin
theorem familyXi_Q0cand_slice_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun q => familyXi (layerDomain side) (Q0cand P φm φp side) ξ t q)
      (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p) p := by
  set F : ℝ → ℝ := fun q => Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t)
    (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q) with hFdef
  have hev : (fun q => familyXi (layerDomain side) (Q0cand P φm φp side) ξ t q)
      =ᶠ[𝓝 p] F := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with q hq
    exact familyXi_Q0cand_eq_all i hq.1 hq.2 hξ
  have hF : HasDerivAt F (sideCoeff P side t (outer φm φp side (P.x0 t) t
      + Q0cand P φm φp side ξ t p) * familyP (Q0cand P φm φp side) ξ t p) p := by
    rw [hFdef]
    exact (Diplom.FF_hasDerivAt (sideCoeff P side t) (outer φm φp side (P.x0 t) t) _
      (sideCoeff_continuous i side t)).comp p
      ((Q0cand_slice_hasDerivAt i hlo hhi hξ).const_add _)
  have hval : sideCoeff P side t (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p
      = sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p := by
    rw [sideCoeff_eq_sideA ⟨(Q0cand_amp_mem i hlo hhi hξ).1.le, (Q0cand_amp_mem i hlo hhi hξ).2.le⟩]
  rw [← hval]
  exact (hev.hasDerivAt_iff).mpr hF
theorem familyXi_familyP_Q0cand_deriv_p (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    deriv (fun q => familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t q) p
      = derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyP (Q0cand P φm φp side) ξ t p * familyP (Q0cand P φm φp side) ξ t p
        + sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0
          * deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p := by
  set Av : ℝ → ℝ := fun q => sideA P side (outer φm φp side (P.x0 t) t
    + Q0cand P φm φp side ξ t q) (P.x0 t) t 0 with hAvdef
  set V : ℝ → ℝ := fun q => familyP (Q0cand P φm φp side) ξ t q with hVdef
  have hev : (fun q => familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t q)
      =ᶠ[𝓝 p] Av * V := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with q hq
    exact familyXi_familyP_Q0cand i side t ⟨hq.1, hq.2⟩ hξ
  have hAv : HasDerivAt Av (derivWithin (fun y => sideA P side y (P.x0 t) t 0)
      (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      * familyP (Q0cand P φm φp side) ξ t p) p := by
    rw [hAvdef]; exact sideA_comp_hasDerivAt i hlo hhi hξ
  have hV : HasDerivAt V (deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p) p := by
    rw [hVdef, familyP_Q0cand_deriv_p i hlo hhi hξ]
    exact familyP_Q0cand_slice_hasDerivAt i hlo hhi hξ
  rw [hev.deriv_eq, (hAv.mul hV).deriv]
theorem familyXiXi_familyP_Q0cand_deriv_p (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    deriv (fun q => familyXiXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t q) p
      = (derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
            (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyP (Q0cand P φm φp side) ξ t p
          * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
        + derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p)
        + (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            * familyP (Q0cand P φm φp side) ξ t p
            * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
                (P.x0 t) t 0
          + sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0
            * (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
                (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              * familyP (Q0cand P φm φp side) ξ t p)))
        * familyP (Q0cand P φm φp side) ξ t p
        + (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
          + sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0
            * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
                (P.x0 t) t 0)
          * deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p := by
  set Au : ℝ → ℝ := fun q => derivWithin (fun y => sideA P side y (P.x0 t) t 0)
    (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t q) with hAudef
  set Ac : ℝ → ℝ := fun q => sideA P side (outer φm φp side (P.x0 t) t
    + Q0cand P φm φp side ξ t q) (P.x0 t) t 0 with hAcdef
  set X : ℝ → ℝ := fun q => familyXi (layerDomain side) (Q0cand P φm φp side) ξ t q with hXdef
  set V : ℝ → ℝ := fun q => familyP (Q0cand P φm φp side) ξ t q with hVdef
  set S : ℝ → ℝ := fun q => Au q * X q + Ac q * Ac q with hSdef
  have hev : (fun q => familyXiXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t q)
      =ᶠ[𝓝 p] S * V := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with q hq
    exact familyXiXi_familyP_Q0cand i side t ⟨hq.1, hq.2⟩ hξ
  have hAu : HasDerivAt Au (derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      * familyP (Q0cand P φm φp side) ξ t p) p := by
    rw [hAudef]; exact sideAu_comp_hasDerivAt i hlo hhi hξ
  have hX : HasDerivAt X (sideA P side (outer φm φp side (P.x0 t) t
        + Q0cand P φm φp side ξ t p) (P.x0 t) t 0
      * familyP (Q0cand P φm φp side) ξ t p) p := by
    rw [hXdef]; exact familyXi_Q0cand_slice_hasDerivAt i hlo hhi hξ
  have hAc : HasDerivAt Ac (derivWithin (fun y => sideA P side y (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      * familyP (Q0cand P φm φp side) ξ t p) p := by
    rw [hAcdef]; exact sideA_comp_hasDerivAt i hlo hhi hξ
  have hV : HasDerivAt V (deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p) p := by
    rw [hVdef, familyP_Q0cand_deriv_p i hlo hhi hξ]
    exact familyP_Q0cand_slice_hasDerivAt i hlo hhi hξ
  have hS : HasDerivAt S ((derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p) * X p
      + Au p * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p)
      + ((derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyP (Q0cand P φm φp side) ξ t p) * Ac p
        + Ac p * (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyP (Q0cand P φm φp side) ξ t p))) p := by
    rw [hSdef]
    exact (hAu.mul hX).add (hAc.mul hAc)
  rw [hev.deriv_eq, (hS.mul hV).deriv]
theorem familyP_Q0cand_deriv_p_abs_le (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {M0 d t p ξ : ℝ} (hM0 : 0 ≤ M0) (hd : 0 < d)
    (hAb : ∀ u ∈ Icc P.stateLo P.stateHi, |sideA P side u (P.x0 t) t 0| ≤ M0)
    (hΦp : d ≤ Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) (hξ : ξ ∈ layerDomain side) :
    |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p|
      ≤ |familyP (Q0cand P φm φp side) ξ t p| * (2 * M0) / d := by
  have hΦpos : 0 < Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p :=
    lt_of_lt_of_le hd hΦp
  have hmemA := Q0cand_amp_mem i hlo hhi hξ
  have h1 : |sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        (P.x0 t) t 0 - sideA P side p (P.x0 t) t 0| ≤ 2 * M0 := by
    refine (abs_sub _ _).trans ?_
    have ha := hAb _ ⟨hmemA.1.le, hmemA.2.le⟩
    have hb := hAb _ (phase_mem_state i hlo hhi)
    linarith
  rw [familyP_Q0cand_deriv_p i hlo hhi hξ, abs_div, abs_mul, abs_of_pos hΦpos]
  have hvnn : 0 ≤ |familyP (Q0cand P φm φp side) ξ t p| := abs_nonneg _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hvnn) hΦpos.le).trans ?_
  rw [le_div_iff₀ hd, div_mul_eq_mul_div, div_le_iff₀ hΦpos]
  have hann : 0 ≤ |familyP (Q0cand P φm φp side) ξ t p| * (2 * M0) := by positivity
  nlinarith [hΦp]
theorem familyXi_familyP_Q0cand_deriv_p_abs_le (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {M0 M1 t p ξ : ℝ}
    (hAb0 : ∀ u ∈ Icc P.stateLo P.stateHi, |sideA P side u (P.x0 t) t 0| ≤ M0)
    (hAb1 : ∀ u ∈ Icc P.stateLo P.stateHi,
      |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u| ≤ M1)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) (hξ : ξ ∈ layerDomain side) :
    |deriv (fun q => familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t q) p|
      ≤ M1 * |familyP (Q0cand P φm φp side) ξ t p|
          * |familyP (Q0cand P φm φp side) ξ t p|
        + M0 * |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p| := by
  have hmemA := Q0cand_amp_mem i hlo hhi hξ
  have hmem : outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p
      ∈ Icc P.stateLo P.stateHi := ⟨hmemA.1.le, hmemA.2.le⟩
  have h1 := hAb1 _ hmem
  have h2 := hAb0 _ hmem
  rw [familyXi_familyP_Q0cand_deriv_p i hlo hhi hξ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
theorem familyXiXi_familyP_Q0cand_deriv_p_abs_le (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {M0 M1 M2 t p ξ : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hAb0 : ∀ u ∈ Icc P.stateLo P.stateHi, |sideA P side u (P.x0 t) t 0| ≤ M0)
    (hAb1 : ∀ u ∈ Icc P.stateLo P.stateHi,
      |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u| ≤ M1)
    (hAb2 : ∀ u ∈ Icc P.stateLo P.stateHi,
      |derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi) u| ≤ M2)
    (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) (hξ : ξ ∈ layerDomain side) :
    |deriv (fun q => familyXiXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t q) p|
      ≤ (M2 * |familyP (Q0cand P φm φp side) ξ t p|
            * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
          + 3 * (M0 * M1 * |familyP (Q0cand P φm φp side) ξ t p|))
        * |familyP (Q0cand P φm φp side) ξ t p|
        + (M1 * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| + M0 * M0)
          * |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p| := by
  have hmemA := Q0cand_amp_mem i hlo hhi hξ
  have hmem : outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p
      ∈ Icc P.stateLo P.stateHi := ⟨hmemA.1.le, hmemA.2.le⟩
  have h1 := hAb1 _ hmem
  have h2 := hAb0 _ hmem
  have h3 := hAb2 _ hmem
  have hvnn : 0 ≤ |familyP (Q0cand P φm φp side) ξ t p| := abs_nonneg _
  have hxinn : 0 ≤ |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| := abs_nonneg _
  have hvxnn : 0 ≤ |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p| := abs_nonneg _

  have hT1 : |derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      * familyP (Q0cand P φm φp side) ξ t p
      * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
      ≤ M2 * |familyP (Q0cand P φm φp side) ξ t p|
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hvnn) hxinn
  have hT2 : |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p)|
      ≤ M1 * (M0 * |familyP (Q0cand P φm φp side) ξ t p|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hvnn) (by positivity) hM1
  have hT3 : |(derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p)
      * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0|
      ≤ M0 * M1 * |familyP (Q0cand P φm φp side) ξ t p| := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul h1 (le_refl |familyP (Q0cand P φm φp side) ξ t p|) (by positivity) hM1
    calc (|derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)| * |familyP (Q0cand P φm φp side) ξ t p|)
          * |sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p) (P.x0 t) t 0|
        ≤ (M1 * |familyP (Q0cand P φm φp side) ξ t p|) * M0 :=
          mul_le_mul h h2 (by positivity) (by positivity)
      _ = M0 * M1 * |familyP (Q0cand P φm φp side) ξ t p| := by ring
  have hT4 : |sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0
        * (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyP (Q0cand P φm φp side) ξ t p)|
      ≤ M0 * M1 * |familyP (Q0cand P φm φp side) ξ t p| := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul h1 (le_refl |familyP (Q0cand P φm φp side) ξ t p|) (by positivity) hM1
    calc |sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p) (P.x0 t) t 0|
          * (|derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)| * |familyP (Q0cand P φm φp side) ξ t p|)
        ≤ M0 * (M1 * |familyP (Q0cand P φm φp side) ξ t p|) :=
          mul_le_mul h2 h (by positivity) (by positivity)
      _ = M0 * M1 * |familyP (Q0cand P φm φp side) ξ t p| := by ring
  have hSp : |derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p
        * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
      + derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p)
      + (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyP (Q0cand P φm φp side) ξ t p
          * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0
        + sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0
          * (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            * familyP (Q0cand P φm φp side) ξ t p))|
      ≤ M2 * |familyP (Q0cand P φm φp side) ξ t p|
          * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
        + 3 * (M0 * M1 * |familyP (Q0cand P φm φp side) ξ t p|) := by
    have hs1 := abs_add_le
      (derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p
        * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
        + derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p))
      ((derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyP (Q0cand P φm φp side) ξ t p
          * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
              (P.x0 t) t 0
        + sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0
          * (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
              (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            * familyP (Q0cand P φm φp side) ξ t p)))
    have hs2 := abs_add_le
      (derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p
        * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p)
      (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0 * familyP (Q0cand P φm φp side) ξ t p))
    have hs3 := abs_add_le
      (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        * familyP (Q0cand P φm φp side) ξ t p
        * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0)
      (sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0
        * (derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          * familyP (Q0cand P φm φp side) ξ t p))
    linarith [hT1, hT2, hT3, hT4, hs1, hs2, hs3]

  have hS0 : |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
      * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
      + sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
          (P.x0 t) t 0
        * sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0|
      ≤ M1 * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| + M0 * M0 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 hxinn
    · rw [abs_mul]; exact mul_le_mul h2 h2 (abs_nonneg _) hM0
  rw [familyXiXi_familyP_Q0cand_deriv_p i hlo hhi hξ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hSp hvnn
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hS0 hvxnn
theorem familyJet_zero_zero_one {J : Set ℝ} {Q : Family} {ξ t p : ℝ} :
    familyJet J Q 0 0 1 ξ t p = deriv (fun q => Q ξ t q) p := by
  simp only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_zero, iteratedDeriv_one]
theorem familyJet_one_zero_one {J : Set ℝ} {Q : Family} {ξ t p : ℝ} :
    familyJet J Q 1 0 1 ξ t p = deriv (fun q => familyXi J Q ξ t q) p := by
  simp only [familyJet, iteratedDeriv_zero, iteratedDerivWithin_one, iteratedDeriv_one, familyXi]
set_option maxHeartbeats 1200000 in
theorem familyJet_two_zero_one (J : Set ℝ) (Q : Family) (ξ t p : ℝ) :
    familyJet J Q 2 0 1 ξ t p = deriv (fun q => familyXiXi J Q ξ t q) p := by
  unfold familyJet
  rw [iteratedDeriv_one]
  congr 1
  funext q
  rw [iteratedDeriv_zero, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rfl
set_option maxHeartbeats 2400000 in
theorem exists_q0cand_tail_c1 (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d)
    (htube : ∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t)
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < min r (min (q / 2) (q' / 2)) → ∀ a : ℕ, a ≤ 2 →
          |familyJet (layerDomain side) (q0cand P φm φp E side) a 0 1 ξ t p|
            ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨M0m, hM0m0, hM0m⟩ := exists_coef_value_bound i .minus
  obtain ⟨M0p, hM0p0, hM0p⟩ := exists_coef_value_bound i .plus
  obtain ⟨M1m, hM1m0, hM1m⟩ := exists_coef_deriv_bound i .minus
  obtain ⟨M1p, hM1p0, hM1p⟩ := exists_coef_deriv_bound i .plus
  obtain ⟨M2m, hM2m0, hM2m⟩ := exists_coef_deriv2_bound i .minus
  obtain ⟨M2p, hM2p0, hM2p⟩ := exists_coef_deriv2_bound i .plus
  obtain ⟨C0, κ0, hC0, hκ0, hQ0⟩ := exists_Q0cand_tail i hq hq' hgap
  obtain ⟨Mμm, hMμm0, hMμm⟩ := exists_mu_bound i .minus
  obtain ⟨Mμp, hMμp0, hMμp⟩ := exists_mu_bound i .plus
  set M0 : ℝ := max M0m M0p with hM0def
  set M1 : ℝ := max M1m M1p with hM1def
  set M2 : ℝ := max M2m M2p with hM2def
  set Mμ : ℝ := max Mμm Mμp + 1 with hMμdef
  have hM0 : 0 ≤ M0 := le_trans hM0m0 (le_max_left _ _)
  have hM1 : 0 ≤ M1 := le_trans hM1m0 (le_max_left _ _)
  have hM2 : 0 ≤ M2 := le_trans hM2m0 (le_max_left _ _)
  have hMμ : 0 ≤ Mμ := by rw [hMμdef]; positivity
  have hMμpos : 0 < Mμ := by rw [hMμdef]; positivity
  set A0 : ℝ := M0 * C0 / d with hA0def
  set Bc : ℝ := M0 * C0 with hBcdef
  set P0 : ℝ := (2 * M0 / d) * A0 with hP0def
  set Ap1 : ℝ := M1 * A0 * A0 + M0 * P0 with hAp1def
  set Ap2 : ℝ := (M2 * A0 * Bc + 3 * (M0 * M1 * A0)) * A0 + (M1 * Bc + M0 * M0) * P0
    with hAp2def
  set Cf : ℝ := max P0 (max Ap1 Ap2) + 1 with hCfdef
  have hP0le : P0 ≤ Cf := by
    rw [hCfdef]; exact le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hAp1le : Ap1 ≤ Cf := by
    rw [hCfdef]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_add_of_nonneg_right zero_le_one)
  have hAp2le : Ap2 ≤ Cf := by
    rw [hCfdef]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_add_of_nonneg_right zero_le_one)
  have hCfpos : 0 < Cf := by rw [hCfdef]; positivity
  refine ⟨Mμ * Cf, κ0, mul_pos hMμpos hCfpos, hκ0, ?_⟩
  intro side t ξ p hξ hpr a ha
  have hpr1 : |p - p₀ t| < r := lt_of_lt_of_le hpr (min_le_left _ _)
  have hpr2 : |p - p₀ t| < min (q / 2) (q' / 2) := lt_of_lt_of_le hpr (min_le_right _ _)
  have hlo : φm (P.x0 t) t < p := (htube t p hpr1).1
  have hhi : p < φp (P.x0 t) t := (htube t p hpr1).2
  have hΦp : d ≤ Diplom.FF (sideCoeff P side t) (outer φm φp side (P.x0 t) t) p :=
    Phi_ge_of_Q0cand i hPhi side t hpr1 hlo hhi
  have hAb0 : ∀ u ∈ Icc P.stateLo P.stateHi, |sideA P side u (P.x0 t) t 0| ≤ M0 := by
    intro u hu
    cases side
    · exact (hM0m t u hu).trans (le_max_left _ _)
    · exact (hM0p t u hu).trans (le_max_right _ _)
  have hAb1 : ∀ u ∈ Icc P.stateLo P.stateHi,
      |derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi) u| ≤ M1 := by
    intro u hu
    cases side
    · exact (hM1m t u hu).trans (le_max_left _ _)
    · exact (hM1p t u hu).trans (le_max_right _ _)
  have hAb2 : ∀ u ∈ Icc P.stateLo P.stateHi,
      |derivWithin (fun y => derivWithin (fun z => sideA P side z (P.x0 t) t 0)
        (Icc P.stateLo P.stateHi) y) (Icc P.stateLo P.stateHi) u| ≤ M2 := by
    intro u hu
    cases side
    · exact (hM2m t u hu).trans (le_max_left _ _)
    · exact (hM2p t u hu).trans (le_max_right _ _)
  set Q : Family := familyP (Q0cand P φm φp side) with hQs
  set Ex : ℝ := Real.exp (-κ0 * |ξ|) with hExs
  have hQx : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| ≤ Bc * Ex := by
    rw [hBcdef, hExs]
    have hmem := Q0cand_amp_mem i hlo hhi hξ
    have hφmem := outer_mem_range i side t
    have hAb' : ∀ u ∈ Icc P.stateLo P.stateHi, |sideCoeff P side t u| ≤ M0 :=
      fun u hu => sideCoeff_abs_le_of_sideA hu (hAb0 u hu)
    have hFF := FF_abs_le_mul hAb' hφmem ⟨hmem.1.le, hmem.2.le⟩
    rw [show (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        - outer φm φp side (P.x0 t) t = Q0cand P φm φp side ξ t p from by ring] at hFF
    rw [familyXi_Q0cand_eq_all i hlo hhi hξ]
    refine (hFF.trans (mul_le_mul_of_nonneg_left (hQ0 side t ξ p hξ hpr2) hM0)).trans_eq ?_
    ring
  have hE0 : 0 < Real.exp (-κ0 * |ξ|) := Real.exp_pos _
  have hE1 : Real.exp (-κ0 * |ξ|) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [hκ0, abs_nonneg ξ])
  have hQ0t : |Q0cand P φm φp side ξ t p| ≤ C0 * Real.exp (-κ0 * |ξ|) := by
    exact hQ0 side t ξ p hξ hpr2
  have hV : |familyP (Q0cand P φm φp side) ξ t p| ≤ A0 * Real.exp (-κ0 * |ξ|) := by
    refine (familyP_Q0cand_abs_le i hM0 hd hAb0 hΦp hlo hhi hξ).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ0t hM0) hd.le).trans ?_
    have heq : M0 * (C0 * Real.exp (-κ0 * |ξ|)) / d = (M0 * C0 / d) * Real.exp (-κ0 * |ξ|) := by field_simp
    rw [heq, hA0def]
  have hP : |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p| ≤ P0 * Real.exp (-κ0 * |ξ|) := by
    refine (familyP_Q0cand_deriv_p_abs_le i hM0 hd hAb0 hΦp hlo hhi hξ).trans ?_
    have hc : (0 : ℝ) ≤ 2 * M0 / d := by positivity
    calc |familyP (Q0cand P φm φp side) ξ t p| * (2 * M0) / d
        = |familyP (Q0cand P φm φp side) ξ t p| * ((2 * M0) / d) := by ring
      _ ≤ (A0 * Real.exp (-κ0 * |ξ|)) * ((2 * M0) / d) := mul_le_mul_of_nonneg_right hV hc
      _ = P0 * Real.exp (-κ0 * |ξ|) := by rw [hP0def]; ring
  have hmu : |muSide P φm φp E side (P.x0 t) t| ≤ Mμ := by
    cases side
    · refine (hMμm _ t (interface_mem_left i t)).trans ?_
      rw [hMμdef]; linarith [le_max_left Mμm Mμp]
    · refine (hMμp _ t (interface_mem_right i t)).trans ?_
      rw [hMμdef]; linarith [le_max_right Mμm Mμp]
  rw [familyJet_q0_zero_t, abs_mul, abs_neg]
  interval_cases a
  · rw [familyJet_zero_zero_one]
    have h := mul_le_mul hmu hP (abs_nonneg _) hMμ
    calc |muSide P φm φp E side (P.x0 t) t|
          * |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p|
        ≤ Mμ * (P0 * Real.exp (-κ0 * |ξ|)) := h
      _ = (Mμ * P0) * Real.exp (-κ0 * |ξ|) := by ring
      _ ≤ (Mμ * Cf) * Real.exp (-κ0 * |ξ|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP0le hMμ) hE0.le
      _ = Mμ * Cf * Real.exp (-κ0 * |ξ|) := by ring
  · have h1 := familyXi_familyP_Q0cand_deriv_p_abs_le i hAb0 hAb1 hlo hhi hξ
    rw [familyJet_one_zero_one]
    have hVnn : 0 ≤ |familyP (Q0cand P φm φp side) ξ t p| := abs_nonneg _
    have hsq : |familyP (Q0cand P φm φp side) ξ t p|
        * |familyP (Q0cand P φm φp side) ξ t p| ≤ (A0 * A0) * Real.exp (-κ0 * |ξ|) := by
      calc |familyP (Q0cand P φm φp side) ξ t p|
            * |familyP (Q0cand P φm φp side) ξ t p|
          ≤ (A0 * Real.exp (-κ0 * |ξ|)) * (A0 * Real.exp (-κ0 * |ξ|)) := mul_le_mul hV hV hVnn (by positivity)
        _ = A0 * A0 * (Real.exp (-κ0 * |ξ|) * Real.exp (-κ0 * |ξ|)) := by ring
        _ ≤ A0 * A0 * Real.exp (-κ0 * |ξ|) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [hE0.le, hE1]
    have ht1 : M1 * |familyP (Q0cand P φm φp side) ξ t p|
          * |familyP (Q0cand P φm φp side) ξ t p| ≤ (M1 * A0 * A0) * Real.exp (-κ0 * |ξ|) := by
      calc M1 * |familyP (Q0cand P φm φp side) ξ t p|
            * |familyP (Q0cand P φm φp side) ξ t p|
          = M1 * (|familyP (Q0cand P φm φp side) ξ t p|
              * |familyP (Q0cand P φm φp side) ξ t p|) := by ring
        _ ≤ M1 * ((A0 * A0) * Real.exp (-κ0 * |ξ|)) := mul_le_mul_of_nonneg_left hsq hM1
        _ = M1 * A0 * A0 * Real.exp (-κ0 * |ξ|) := by ring
    have ht2 : M0 * |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p|
        ≤ (M0 * P0) * Real.exp (-κ0 * |ξ|) := by
      calc M0 * |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p|
          ≤ M0 * (P0 * Real.exp (-κ0 * |ξ|)) := mul_le_mul_of_nonneg_left hP hM0
        _ = M0 * P0 * Real.exp (-κ0 * |ξ|) := by ring
    have hstep : M1 * |familyP (Q0cand P φm φp side) ξ t p|
          * |familyP (Q0cand P φm φp side) ξ t p|
        + M0 * |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p| ≤ Ap1 * Real.exp (-κ0 * |ξ|) := by
      calc M1 * |familyP (Q0cand P φm φp side) ξ t p|
            * |familyP (Q0cand P φm φp side) ξ t p|
          + M0 * |deriv (fun q => familyP (Q0cand P φm φp side) ξ t q) p|
          ≤ (M1 * A0 * A0) * Real.exp (-κ0 * |ξ|) + (M0 * P0) * Real.exp (-κ0 * |ξ|) := add_le_add ht1 ht2
        _ = Ap1 * Real.exp (-κ0 * |ξ|) := by rw [hAp1def]; ring
    calc |muSide P φm φp E side (P.x0 t) t|
          * |deriv (fun q => familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ t q) p|
        ≤ Mμ * (Ap1 * Real.exp (-κ0 * |ξ|)) := mul_le_mul hmu (h1.trans hstep) (abs_nonneg _) hMμ
      _ = (Mμ * Ap1) * Real.exp (-κ0 * |ξ|) := by ring
      _ ≤ (Mμ * Cf) * Real.exp (-κ0 * |ξ|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAp1le hMμ) hE0.le
      _ = Mμ * Cf * Real.exp (-κ0 * |ξ|) := by ring
  · have h2 := familyXiXi_familyP_Q0cand_deriv_p_abs_le i hM0 hM1 hAb0 hAb1 hAb2 hlo hhi hξ
    rw [familyJet_two_zero_one (J := layerDomain side) (Q := Q)]
    have hVq : |Q ξ t p| ≤ A0 * Ex := by rw [hQs, hExs]; exact hV
    have hPq : |deriv (fun q => Q ξ t q) p| ≤ P0 * Ex := by rw [hQs, hExs]; exact hP
    have h2' : |deriv (fun q => familyXiXi (layerDomain side) Q ξ t q) p|
        ≤ (M2 * |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
            + 3 * (M0 * M1 * |Q ξ t p|)) * |Q ξ t p|
          + (M1 * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| + M0 * M0)
            * |deriv (fun q => Q ξ t q) p| := h2
    have hVQ : |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
        ≤ (A0 * Bc) * Ex := by
      calc |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
          ≤ (A0 * Ex) * (Bc * Ex) := mul_le_mul hVq hQx (abs_nonneg _) (by positivity)
        _ = A0 * Bc * (Ex * Ex) := by ring
        _ ≤ A0 * Bc * Ex := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [hE0.le, hE1]
    have hfac : M2 * |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
          + 3 * (M0 * M1 * |Q ξ t p|)
        ≤ (M2 * A0 * Bc + 3 * (M0 * M1 * A0)) * Ex := by
      have hA1 : M2 * (|Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|)
          ≤ (M2 * A0 * Bc) * Ex := by
        calc M2 * (|Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|)
            ≤ M2 * ((A0 * Bc) * Ex) :=
              mul_le_mul_of_nonneg_left hVQ hM2
          _ = M2 * A0 * Bc * Ex := by ring
      have hB1 : 3 * (M0 * M1 * |Q ξ t p|) ≤ 3 * (M0 * M1 * A0) * Ex := by
        calc 3 * (M0 * M1 * |Q ξ t p|) ≤ 3 * (M0 * M1 * (A0 * Ex)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul_of_nonneg_left hVq (mul_nonneg hM0 hM1)
          _ = 3 * (M0 * M1 * A0) * Ex := by ring
      calc M2 * |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
            + 3 * (M0 * M1 * |Q ξ t p|)
          = M2 * (|Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|)
            + 3 * (M0 * M1 * |Q ξ t p|) := by ring
        _ ≤ (M2 * A0 * Bc) * Ex + 3 * (M0 * M1 * A0) * Ex := add_le_add hA1 hB1
        _ = (M2 * A0 * Bc + 3 * (M0 * M1 * A0)) * Ex := by ring
    have hS : M1 * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| + M0 * M0
        ≤ M1 * Bc + M0 * M0 := by
      have hle : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| ≤ Bc := by
        refine hQx.trans ?_
        calc Bc * Ex ≤ Bc * 1 :=
              mul_le_mul_of_nonneg_left hE1 (by rw [hBcdef]; exact mul_nonneg hM0 hC0.le)
          _ = Bc := mul_one Bc
      have hstep := mul_le_mul_of_nonneg_left hle hM1
      linarith [hstep]
    have hprod : (M2 * |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
          + 3 * (M0 * M1 * |Q ξ t p|)) * |Q ξ t p|
        ≤ (M2 * A0 * Bc + 3 * (M0 * M1 * A0)) * A0 * Ex := by
      calc (M2 * |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
            + 3 * (M0 * M1 * |Q ξ t p|)) * |Q ξ t p|
          ≤ ((M2 * A0 * Bc + 3 * (M0 * M1 * A0)) * Ex) * (A0 * Ex) :=
            mul_le_mul hfac hVq (abs_nonneg _) (by positivity)
        _ = (M2 * A0 * Bc + 3 * (M0 * M1 * A0)) * A0 * (Ex * Ex) := by ring
        _ ≤ (M2 * A0 * Bc + 3 * (M0 * M1 * A0)) * A0 * Ex := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [hE0.le, hE1]
    have hprod2 : (M1 * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| + M0 * M0)
          * |deriv (fun q => Q ξ t q) p| ≤ (M1 * Bc + M0 * M0) * P0 * Ex := by
      calc (M1 * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| + M0 * M0)
            * |deriv (fun q => Q ξ t q) p|
          ≤ (M1 * Bc + M0 * M0) * (P0 * Ex) :=
            mul_le_mul hS hPq (abs_nonneg _) (by positivity)
        _ = (M1 * Bc + M0 * M0) * P0 * Ex := by ring
    have hstep : (M2 * |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
            + 3 * (M0 * M1 * |Q ξ t p|)) * |Q ξ t p|
          + (M1 * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| + M0 * M0)
            * |deriv (fun q => Q ξ t q) p| ≤ Ap2 * Ex := by
      calc (M2 * |Q ξ t p| * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
              + 3 * (M0 * M1 * |Q ξ t p|)) * |Q ξ t p|
            + (M1 * |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p| + M0 * M0)
              * |deriv (fun q => Q ξ t q) p|
          ≤ (M2 * A0 * Bc + 3 * (M0 * M1 * A0)) * A0 * Ex
            + (M1 * Bc + M0 * M0) * P0 * Ex := add_le_add hprod hprod2
        _ = Ap2 * Ex := by rw [hAp2def]; ring
    calc |muSide P φm φp E side (P.x0 t) t|
          * |deriv (fun q => familyXiXi (layerDomain side) Q ξ t q) p|
        ≤ Mμ * (Ap2 * Ex) := mul_le_mul hmu (h2'.trans hstep) (abs_nonneg _) hMμ
      _ = (Mμ * Ap2) * Ex := by ring
      _ ≤ (Mμ * Cf) * Ex :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAp2le hMμ) hE0.le
      _ = Mμ * Cf * Real.exp (-κ0 * |ξ|) := by rw [hExs]
end Rev128SecondOrderBarrier
