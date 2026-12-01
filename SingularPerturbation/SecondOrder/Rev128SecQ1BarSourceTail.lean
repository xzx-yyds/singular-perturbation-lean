import SingularPerturbation.SecondOrder.Rev128SecQ1BarSourceC1

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side}
section Combinators
private theorem parDom_uniqueDiffOn (side : Side) (hp0c : Continuous p₀) (r : ℝ) :
    UniqueDiffOn ℝ (parDom (layerDomain side) p₀ r) :=
  (uniqueDiffOn_layerDomain side).prod (isOpen_parameterDomain hp0c r).uniqueDiffOn
private theorem const_mul_k {r : ℝ} {J : Set ℝ} (A : Atom p₀ r J) (c : ℝ) :
    (A.const_mul c).k = A.k := rfl
private theorem const_mul_nn {r : ℝ} {J : Set ℝ} {A : Atom p₀ r J} (c : ℝ) (h : 0 ≤ A.k) :
    0 ≤ (A.const_mul c).k := h
private theorem const_mul_dec {r : ℝ} {J : Set ℝ} {A : Atom p₀ r J} {κ : ℝ} (c : ℝ)
    (h : κ ≤ A.k) : κ ≤ (A.const_mul c).k := h
private theorem atomAdd_nn' {r : ℝ} {J : Set ℝ} {A B : Atom p₀ r J}
    (hA : 0 ≤ A.k) (hB : 0 ≤ B.k) : 0 ≤ (atomAdd A B).k := by
  rw [atomAdd_k]; exact le_min hA hB
private theorem atomSub_nn' {r : ℝ} {J : Set ℝ} {A B : Atom p₀ r J}
    (hA : 0 ≤ A.k) (hB : 0 ≤ B.k) : 0 ≤ (atomSub A B).k := by
  rw [atomSub_k]; exact le_min hA hB
private theorem atomMul_nn' {r : ℝ} {J : Set ℝ} {A B : Atom p₀ r J}
    (hA : 0 ≤ A.k) (hB : 0 ≤ B.k) : 0 ≤ (atomMul A B).k := by
  rw [atomMul_k]; linarith
private theorem atomAdd_dec' {r : ℝ} {J : Set ℝ} {A B : Atom p₀ r J} {κ : ℝ}
    (hA : κ ≤ A.k) (hB : κ ≤ B.k) : κ ≤ (atomAdd A B).k := by
  rw [atomAdd_k]; exact le_min hA hB
private theorem atomSub_dec' {r : ℝ} {J : Set ℝ} {A B : Atom p₀ r J} {κ : ℝ}
    (hA : κ ≤ A.k) (hB : κ ≤ B.k) : κ ≤ (atomSub A B).k := by
  rw [atomSub_k]; exact le_min hA hB
private theorem atomMul_dec' {r : ℝ} {J : Set ℝ} {A B : Atom p₀ r J} {κ : ℝ}
    (hA : 0 ≤ A.k) (hB : 0 ≤ B.k) (h : κ ≤ A.k ∨ κ ≤ B.k) : κ ≤ (atomMul A B).k := by
  rw [atomMul_k]; rcases h with h | h <;> linarith
private noncomputable def oTraceAtom {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → Ψ (p + m • boxShift P.T) = Ψ p) :
    Atom p₀ r (layerDomain side) :=
  tAtomOf S.i.toInputs.h.geometry.period_pos
    (hΨ1.comp_contDiff ((traceBoxCurve_contDiff S.i side).of_le (by norm_num))
      (fun t => traceBoxCurve_mem_coefBox S.i t))
    (fun t => by
      dsimp only [Function.comp_apply]
      have ht := traceBoxCurve_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        (side := side) S.i t
      rw [show traceBoxCurve P (outer φm φp side) (t + P.T) =
          traceBoxCurve P (outer φm φp side) t + (1 : ℤ) • boxShift P.T from by
        simpa only [one_zsmul] using ht]
      exact hshift 1 _ (traceBoxCurve_mem_coefBox S.i t))
private theorem psiDir4_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 2 G (coefBox P E side))
    (v : (ℝ × ℝ) × ℝ) : ContDiffOn ℝ 1 (psiDir4 P E side G v) (coefBox P E side) :=
  psiDir4_cd (n := 1) i hG v
private theorem psiDir4_cd2 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG : ContDiffOn ℝ 3 G (coefBox P E side))
    (v : (ℝ × ℝ) × ℝ) : ContDiffOn ℝ 2 (psiDir4 P E side G v) (coefBox P E side) :=
  psiDir4_cd (n := 2) i hG v
private theorem oTraceAtom_k {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → Ψ (p + m • boxShift P.T) = Ψ p) :
    (oTraceAtom S hΨ1 hshift).k = 0 := rfl
end Combinators
section LayerAtoms
private noncomputable def muOAtom {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    ((muSide_contDiffOn_two_closed i side).of_le (by norm_num) |>.comp_contDiff
      ((i.toInputs.hx.of_le (by norm_num)).prodMk contDiff_id)
      (fun t => by
        cases side with
        | minus => exact interface_mem_left i t
        | plus => exact interface_mem_right i t))
    (fun t => by
      dsimp only [Function.comp_apply, Function.uncurry, id_eq]
      rw [i.h.geometry.interface_periodic t]
      exact mu_periodic i side (P.x0 t) t (by
        cases side with
        | minus => exact interface_mem_left i t
        | plus => exact interface_mem_right i t))
private noncomputable def vOAtom {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (outer2Frozen_trace_contDiff (P := P) (side := side) i)
    (fun t => by
      rw [i.h.geometry.interface_periodic t]
      exact outer2Frozen_periodic i side (P.x0 t) t (by
        cases side with
        | minus => exact interface_mem_left i t
        | plus => exact interface_mem_right i t))
private noncomputable def phi3At {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (phi3Trace_contDiff i side) (phi3Trace_periodic i side)
private noncomputable def v1xxAt {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (v1xxTrace_contDiff i side) (v1xxTrace_periodic i side)
private noncomputable def v2xAt {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (v2xTrace_contDiff i side) (v2xTrace_periodic i side)
private noncomputable def muxAt {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (muxTrace_contDiff i side) (muxTrace_periodic i side)
private noncomputable def p1dAt {r : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (fixed : Fixed P φm φp p₀ Qm Qp) (side : Side) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (p1DerivTrace_contDiff i fixed) (p1DerivTrace_periodic i fixed)
private noncomputable def familyValAtom {r : ℝ} (Q : Family)
    (hQc : FamilyClass (layerDomain side) p₀ r Q)
    (hp0c : Continuous p₀) {C κ : ℝ} (hCnn : 0 ≤ C)
    (htail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) Q a b c ξ t p| ≤ C * Real.exp (-κ * |ξ|)) :
    Atom p₀ r (layerDomain side) where
  f := fun z => Q z.1 z.2.1 z.2.2
  dt := fun z => familyJet (layerDomain side) Q 0 1 0 z.1 z.2.1 z.2.2
  dp := fun z => familyJet (layerDomain side) Q 0 0 1 z.1 z.2.1 z.2.2
  has_t := fun z hz => by
    have h := family_c_hasDerivAt_t (J := layerDomain side) (Q := Q) hp0c hz (hQc.joint_c1 z hz)
    simpa only [familyJet, iteratedDeriv_zero, iteratedDeriv_one, iteratedDerivWithin_zero,
      familyT] using h
  has_p := fun z hz => by
    have h := family_c_hasDerivAt_p (J := layerDomain side) (Q := Q) hz (hQc.joint_c1 z hz)
    simpa only [familyJet, iteratedDeriv_zero, iteratedDeriv_one, iteratedDerivWithin_zero,
      familyP] using h
  C := C
  D := C
  m := 0
  k := κ
  bf := ⟨hCnn, fun z hz => by
    simpa only [pow_zero, mul_one, familyJet_zero] using htail z.1 z.2.1 z.2.2 hz.1 hz.2 0 0 0
      (by omega) (by omega)⟩
  bt := ⟨hCnn, fun z hz => by
    simpa only [pow_zero, mul_one] using htail z.1 z.2.1 z.2.2 hz.1 hz.2 0 1 0
      (by omega) (by omega)⟩
  bp := ⟨hCnn, fun z hz => by
    simpa only [pow_zero, mul_one] using htail z.1 z.2.1 z.2.2 hz.1 hz.2 0 0 1
      (by omega) (by omega)⟩
private noncomputable def familyXiAtom {r : ℝ} (Q : Family)
    (hQc : FamilyClass (layerDomain side) p₀ r Q)
    (hp0c : Continuous p₀) {C κ : ℝ} (hCnn : 0 ≤ C)
    (htail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) Q a b c ξ t p| ≤ C * Real.exp (-κ * |ξ|)) :
    Atom p₀ r (layerDomain side) where
  f := fun z => familyXi (layerDomain side) Q z.1 z.2.1 z.2.2
  dt := fun z => familyJet (layerDomain side) Q 1 1 0 z.1 z.2.1 z.2.2
  dp := fun z => familyJet (layerDomain side) Q 1 0 1 z.1 z.2.1 z.2.2
  has_t := fun z hz => by
    have hcd := hQc.xi_c1 z hz
    have hax := axisT_eq_fderivWithin (J := layerDomain side) (p₀ := p₀) (r := r)
      (F := fun w : ℝ × (ℝ × ℝ) => familyXi (layerDomain side) Q w.1 w.2.1 w.2.2)
      hp0c hz hcd
    have hval : (fderivWithin ℝ
        (fun w : ℝ × (ℝ × ℝ) => familyXi (layerDomain side) Q w.1 w.2.1 w.2.2)
        (parDom (layerDomain side) p₀ r) z) ((0 : ℝ), ((1 : ℝ), 0)) =
        familyJet (layerDomain side) Q 1 1 0 z.1 z.2.1 z.2.2 := by
      rw [← hax]
      simp only [familyJet, familyXi, iteratedDeriv_zero, iteratedDeriv_one, iteratedDerivWithin_one]
    exact alongT hp0c hz hcd hval
  has_p := fun z hz => by
    have hcd := hQc.xi_c1 z hz
    have hax := axisP_eq_fderivWithin (J := layerDomain side) (p₀ := p₀) (r := r)
      (F := fun w : ℝ × (ℝ × ℝ) => familyXi (layerDomain side) Q w.1 w.2.1 w.2.2) hz hcd
    have hval : (fderivWithin ℝ
        (fun w : ℝ × (ℝ × ℝ) => familyXi (layerDomain side) Q w.1 w.2.1 w.2.2)
        (parDom (layerDomain side) p₀ r) z) ((0 : ℝ), ((0 : ℝ), 1)) =
        familyJet (layerDomain side) Q 1 0 1 z.1 z.2.1 z.2.2 := by
      rw [← hax]
      simp only [familyJet, familyXi, iteratedDeriv_zero, iteratedDeriv_one, iteratedDerivWithin_one]
    exact alongP hz hcd hval
  C := C
  D := C
  m := 0
  k := κ
  bf := ⟨hCnn, fun z hz => by
    simpa only [pow_zero, mul_one, familyXi_jet_eq_at] using htail z.1 z.2.1 z.2.2 hz.1 hz.2 1 0 0
      (by omega) (by omega)⟩
  bt := ⟨hCnn, fun z hz => by
    simpa only [pow_zero, mul_one] using htail z.1 z.2.1 z.2.2 hz.1 hz.2 1 1 0
      (by omega) (by omega)⟩
  bp := ⟨hCnn, fun z hz => by
    simpa only [pow_zero, mul_one] using htail z.1 z.2.1 z.2.2 hz.1 hz.2 1 0 1
      (by omega) (by omega)⟩
private theorem familyP_Q1_hasDerivAt_t {D : Pieces} {r : ℝ}
    (hp0c : Continuous p₀)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r))
    {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom (layerDomain side) p₀ r) :
    HasDerivAt (fun s : ℝ => familyP (D.Q1 side) z.1 s z.2.2)
      (familyJet (layerDomain side) (D.Q1 side) 0 1 1 z.1 z.2.1 z.2.2) z.2.1 := by
  have hu := parDom_uniqueDiffOn side hp0c r
  have hopen : IsOpen (parameterDomain p₀ r) := isOpen_parameterDomain hp0c r
  let g : ℝ × ℝ → ℝ := fun w => D.Q1 side z.1 w.1 w.2
  have hgOn : ContDiffOn ℝ 2 g (parameterDomain p₀ r) :=
    hQ1reg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun w hw => ⟨hz.1, hw⟩)
  have hg2 : ContDiffAt ℝ 2 g (z.2.1, z.2.2) := hgOn.contDiffAt (hopen.mem_nhds hz.2)
  have hfd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (z.2.1, z.2.2)) (z.2.1, z.2.2) :=
    ((hg2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hgP : HasFDerivAt (fun w => fderiv ℝ g w ((0 : ℝ), (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ g) (z.2.1, z.2.2)).flip ((0 : ℝ), (1 : ℝ))) (z.2.1, z.2.2) := by
    simpa only [ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_zero, zero_add] using
      hfd.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (z.2.1, z.2.2))
  have hgT : HasFDerivAt (fun w => fderiv ℝ g w ((1 : ℝ), (0 : ℝ)))
      ((fderiv ℝ (fderiv ℝ g) (z.2.1, z.2.2)).flip ((1 : ℝ), (0 : ℝ))) (z.2.1, z.2.2) := by
    simpa only [ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_zero, zero_add] using
      hfd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (z.2.1, z.2.2))
  have ht_line : HasDerivAt (fun s : ℝ => fderiv ℝ g (s, z.2.2) ((0 : ℝ), (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ g) (z.2.1, z.2.2) ((1 : ℝ), (0 : ℝ))) ((0 : ℝ), (1 : ℝ))) z.2.1 := by
    refine (hgP.comp_hasDerivAt z.2.1
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))).congr_deriv ?_
    simp only [ContinuousLinearMap.flip_apply]
  have hp_line : HasDerivAt (fun q : ℝ => fderiv ℝ g (z.2.1, q) ((1 : ℝ), (0 : ℝ)))
      ((fderiv ℝ (fderiv ℝ g) (z.2.1, z.2.2) ((0 : ℝ), (1 : ℝ))) ((1 : ℝ), (0 : ℝ))) z.2.2 := by
    refine (hgT.comp_hasDerivAt z.2.2
      ((hasDerivAt_const z.2.2 z.2.1).prodMk (hasDerivAt_id z.2.2))).congr_deriv ?_
    simp only [ContinuousLinearMap.flip_apply]
  have ht_ev : (fun s : ℝ => fderiv ℝ g (s, z.2.2) ((0 : ℝ), (1 : ℝ))) =ᶠ[𝓝 z.2.1]
      (fun s : ℝ => familyP (D.Q1 side) z.1 s z.2.2) := by
    have hcont : ContinuousAt (fun s : ℝ => (s, z.2.2)) z.2.1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hz.2)] with s hs
    have hdiff : DifferentiableAt ℝ g (s, z.2.2) :=
      (hgOn.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt z.2.2
      ((hasDerivAt_const z.2.2 s).prodMk (hasDerivAt_id z.2.2))).deriv.symm
  have hp_ev : (fun q : ℝ => fderiv ℝ g (z.2.1, q) ((1 : ℝ), (0 : ℝ))) =ᶠ[𝓝 z.2.2]
      (fun q : ℝ => familyT (D.Q1 side) z.1 z.2.1 q) := by
    have hcont : ContinuousAt (fun q : ℝ => (z.2.1, q)) z.2.2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hz.2)] with q hq
    have hdiff : DifferentiableAt ℝ g (z.2.1, q) :=
      (hgOn.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by norm_num)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt z.2.1
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 q))).deriv.symm
  have hp_eq : (fderiv ℝ (fderiv ℝ g) (z.2.1, z.2.2) ((0 : ℝ), (1 : ℝ))) ((1 : ℝ), (0 : ℝ)) =
      familyJet (layerDomain side) (D.Q1 side) 0 1 1 z.1 z.2.1 z.2.2 :=
    (hp_line.congr_of_eventuallyEq hp_ev.symm).unique
      (familyT_hasDerivAt_p (n := 2) le_rfl hp0c hQ1reg hu hz)
  have hsymm := hg2.isSymmSndFDerivAt (𝕜 := ℝ) (n := 2) (by norm_num)
    ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  rw [hsymm, hp_eq] at ht_line
  exact ht_line.congr_of_eventuallyEq ht_ev.symm
private theorem familyP_Q1_hasDerivAt_p {D : Pieces} {r : ℝ}
    (hp0c : Continuous p₀)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r))
    {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom (layerDomain side) p₀ r) :
    HasDerivAt (fun q : ℝ => familyP (D.Q1 side) z.1 z.2.1 q)
      (familyJet (layerDomain side) (D.Q1 side) 0 0 2 z.1 z.2.1 z.2.2) z.2.2 := by
  have hu := parDom_uniqueDiffOn side hp0c r
  have hCP := contDiffOn_familyP (J := layerDomain side) (Q := D.Q1 side) (r := r) (n := 2)
    (by omega) hQ1reg hu
  have hcp : ContDiffWithinAt ℝ 1 (fun w => familyP (D.Q1 side) w.1 w.2.1 w.2.2)
      (parDom (layerDomain side) p₀ r) z := hCP z hz
  refine alongP (J := layerDomain side) (p₀ := p₀) (r := r)
    (F := fun w => familyP (D.Q1 side) w.1 w.2.1 w.2.2) hz hcp ?_
  rw [← axisP_eq_fderivWithin (F := fun w => familyP (D.Q1 side) w.1 w.2.1 w.2.2) hz hcp,
    familyJet_succ_p]
  congr 1
  funext q
  exact (familyP_jet_eq (Q := D.Q1 side) (J := layerDomain side) (z.1, (z.2.1, q))).symm
private noncomputable def q1tAt {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r)) : Atom p₀ r (layerDomain side) where
  f := Q1tf D side
  dt := fun z => familyJet (layerDomain side) (D.Q1 side) 0 2 0 z.1 z.2.1 z.2.2
  dp := fun z => familyJet (layerDomain side) (D.Q1 side) 0 1 1 z.1 z.2.1 z.2.2
  has_t := fun _ hz => familyT_hasDerivAt_t (n := 2) le_rfl S.hp0c hQ1reg
    (parDom_uniqueDiffOn side S.hp0c r) hz
  has_p := fun _ hz => familyT_hasDerivAt_p (n := 2) le_rfl S.hp0c hQ1reg
    (parDom_uniqueDiffOn side S.hp0c r) hz
  C := S.C1
  D := S.C1
  m := 0
  k := S.κ
  bf := (S.jetPB1 0 1 0 (by norm_num)).congr (fun z => familyT_jet_eq_at)
  bt := S.jetPB1 0 2 0 (by norm_num)
  bp := S.jetPB1 0 1 1 (by norm_num)
private noncomputable def q1pAt {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r)) : Atom p₀ r (layerDomain side) where
  f := Q1pf D side
  dt := fun z => familyJet (layerDomain side) (D.Q1 side) 0 1 1 z.1 z.2.1 z.2.2
  dp := fun z => familyJet (layerDomain side) (D.Q1 side) 0 0 2 z.1 z.2.1 z.2.2
  has_t := fun _ hz => familyP_Q1_hasDerivAt_t S.hp0c hQ1reg hz
  has_p := fun _ hz => familyP_Q1_hasDerivAt_p S.hp0c hQ1reg hz
  C := S.C1
  D := S.C1
  m := 0
  k := S.κ
  bf := (S.jetPB1 0 0 1 (by norm_num)).congr (fun z => familyP_jet_eq z)
  bt := S.jetPB1 0 1 1 (by norm_num)
  bp := S.jetPB1 0 0 2 (by norm_num)
end LayerAtoms
section PathAtoms
private def eU4 : (ℝ × ℝ) × ℝ := ((1, 0), 0)
private def eX4 : (ℝ × ℝ) × ℝ := ((0, 1), 0)
private def eE4 : (ℝ × ℝ) × ℝ := ((0, 0), 1)
private noncomputable def pathSecond4Atom {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG3 : ContDiffOn ℝ 3 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (BA MA : Atom p₀ r (layerDomain side)) : Atom p₀ r (layerDomain side) :=
  let d1 := S.chartAtom (psiDir4_cd1 S.i (hG3.of_le (by norm_num)) eU4)
    (psiDir4_shift S.i hshift eU4)
  let d2 (v₁ v₂ : (ℝ × ℝ) × ℝ) :=
    S.chartAtom (psiDir4_cd1 S.i (psiDir4_cd2 S.i hG3 v₁) v₂)
      (psi2Dir4_shift S.i hshift v₁ v₂)
  let t1 := atomMul (atomAdd (atomAdd (atomMul (d2 eU4 eU4) BA)
    (atomMul (d2 eU4 eX4) (xiAt S))) (d2 eU4 eE4)) BA
  let t2 := atomMul d1 (MA.const_mul 2)
  let t3 := atomMul (atomAdd (atomAdd (atomMul (d2 eX4 eU4) BA)
    (atomMul (d2 eX4 eX4) (xiAt S))) (d2 eX4 eE4)) (xiAt S)
  let t4 := atomAdd (atomAdd (atomMul (d2 eE4 eU4) BA)
    (atomMul (d2 eE4 eX4) (xiAt S))) (d2 eE4 eE4)
  (atomAdd (atomAdd (atomAdd t1 t2) t3) t4).const_mul (1 / 2)
private theorem pathSecond4Atom_f {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG3 : ContDiffOn ℝ 3 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (BA MA : Atom p₀ r (layerDomain side)) (z : ℝ × (ℝ × ℝ)) :
    (pathSecond4Atom S hG3 hshift BA MA).f z =
      pathSecond4 P E side G (base4 P φm φp D side z) z.1 (BA.f z) (MA.f z) := by
  simp only [pathSecond4Atom, pathSecond4, atomMul_apply, atomAdd_apply, Atom.const_mul,
    SrcPack.chartAtom, xiAt, xiAtom, idf, psi2Dir4, eU4, eX4, eE4]
  ring
private theorem pathSecond4Atom_nn {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG3 : ContDiffOn ℝ 3 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    {BA MA : Atom p₀ r (layerDomain side)} (hB : 0 ≤ BA.k) (hM : 0 ≤ MA.k) :
    0 ≤ (pathSecond4Atom S hG3 hshift BA MA).k := by
  have hc1 : ∀ (Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) h1 hs,
      0 ≤ (S.chartAtom (Ψ := Ψ) h1 hs).k := fun _ _ _ => le_rfl
  have hxi : 0 ≤ (xiAt S).k := xiAt_nn S
  simp only [pathSecond4Atom]
  refine const_mul_nn _ (atomAdd_nn' (atomAdd_nn' (atomAdd_nn'
    (atomMul_nn' (atomAdd_nn' (atomAdd_nn' (atomMul_nn' (hc1 _ _ _) hB)
      (atomMul_nn' (hc1 _ _ _) hxi)) (hc1 _ _ _)) hB)
    (atomMul_nn' (hc1 _ _ _) (const_mul_nn _ hM)))
    (atomMul_nn' (atomAdd_nn' (atomAdd_nn' (atomMul_nn' (hc1 _ _ _) hB)
      (atomMul_nn' (hc1 _ _ _) hxi)) (hc1 _ _ _)) hxi))
    (atomAdd_nn' (atomAdd_nn' (atomMul_nn' (hc1 _ _ _) hB)
      (atomMul_nn' (hc1 _ _ _) hxi)) (hc1 _ _ _)))
private noncomputable def pathThird4Atom {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG4 : ContDiffOn ℝ 4 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (BA MA NA : Atom p₀ r (layerDomain side)) : Atom p₀ r (layerDomain side) :=
  let d1 := S.chartAtom (psiDir4_cd1 S.i (hG4.of_le (by norm_num)) eU4)
    (psiDir4_shift S.i hshift eU4)
  let d2 (v₁ v₂ : (ℝ × ℝ) × ℝ) :=
    S.chartAtom (psiDir4_cd1 S.i (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) v₁) v₂)
      (psi2Dir4_shift S.i hshift v₁ v₂)
  let d3 (v₁ v₂ v₃ : (ℝ × ℝ) × ℝ) :=
    S.chartAtom (psi3Dir4_cd S.i hG4 v₁ v₂ v₃) (psi3Dir4_shift S.i hshift v₁ v₂ v₃)
  let dDiff2 (v₁ v₂ : (ℝ × ℝ) × ℝ) :=
    atomAdd (atomAdd (atomMul (d3 v₁ v₂ eU4) BA) (atomMul (d3 v₁ v₂ eX4) (xiAt S)))
      (d3 v₁ v₂ eE4)
  let dU := atomAdd (atomAdd (atomMul (d2 eU4 eU4) BA) (atomMul (d2 eU4 eX4) (xiAt S)))
    (d2 eU4 eE4)
  let blk (v₁ : (ℝ × ℝ) × ℝ) :=
    atomAdd (atomAdd (atomAdd (atomMul (dDiff2 v₁ eU4) BA)
      (atomMul (d2 v₁ eU4) (MA.const_mul 2)))
      (atomMul (dDiff2 v₁ eX4) (xiAt S))) (dDiff2 v₁ eE4)
  let topU := atomAdd (atomAdd (atomMul (blk eU4) BA)
    ((atomMul dU (MA.const_mul 2)).const_mul 2)) (atomMul d1 (NA.const_mul 6))
  (atomAdd (atomAdd topU (atomMul (blk eX4) (xiAt S))) (blk eE4)).const_mul (1 / 6)
private theorem pathThird4Atom_f {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG4 : ContDiffOn ℝ 4 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (BA MA NA : Atom p₀ r (layerDomain side)) (z : ℝ × (ℝ × ℝ)) :
    (pathThird4Atom S hG4 hshift BA MA NA).f z =
      pathThird4 P E side G (base4 P φm φp D side z) z.1 (BA.f z) (MA.f z) (NA.f z) := by
  simp only [pathThird4Atom, pathThird4, atomMul_apply, atomAdd_apply, Atom.const_mul,
    SrcPack.chartAtom, xiAt, xiAtom, idf, psi2Dir4, psi3Dir4, eU4, eX4, eE4]
  ring
private theorem pathThird4Atom_nn {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG4 : ContDiffOn ℝ 4 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    {BA MA NA : Atom p₀ r (layerDomain side)} (hB : 0 ≤ BA.k) (hM : 0 ≤ MA.k) (hN : 0 ≤ NA.k) :
    0 ≤ (pathThird4Atom S hG4 hshift BA MA NA).k := by
  have hc1 : ∀ (Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) h1 hs,
      0 ≤ (S.chartAtom (Ψ := Ψ) h1 hs).k := fun _ _ _ => le_rfl
  have hxi : 0 ≤ (xiAt S).k := xiAt_nn S
  have hDiff2 : ∀ v₁ v₂, 0 ≤ (atomAdd (atomAdd (atomMul (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ v₂ eU4)
      (psi3Dir4_shift S.i hshift v₁ v₂ eU4)) BA)
      (atomMul (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ v₂ eX4) (psi3Dir4_shift S.i hshift v₁ v₂ eX4))
        (xiAt S)))
      (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ v₂ eE4) (psi3Dir4_shift S.i hshift v₁ v₂ eE4))).k :=
    fun v₁ v₂ => atomAdd_nn' (atomAdd_nn' (atomMul_nn' (hc1 _ _ _) hB)
      (atomMul_nn' (hc1 _ _ _) hxi)) (hc1 _ _ _)
  have hblk : ∀ v₁, 0 ≤ (atomAdd (atomAdd (atomAdd (atomMul (atomAdd (atomAdd
      (atomMul (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eU4 eU4) (psi3Dir4_shift S.i hshift v₁ eU4 eU4)) BA)
      (atomMul (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eU4 eX4) (psi3Dir4_shift S.i hshift v₁ eU4 eX4))
        (xiAt S)))
      (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eU4 eE4) (psi3Dir4_shift S.i hshift v₁ eU4 eE4))) BA)
      (atomMul (S.chartAtom (psiDir4_cd1 S.i (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) v₁) eU4)
        (psi2Dir4_shift S.i hshift v₁ eU4)) (MA.const_mul 2)))
      (atomMul (atomAdd (atomAdd
        (atomMul (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eX4 eU4) (psi3Dir4_shift S.i hshift v₁ eX4 eU4)) BA)
        (atomMul (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eX4 eX4) (psi3Dir4_shift S.i hshift v₁ eX4 eX4))
          (xiAt S)))
        (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eX4 eE4) (psi3Dir4_shift S.i hshift v₁ eX4 eE4))) (xiAt S)))
      (atomAdd (atomAdd
        (atomMul (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eE4 eU4) (psi3Dir4_shift S.i hshift v₁ eE4 eU4)) BA)
        (atomMul (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eE4 eX4) (psi3Dir4_shift S.i hshift v₁ eE4 eX4))
          (xiAt S)))
        (S.chartAtom (psi3Dir4_cd S.i hG4 v₁ eE4 eE4) (psi3Dir4_shift S.i hshift v₁ eE4 eE4)))).k :=
    fun v₁ => atomAdd_nn' (atomAdd_nn' (atomAdd_nn' (atomMul_nn' (hDiff2 v₁ eU4) hB)
      (atomMul_nn' (hc1 _ _ _) (const_mul_nn _ hM)))
      (atomMul_nn' (hDiff2 v₁ eX4) hxi)) (hDiff2 v₁ eE4)
  simp only [pathThird4Atom]
  refine const_mul_nn _ (atomAdd_nn' (atomAdd_nn' (atomAdd_nn' (atomAdd_nn'
    (atomMul_nn' (hblk eU4) hB)
    (const_mul_nn _ (atomMul_nn' (atomAdd_nn' (atomAdd_nn' (atomMul_nn' (hc1 _ _ _) hB)
      (atomMul_nn' (hc1 _ _ _) hxi)) (hc1 _ _ _)) (const_mul_nn _ hM))))
    (atomMul_nn' (hc1 _ _ _) (const_mul_nn _ hN)))
    (atomMul_nn' (hblk eX4) hxi)) (hblk eE4))
private noncomputable def mulDiffAtom {r : ℝ} {J : Set ℝ}
    (dA A₂ B₁ dB : Atom p₀ r J) : Atom p₀ r J :=
  atomAdd (atomMul dA B₁) (atomMul A₂ dB)
private theorem mulDiffAtom_dec {r : ℝ} {J : Set ℝ} {κ : ℝ}
    {dA A₂ B₁ dB : Atom p₀ r J} (hdA0 : 0 ≤ dA.k) (hB10 : 0 ≤ B₁.k)
    (hA20 : 0 ≤ A₂.k) (hdB0 : 0 ≤ dB.k) (hdA : κ ≤ dA.k) (hdB : κ ≤ dB.k) :
    κ ≤ (mulDiffAtom dA A₂ B₁ dB).k :=
  atomAdd_dec' (atomMul_dec' hdA0 hB10 (Or.inl hdA)) (atomMul_dec' hA20 hdB0 (Or.inr hdB))
private noncomputable def pathSecond4DiffAtom {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG4 : ContDiffOn ℝ 4 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    (BL BO dB ML MO dM : Atom p₀ r (layerDomain side)) : Atom p₀ r (layerDomain side) :=
  let d1d := S.diffAt (psiDir4_cd1 S.i (hG4.of_le (by norm_num)) eU4)
    (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) eU4) (psiDir4_shift S.i hshift eU4)
  let d1o := oTraceAtom S (psiDir4_cd1 S.i (hG4.of_le (by norm_num)) eU4)
    (psiDir4_shift S.i hshift eU4)
  let d2d (v₁ v₂ : (ℝ × ℝ) × ℝ) := S.diffAt
    (psiDir4_cd1 S.i (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) v₁) v₂)
    (psiDir4_cd2 S.i (psiDir4_cd (n := 3) S.i hG4 v₁) v₂)
    (psi2Dir4_shift S.i hshift v₁ v₂)
  let d2o (v₁ v₂ : (ℝ × ℝ) × ℝ) := oTraceAtom S
    (psiDir4_cd1 S.i (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) v₁) v₂)
    (psi2Dir4_shift S.i hshift v₁ v₂)
  let dB2 := atomMul dB (atomAdd BL BO)
  let tUU := mulDiffAtom (d2d eU4 eU4) (d2o eU4 eU4) (atomMul BL BL) dB2
  let tXU := atomMul (mulDiffAtom (d2d eU4 eX4) (d2o eU4 eX4) BL dB) (xiAt S)
  let tEU := mulDiffAtom (d2d eU4 eE4) (d2o eU4 eE4) BL dB
  let tU1 := (mulDiffAtom d1d d1o ML dM).const_mul 2
  let tUX := atomMul (mulDiffAtom (d2d eX4 eU4) (d2o eX4 eU4) BL dB) (xiAt S)
  let tXX := atomMul (d2d eX4 eX4) (atomMul (xiAt S) (xiAt S))
  let tEX := atomMul (d2d eX4 eE4) (xiAt S)
  let tUE := mulDiffAtom (d2d eE4 eU4) (d2o eE4 eU4) BL dB
  let tXE := atomMul (d2d eE4 eX4) (xiAt S)
  let tEE := d2d eE4 eE4
  (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd
    tUU tXU) tEU) tU1) tUX) tXX) tEX) tUE) tXE) tEE).const_mul (1 / 2)
private theorem pathSecond4DiffAtom_f {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG4 : ContDiffOn ℝ 4 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    {BL BO dB ML MO dM : Atom p₀ r (layerDomain side)} {z : ℝ × (ℝ × ℝ)}
    (hdB : dB.f z = BL.f z - BO.f z) (hdM : dM.f z = ML.f z - MO.f z) :
    (pathSecond4DiffAtom S hG4 hshift BL BO dB ML MO dM).f z =
      pathSecond4 P E side G (base4 P φm φp D side z) z.1 (BL.f z) (ML.f z) -
        pathSecond4 P E side G (trace4 P φm φp side z.2.1) z.1 (BO.f z) (MO.f z) := by
  simp only [pathSecond4DiffAtom, pathSecond4, mulDiffAtom, atomMul_apply, atomAdd_apply,
    Atom.const_mul, SrcPack.diffAt, oTraceAtom, tAtomOf, tAtom, Function.comp_apply,
    xiAt, xiAtom, idf, hdB, hdM, psi2Dir4, eU4, eX4, eE4]
  have ht : traceBoxCurve P (outer φm φp side) z.2.1 = trace4 P φm φp side z.2.1 := rfl
  rw [ht]
  ring
private theorem pathSecond4DiffAtom_dec {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r)
    {G : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hG4 : ContDiffOn ℝ 4 G (coefBox P E side))
    (hshift : ∀ (m : ℤ) p, p ∈ coefBox P E side → G (p + m • boxShift P.T) = G p)
    {BL BO dB ML MO dM : Atom p₀ r (layerDomain side)} {κ : ℝ} (hκnn : 0 ≤ κ)
    (hκS : κ ≤ S.κ) (hBL : 0 ≤ BL.k) (hBO : 0 ≤ BO.k) (hdB0 : 0 ≤ dB.k) (hdB : κ ≤ dB.k)
    (hML : 0 ≤ ML.k) (hMO : 0 ≤ MO.k) (hdM0 : 0 ≤ dM.k) (hdM : κ ≤ dM.k) :
    κ ≤ (pathSecond4DiffAtom S hG4 hshift BL BO dB ML MO dM).k := by
  have hd1k : κ ≤ (S.diffAt (psiDir4_cd1 S.i (hG4.of_le (by norm_num)) eU4)
      (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) eU4) (psiDir4_shift S.i hshift eU4)).k := hκS
  have hd2k : ∀ v₁ v₂, κ ≤ (S.diffAt
      (psiDir4_cd1 S.i (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) v₁) v₂)
      (psiDir4_cd2 S.i (psiDir4_cd (n := 3) S.i hG4 v₁) v₂)
      (psi2Dir4_shift S.i hshift v₁ v₂)).k := fun _ _ => hκS
  have hd10 : 0 ≤ (S.diffAt (psiDir4_cd1 S.i (hG4.of_le (by norm_num)) eU4)
      (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) eU4) (psiDir4_shift S.i hshift eU4)).k :=
    hκnn.trans hκS
  have hd20 : ∀ v₁ v₂, 0 ≤ (S.diffAt
      (psiDir4_cd1 S.i (psiDir4_cd2 S.i (hG4.of_le (by norm_num)) v₁) v₂)
      (psiDir4_cd2 S.i (psiDir4_cd (n := 3) S.i hG4 v₁) v₂)
      (psi2Dir4_shift S.i hshift v₁ v₂)).k := fun _ _ => hκnn.trans hκS
  have hxi : 0 ≤ (xiAt S).k := xiAt_nn S
  have hdB20 : 0 ≤ (atomMul dB (atomAdd BL BO)).k := atomMul_nn' hdB0 (atomAdd_nn' hBL hBO)
  have hdB2 : κ ≤ (atomMul dB (atomAdd BL BO)).k :=
    atomMul_dec' hdB0 (atomAdd_nn' hBL hBO) (Or.inl hdB)
  simp only [pathSecond4DiffAtom]
  refine const_mul_dec _ (atomAdd_dec' (atomAdd_dec' (atomAdd_dec' (atomAdd_dec' (atomAdd_dec'
    (atomAdd_dec' (atomAdd_dec' (atomAdd_dec' (atomAdd_dec'
      (mulDiffAtom_dec (hd20 _ _) (atomMul_nn' hBL hBL) le_rfl hdB20 (hd2k _ _) hdB2)
      (atomMul_dec' (atomAdd_nn' (atomMul_nn' (hd20 _ _) hBL) (atomMul_nn' le_rfl hdB0)) hxi
        (Or.inl (mulDiffAtom_dec (hd20 _ _) hBL le_rfl hdB0 (hd2k _ _) hdB))))
      (mulDiffAtom_dec (hd20 _ _) hBL le_rfl hdB0 (hd2k _ _) hdB))
      (const_mul_dec _ (mulDiffAtom_dec hd10 hML le_rfl hdM0 hd1k hdM)))
      (atomMul_dec' (atomAdd_nn' (atomMul_nn' (hd20 _ _) hBL) (atomMul_nn' le_rfl hdB0)) hxi
        (Or.inl (mulDiffAtom_dec (hd20 _ _) hBL le_rfl hdB0 (hd2k _ _) hdB))))
      (atomMul_dec' (hd20 _ _) (atomMul_nn' hxi hxi) (Or.inl (hd2k _ _))))
      (atomMul_dec' (hd20 _ _) hxi (Or.inl (hd2k _ _))))
      (mulDiffAtom_dec (hd20 _ _) hBL le_rfl hdB0 (hd2k _ _) hdB))
      (atomMul_dec' (hd20 _ _) hxi (Or.inl (hd2k _ _))))
      (hd2k _ _))
end PathAtoms
section TailAssembly
private noncomputable def Q1BarS4A
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    {D : Pieces} {r C₀ C₂ κ₂ : ℝ} (S : SrcPack P φm φp p₀ E D side r)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r))
    (hQ2c : FamilyClass (layerDomain side) p₀ r (D.Q2 side))
    (hq0c : FamilyClass (layerDomain side) p₀ r (D.q0 side))
    (hC₀nn : 0 ≤ C₀)
    (hq0tail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.q0 side) a b c ξ t p| ≤ C₀ * Real.exp (-S.κ * |ξ|))
    (hC₂nn : 0 ≤ C₂)
    (hQ2tail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.Q2 side) a b c ξ t p| ≤ C₂ * Real.exp (-κ₂ * |ξ|))
    (σ : ℝ) : Atom p₀ r (layerDomain side) :=
  let i := i4.toSimple
  let hA4 := sideA_contDiffOn_four i4 side
  let hF4 := sideF_contDiffOn_four i4 side
  let vOA := vOAtom i side
  let muOA := muOAtom i side
  let Q2A := familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail
  let Q2xiA := familyXiAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail
  let q0A := familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail
  let q0xiA := familyXiAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail
  let Z2A := atomAdd Q2A (q0A.const_mul σ)
  let Z2xiA := atomAdd Q2xiA (q0xiA.const_mul σ)
  let LfA' := atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)
  let BfA' := atomAdd LfA' S.layerQ1At
  let MfA' := atomAdd (atomAdd (atomMul (atomMul (halfAt S) (atomMul (xiAt S) (xiAt S)))
    (jAt S)) (atomMul (xiAt S) (zAt S))) vOA
  let kLA := atomAdd (atomAdd MfA' (muOA.const_mul σ)) Z2A
  let kOA := atomAdd MfA' (muOA.const_mul σ)
  let A1fA' := atomAdd (atomAdd (atomMul (cAu S) BfA') (atomMul (xiAt S) (cAx S))) (cAe S)
  let A1DiffA := atomAdd (atomAdd (atomAdd
    (atomMul (dAu S) LfA') (atomMul (cAu S) S.layerQ1At))
    (atomMul (xiAt S) (dAx S))) (dAe S)
  let A0DiffA := dA S
  let vxA := atomAdd (v2xAt i side) ((muxAt i side).const_mul σ)
  let B3A := atomAdd (atomAdd (atomMul (xiAt S) vxA)
    (atomMul ((atomMul (xiAt S) (xiAt S)).const_mul (1 / 2)) (v1xxAt i side)))
    (atomMul ((atomMul (xiAt S) (atomMul (xiAt S) (xiAt S))).const_mul (1 / 6)) (phi3At i side))
  let D0A := hAt S
  let D1A := atomAdd (zAt S) (atomMul (xiAt S) (jAt S))
  let D2A := atomAdd (atomAdd vxA (atomMul (xiAt S) (v1xxAt i side)))
    (atomMul ((atomMul (xiAt S) (xiAt S)).const_mul (1 / 2)) (phi3At i side))
  let A2LA := pathSecond4Atom S (hA4.of_le (by norm_num)) (fullA_add_zsmul i) BfA' kLA
  let A3LA := pathThird4Atom S hA4 (fullA_add_zsmul i) BfA' kLA B3A
  let A2DiffA := pathSecond4DiffAtom S hA4 (fullA_add_zsmul i)
    BfA' LfA' S.layerQ1At kLA kOA Z2A
  let F2DiffA := pathSecond4DiffAtom S hF4 (fullF_add_zsmul i)
    BfA' LfA' S.layerQ1At kLA kOA Z2A
  let W3A := atomSub (atomSub (atomSub (atomSub (atomSub (atomSub (atomSub (atomSub (atomSub
    (atomMul (cAt S) Z2xiA) (q1tAt S hQ1reg)) (atomMul (rAt S) (q1pAt S hQ1reg)))
    (atomMul A3LA S.layerPhiAt)) (atomMul A2LA S.layerQ1xiAt)) (atomMul A1fA' Z2xiA))
    (atomMul A2DiffA D0A)) (atomMul A1DiffA D1A)) (atomMul A0DiffA D2A)) F2DiffA
  (atomSub W3A (atomMul (p1dAt i fixed side) S.layerQ0pAt)).const_mul (-σ)
private theorem Q1BarS4A_eq
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    {D : Pieces} {r C₀ C₂ κ₂ : ℝ} (S : SrcPack P φm φp p₀ E D side r)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r))
    (hQ2c : FamilyClass (layerDomain side) p₀ r (D.Q2 side))
    (hq0c : FamilyClass (layerDomain side) p₀ r (D.q0 side))
    (hOeq : D.outer2 side = outer2Frozen P φm φp E side)
    (hmueq : D.mu side = muSide P φm φp E side)
    (hC₀nn : 0 ≤ C₀)
    (hq0tail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.q0 side) a b c ξ t p| ≤ C₀ * Real.exp (-S.κ * |ξ|))
    (hC₂nn : 0 ≤ C₂)
    (hQ2tail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.Q2 side) a b c ξ t p| ≤ C₂ * Real.exp (-κ₂ * |ξ|))
    (σ : ℝ) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side) (hp : |z.2.2 - p₀ z.2.1| < r) :
    (Q1BarS4A i4 fixed S hQ1reg hQ2c hq0c hC₀nn hq0tail hC₂nn hQ2tail σ).f z =
      Q1BarS4fun P φm φp Qm Qp p₀ D side E σ z := by
  have hL : (atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)).f z = Lf P φm φp side E z := by
    simp only [atomAdd_apply, atomMul_apply, xiAt, xiAtom, hAt, hAtomOf, wAt, wAtomOf,
      tAtomOf, tAtom, Lf, idf, hf, wf]
  have hB : (atomAdd (atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)) S.layerQ1At).f z =
      Bf P D φm φp side E z := by
    rw [atomAdd_apply, hL]
    simp only [SrcPack.layerQ1At, Bf, Q1f]
  have hMO : (atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ)).f z =
      MfO P φm φp side E z + σ * muSide P φm φp E side (P.x0 z.2.1) z.2.1 := by
    simp only [atomAdd_apply, atomMul_apply, Atom.const_mul, halfAt, atomConst, xiAt, xiAtom,
      jAt, zAt, vOAtom, muOAtom, tAtomOf, tAtom, Function.comp_apply, Function.uncurry, id_eq,
      MfO, idf, jf, zf]
    ring
  have hkL : (atomAdd (atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ))
      (atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
        ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ))).f z =
      Mf P D φm φp side E z + σ * muf P D side z + (Q2f D side z + σ * q0f D side z) := by
    simp only [atomAdd_apply, atomMul_apply, Atom.const_mul, halfAt, atomConst, xiAt, xiAtom,
      jAt, zAt, vOAtom, muOAtom, tAtomOf, tAtom, Function.comp_apply, Function.uncurry, id_eq,
      familyValAtom, Mf, vf, vTrace, muf, Q2f, q0f, idf, jf, zf]
    rw [hOeq, hmueq]
    ring
  have hA2L := pathSecond4Atom_f S (sideA_contDiffOn_four i4 side |>.of_le (by norm_num))
    (fullA_add_zsmul i4.toSimple)
    (atomAdd (atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)) S.layerQ1At)
    (atomAdd (atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ))
      (atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
        ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ))) z
  have hA2Diff := pathSecond4DiffAtom_f S (sideA_contDiffOn_four i4 side)
    (fullA_add_zsmul i4.toSimple)
    (BL := atomAdd (atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)) S.layerQ1At)
    (BO := atomAdd (atomMul (xiAt S) (hAt S)) (wAt S))
    (dB := S.layerQ1At)
    (ML := atomAdd (atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ))
      (atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
        ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ)))
    (MO := atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ))
    (dM := atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
      ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ))
    (z := z) (by simp only [atomAdd_apply, SrcPack.layerQ1At]; ring) (by simp only [atomAdd_apply]; ring)
  have hF2Diff := pathSecond4DiffAtom_f S (sideF_contDiffOn_four i4 side)
    (fullF_add_zsmul i4.toSimple)
    (BL := atomAdd (atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)) S.layerQ1At)
    (BO := atomAdd (atomMul (xiAt S) (hAt S)) (wAt S))
    (dB := S.layerQ1At)
    (ML := atomAdd (atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ))
      (atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
        ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ)))
    (MO := atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ))
    (dM := atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
      ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ))
    (z := z) (by simp only [atomAdd_apply, SrcPack.layerQ1At]; ring) (by simp only [atomAdd_apply]; ring)
  have hA3L := pathThird4Atom_f S (sideA_contDiffOn_four i4 side) (fullA_add_zsmul i4.toSimple)
    (atomAdd (atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)) S.layerQ1At)
    (atomAdd (atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ))
      (atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
        ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ)))
    (atomAdd (atomAdd (atomMul (xiAt S) (atomAdd (v2xAt i4.toSimple side) ((muxAt i4.toSimple side).const_mul σ)))
      (atomMul ((atomMul (xiAt S) (xiAt S)).const_mul (1 / 2)) (v1xxAt i4.toSimple side)))
      (atomMul ((atomMul (xiAt S) (atomMul (xiAt S) (xiAt S))).const_mul (1 / 6)) (phi3At i4.toSimple side))) z
  have ht4 : trace4 P φm φp side z.2.1 = traceBoxCurve P (outer φm φp side) z.2.1 := rfl
  dsimp only [Q1BarS4A]
  change -σ * _ = _
  simp only [atomSub_apply]
  rw [hF2Diff]
  simp only [atomMul_apply]
  rw [hA2Diff, hA2L, hA3L, hB, hL, hMO, hkL, ht4]
  simp only [atomAdd_apply, atomMul_apply, Atom.const_mul, Q1BarS4fun, Q1BarW3f, A1f, A1Of, Bf, Lf,
    A02f_at S hξ hp, A12f_at S hξ hp, Ae2f_at S hξ hp, A0f_at S z, Abarf_at S z, Abaruf_at S z,
    Abarxf_at S z, Abaref_at S z, SrcPack.layerPhiAt, SrcPack.layerQ1At, SrcPack.layerQ1xiAt,
    Q0pf_at S hξ hp, dA, dAu, dAx, dAe, cAu, cAx, cAe, SrcPack.diffAt, SrcPack.chartAtom,
    cAt, cAtomOf, rAt, rAtomOf, hAt, hAtomOf, jAt, zAt, wAt, wAtomOf, xiAt, xiAtom,
    q1tAt, q1pAt, p1dAt, phi3At, v1xxAt, v2xAt, muxAt, tAtomOf, tAtom, Function.comp_apply,
    Function.uncurry, id_eq, familyValAtom, familyXiAtom, psiAu, psiAx, psiAe, Q2f, Q2xif, q0f,
    q0xif, Phif, Q1f, Q1xif, p1df, phi3f, v1xxf, v2xf, muxf, idf, cf, rhof, hf, jf, zf, wf,
    vf, vTrace, muf, hOeq, hmueq]
  ring
private theorem Q1BarS4A_dec
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    {D : Pieces} {r C₀ C₂ κ₂ : ℝ} (S : SrcPack P φm φp p₀ E D side r)
    (hκ₂pos : 0 < κ₂)
    (hQ1reg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (parDom (layerDomain side) p₀ r))
    (hQ2c : FamilyClass (layerDomain side) p₀ r (D.Q2 side))
    (hq0c : FamilyClass (layerDomain side) p₀ r (D.q0 side))
    (hC₀nn : 0 ≤ C₀)
    (hq0tail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.q0 side) a b c ξ t p| ≤ C₀ * Real.exp (-S.κ * |ξ|))
    (hC₂nn : 0 ≤ C₂)
    (hQ2tail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.Q2 side) a b c ξ t p| ≤ C₂ * Real.exp (-κ₂ * |ξ|))
    (σ : ℝ) :
    min S.κ κ₂ ≤ (Q1BarS4A i4 fixed S hQ1reg hQ2c hq0c hC₀nn hq0tail hC₂nn hQ2tail σ).k := by
  let κ₀ := min S.κ κ₂
  have hκ₀pos : 0 < κ₀ := lt_min S.hκpos hκ₂pos
  have hκ₀nn : 0 ≤ κ₀ := hκ₀pos.le
  have hκS : κ₀ ≤ S.κ := min_le_left _ _
  have hκ₂ : κ₀ ≤ κ₂ := min_le_right _ _
  have hQ2 : κ₀ ≤ (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail).k := hκ₂
  have hQ2xi : κ₀ ≤ (familyXiAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail).k := hκ₂
  have hq0 : κ₀ ≤ (familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).k := hκS
  have hq0xi : κ₀ ≤ (familyXiAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).k := hκS
  have hZ2 : κ₀ ≤ (atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
      ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ)).k :=
    atomAdd_dec' hQ2 (const_mul_dec _ hq0)
  have hZ2xi : κ₀ ≤ (atomAdd (familyXiAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
      ((familyXiAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ)).k :=
    atomAdd_dec' hQ2xi (const_mul_dec _ hq0xi)
  have hL0 : 0 ≤ (atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)).k :=
    atomAdd_nn' (atomMul_nn' (xiAt_nn S) (hAt_nn S)) (wAt_nn S)
  have hQ10 : 0 ≤ S.layerQ1At.k := S.hκpos.le
  have hB0 : 0 ≤ (atomAdd (atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)) S.layerQ1At).k :=
    atomAdd_nn' hL0 hQ10
  have hMO0 : 0 ≤ (atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ)).k :=
    atomAdd_nn' (atomAdd_nn' (atomAdd_nn' (atomMul_nn' (atomMul_nn' (halfAt_nn S)
      (atomMul_nn' (xiAt_nn S) (xiAt_nn S))) (jAt_nn S)) (atomMul_nn' (xiAt_nn S) (zAt_nn S)))
      le_rfl) le_rfl
  have hkL0 : 0 ≤ (atomAdd (atomAdd (atomAdd (atomAdd (atomMul (atomMul (halfAt S)
      (atomMul (xiAt S) (xiAt S))) (jAt S)) (atomMul (xiAt S) (zAt S)))
      (vOAtom i4.toSimple side)) ((muOAtom i4.toSimple side).const_mul σ))
      (atomAdd (familyValAtom (D.Q2 side) hQ2c S.hp0c hC₂nn hQ2tail)
        ((familyValAtom (D.q0 side) hq0c S.hp0c hC₀nn hq0tail).const_mul σ))).k :=
    atomAdd_nn' hMO0 (hκ₀nn.trans hZ2)
  have hA10 : 0 ≤ (atomAdd (atomAdd (atomMul (cAu S) (atomAdd (atomAdd (atomMul (xiAt S) (hAt S))
      (wAt S)) S.layerQ1At)) (atomMul (xiAt S) (cAx S))) (cAe S)).k :=
    atomAdd_nn' (atomAdd_nn' (atomMul_nn' (cAu_nn S) hB0) (atomMul_nn' (xiAt_nn S) (cAx_nn S)))
      (cAe_nn S)
  have hA1Diff : κ₀ ≤ (atomAdd (atomAdd (atomAdd (atomMul (dAu S) (atomAdd (atomMul (xiAt S) (hAt S))
      (wAt S))) (atomMul (cAu S) S.layerQ1At)) (atomMul (xiAt S) (dAx S))) (dAe S)).k :=
    atomAdd_dec' (atomAdd_dec' (atomAdd_dec'
      (atomMul_dec' (hκ₀nn.trans hκS) hL0 (Or.inl hκS))
      (atomMul_dec' (cAu_nn S) hQ10 (Or.inr hκS)))
      (atomMul_dec' (xiAt_nn S) (hκ₀nn.trans hκS) (Or.inr hκS))) hκS
  have hB30 : 0 ≤ (atomAdd (atomAdd (atomMul (xiAt S) (atomAdd (v2xAt i4.toSimple side)
      ((muxAt i4.toSimple side).const_mul σ)))
      (atomMul ((atomMul (xiAt S) (xiAt S)).const_mul (1 / 2)) (v1xxAt i4.toSimple side)))
      (atomMul ((atomMul (xiAt S) (atomMul (xiAt S) (xiAt S))).const_mul (1 / 6))
        (phi3At i4.toSimple side))).k :=
    atomAdd_nn' (atomAdd_nn' (atomMul_nn' (xiAt_nn S) (atomAdd_nn' le_rfl le_rfl))
      (atomMul_nn' (const_mul_nn _ (atomMul_nn' (xiAt_nn S) (xiAt_nn S))) le_rfl))
      (atomMul_nn' (const_mul_nn _ (atomMul_nn' (xiAt_nn S)
        (atomMul_nn' (xiAt_nn S) (xiAt_nn S)))) le_rfl)
  have hD20 : 0 ≤ (atomAdd (atomAdd (atomAdd (v2xAt i4.toSimple side) ((muxAt i4.toSimple side).const_mul σ))
      (atomMul (xiAt S) (v1xxAt i4.toSimple side)))
      (atomMul ((atomMul (xiAt S) (xiAt S)).const_mul (1 / 2)) (phi3At i4.toSimple side))).k :=
    atomAdd_nn' (atomAdd_nn' (atomAdd_nn' le_rfl le_rfl) (atomMul_nn' (xiAt_nn S) le_rfl))
      (atomMul_nn' (const_mul_nn _ (atomMul_nn' (xiAt_nn S) (xiAt_nn S))) le_rfl)
  have hA2L0 := pathSecond4Atom_nn S (sideA_contDiffOn_four i4 side |>.of_le (by norm_num))
    (fullA_add_zsmul i4.toSimple) hB0 hkL0
  have hA3L0 := pathThird4Atom_nn S (sideA_contDiffOn_four i4 side)
    (fullA_add_zsmul i4.toSimple) hB0 hkL0 hB30
  have hA2D := pathSecond4DiffAtom_dec S (sideA_contDiffOn_four i4 side)
    (fullA_add_zsmul i4.toSimple) hκ₀nn hκS hB0 hL0 hQ10 hκS hkL0 hMO0 (hκ₀nn.trans hZ2) hZ2
  have hF2D := pathSecond4DiffAtom_dec S (sideF_contDiffOn_four i4 side)
    (fullF_add_zsmul i4.toSimple) hκ₀nn hκS hB0 hL0 hQ10 hκS hkL0 hMO0 (hκ₀nn.trans hZ2) hZ2
  dsimp only [Q1BarS4A]
  refine const_mul_dec _ (atomSub_dec' (atomSub_dec' (atomSub_dec' (atomSub_dec' (atomSub_dec'
    (atomSub_dec' (atomSub_dec' (atomSub_dec' (atomSub_dec' (atomSub_dec'
      (atomMul_dec' (cAt_nn S) (hκ₀nn.trans hZ2xi) (Or.inr hZ2xi)) hκS)
      (atomMul_dec' (rAt_nn S) (hκ₀nn.trans hκS) (Or.inr hκS)))
      (atomMul_dec' hA3L0 (hκ₀nn.trans hκS) (Or.inr hκS)))
      (atomMul_dec' hA2L0 (hκ₀nn.trans hκS) (Or.inr hκS)))
      (atomMul_dec' hA10 (hκ₀nn.trans hZ2xi) (Or.inr hZ2xi)))
      (atomMul_dec' (hκ₀nn.trans hA2D) (hAt_nn S) (Or.inl hA2D)))
      (atomMul_dec' (hκ₀nn.trans hA1Diff) (atomAdd_nn' (zAt_nn S) (atomMul_nn' (xiAt_nn S) (jAt_nn S)))
        (Or.inl hA1Diff)))
      (atomMul_dec' (hκ₀nn.trans hκS) hD20 (Or.inl hκS))) hF2D)
    (atomMul_dec' le_rfl (hκ₀nn.trans hκS) (Or.inr hκS)))
private theorem exists_atom_tail3 {D : Pieces} {r : ℝ}
    (S : SrcPack P φm φp p₀ E D side r) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (A : Atom p₀ r (layerDomain side)) (hAk : κ₀ ≤ A.k) :
    ∃ B₃ k₃ : ℝ, 0 < B₃ ∧ 0 < k₃ ∧ ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      |A.f (ξ, (t, p))| ≤ B₃ * Real.exp (-k₃ * |ξ|) ∧
      |familyT (fun y τ q => A.f (y, (τ, q))) ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) ∧
      |familyP (fun y τ q => A.f (y, (τ, q))) ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) := by
  classical
  obtain ⟨Cpow, hCpow, hpow⟩ := pow_mul_exp_abs_le hκ₀ A.m
  have hCnn : 0 ≤ A.C := A.bf.Cnn
  have hDnn : 0 ≤ A.D := A.bt.Cnn
  refine ⟨(A.C + A.D + 1) * Cpow, κ₀ / 2, by positivity, by linarith, fun ξ t p hξ hp => ?_⟩
  have hz : (ξ, (t, p)) ∈ layerDomain side ×ˢ parameterDomain p₀ r := ⟨hξ, hp⟩
  have hexp : 0 ≤ Real.exp (-(κ₀ / 2) * |ξ|) := (Real.exp_pos _).le
  have hstep : ∀ {M : ℝ} (hM : 0 ≤ M) (hle : M ≤ A.C + A.D + 1)
      {v : ℝ} (hv : |v| ≤ M * (1 + |ξ|) ^ A.m * Real.exp (-κ₀ * |ξ|)),
      |v| ≤ (A.C + A.D + 1) * Cpow * Real.exp (-(κ₀ / 2) * |ξ|) := by
    intro M hM hle v hv
    refine hv.trans ?_
    have h1 : M * (1 + |ξ|) ^ A.m * Real.exp (-κ₀ * |ξ|) ≤ M * (Cpow * Real.exp (-(κ₀ / 2) * |ξ|)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow ξ) hM
    have h2 : M * (Cpow * Real.exp (-(κ₀ / 2) * |ξ|)) ≤
        (A.C + A.D + 1) * Cpow * Real.exp (-(κ₀ / 2) * |ξ|) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hCpow.le) hexp
    exact h1.trans h2
  refine ⟨hstep hCnn (by linarith) ((A.bf.mono_k hAk).le _ hz), ?_, ?_⟩
  · rw [show familyT (fun y τ q => A.f (y, (τ, q))) ξ t p = A.dt (ξ, (t, p)) from
      (A.has_t (ξ, (t, p)) hz).deriv]
    exact hstep hDnn (by linarith) ((A.bt.mono_k hAk).le _ hz)
  · rw [show familyP (fun y τ q => A.f (y, (τ, q))) ξ t p = A.dp (ξ, (t, p)) from
      (A.has_p (ξ, (t, p)) hz).deriv]
    exact hstep hDnn (by linarith) ((A.bp.mono_k hAk).le _ hz)
private theorem c4StagePack_exists_q1ExplicitSource_tail3_side_sigma
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) :
    ∃ B₃ k₃ : ℝ, 0 < B₃ ∧ 0 < k₃ ∧ ∀ ξ t p : ℝ,
      ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      |q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
        (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) ∧
      |familyT (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
        (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) ∧
      |familyP (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
        (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) := by
  have i := i4.toSimple
  obtain ⟨C₂, κ₂, hC₂pos, hκ₂pos, L⟩ := c4StagePack_exists_Q2P2StageLaws i4 fixed remaining
  obtain ⟨B, hBnn, hB⟩ := inst_exists_B i side
  obtain ⟨X, hXnn, hX⟩ := inst_exists_X i
  have hO := outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i
  have hO2per : ∀ t, (c4StagePiecesQ2P2 i4 fixed remaining).outer2 side (P.x0 (t + P.T)) (t + P.T) =
      (c4StagePiecesQ2P2 i4 fixed remaining).outer2 side (P.x0 t) t := by
    intro t
    change outer2Frozen P φm φp E side (P.x0 (t + P.T)) (t + P.T) =
      outer2Frozen P φm φp E side (P.x0 t) t
    rw [i.h.geometry.interface_periodic t]
    exact outer2Frozen_periodic i side (P.x0 t) t (by
      cases side with
      | minus => exact interface_mem_left i t
      | plus => exact interface_mem_right i t)
  let S := srcPackOfLaws (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    L.stageLaws (fun _ => rfl) hO hO2per (contDiff_p0 i) i.tr.periodic
    (c4StagePack i4 fixed).pos.2.2.2.2.2.1
    (le_of_lt (c4StagePack i4 fixed).pos.2.2.2.2.1)
    (c4StagePack i4 fixed).pos.2.2.2.1 B X hB hX hBnn hXnn
  have hC₀nn : 0 ≤ (c4StagePack i4 fixed).C_com := (le_of_lt (c4StagePack i4 fixed).pos.2.2.2.2.1)
  have hq0tail : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) ((c4StagePiecesQ2P2 i4 fixed remaining).q0 side) a b c ξ t p| ≤
        (c4StagePack i4 fixed).C_com * Real.exp (-S.κ * |ξ|) := fun ξ t p hξ hp a b c ha hbc =>
    L.stageLaws.q0_tail side ξ t p hξ hp a b c ha hbc
  let A := Q1BarS4A i4 fixed S (L.stageLaws.Q1_parameter_regular side) (L.family_class_Q2 side)
    (L.stageLaws.q0_family_class side) hC₀nn hq0tail hC₂pos.le (fun ξ t p hξ hp a b c ha hbc =>
      L.family_tail_Q2 side ξ t p hξ hp a b c ha hbc) σ
  obtain ⟨B₃, k₃, hB₃, hk₃, hbd⟩ :=
    exists_atom_tail3 S (lt_min S.hκpos hκ₂pos) A
      (Q1BarS4A_dec i4 fixed S hκ₂pos (L.stageLaws.Q1_parameter_regular side)
        (L.family_class_Q2 side) (L.stageLaws.q0_family_class side) hC₀nn hq0tail hC₂pos.le
        (fun ξ t p hξ hp a b c ha hbc => L.family_tail_Q2 side ξ t p hξ hp a b c ha hbc) σ)
  refine ⟨B₃, k₃, hB₃, hk₃, fun ξ t p hξ hp => ?_⟩
  have heq : ∀ y τ q, y ∈ layerDomain side → |q - p₀ τ| < (c4StagePack i4 fixed).r_com →
      q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
        (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ y τ q = A.f (y, (τ, q)) := by
    intro y τ q hy hq
    exact (q1ExplicitSource_eq_Q1BarS4fun (D := c4StagePiecesQ2P2 i4 fixed remaining)
      i (fun _ => rfl) (L.family_class_Q2 side) (L.stageLaws.q0_family_class side) rfl rfl
      L.stageLaws.tube_inside σ hy hq).trans
      (Q1BarS4A_eq i4 fixed S (L.stageLaws.Q1_parameter_regular side) (L.family_class_Q2 side)
        (L.stageLaws.q0_family_class side) rfl rfl hC₀nn hq0tail hC₂pos.le
        (fun ξ t p hξ hp a b c ha hbc => L.family_tail_Q2 side ξ t p hξ hp a b c ha hbc)
        σ hy hq).symm
  have hopen := isOpen_parameterDomain (contDiff_p0 i).continuous (c4StagePack i4 fixed).r_com
  have ht_eq : familyT (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p =
      familyT (fun y τ q => A.f (y, (τ, q))) ξ t p := by
    have hcont : ContinuousAt (fun τ : ℝ => (τ, p)) t := continuousAt_id.prodMk continuousAt_const
    have hev : (fun τ => q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ τ p) =ᶠ[𝓝 t]
        (fun τ => A.f (ξ, (τ, p))) := by
      filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hp)] with τ hτ
      exact heq ξ τ p hξ hτ
    exact hev.deriv_eq
  have hp_eq : familyP (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p =
      familyP (fun y τ q => A.f (y, (τ, q))) ξ t p := by
    have hcont : ContinuousAt (fun q : ℝ => (t, q)) p := continuousAt_const.prodMk continuousAt_id
    have hev : (fun q => q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t q) =ᶠ[𝓝 p]
        (fun q => A.f (ξ, (t, q))) := by
      filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hp)] with q hq
      exact heq ξ t q hξ hq
    exact hev.deriv_eq
  have hb := hbd ξ t p hξ hp
  rw [heq ξ t p hξ hp, ht_eq, hp_eq]
  exact hb
theorem c4StagePack_exists_q1ExplicitSource_tail3
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ B₃ k₃ : ℝ, 0 < B₃ ∧ 0 < k₃ ∧ ∀ (side : Side) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) →
      ∀ (ξ t p : ℝ), ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      |q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
        (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) ∧
      |familyT (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
        (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) ∧
      |familyP (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
        (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) := by
  obtain ⟨Bmm, kmm, hBmm, hkmm, hmm⟩ :=
    c4StagePack_exists_q1ExplicitSource_tail3_side_sigma i4 fixed remaining .minus (-1)
  obtain ⟨Bmp, kmp, hBmp, hkmp, hmp⟩ :=
    c4StagePack_exists_q1ExplicitSource_tail3_side_sigma i4 fixed remaining .minus 1
  obtain ⟨Bpm, kpm, hBpm, hkpm, hpm⟩ :=
    c4StagePack_exists_q1ExplicitSource_tail3_side_sigma i4 fixed remaining .plus (-1)
  obtain ⟨Bpp, kpp, hBpp, hkpp, hpp⟩ :=
    c4StagePack_exists_q1ExplicitSource_tail3_side_sigma i4 fixed remaining .plus 1
  let B₃ := max (max Bmm Bmp) (max Bpm Bpp)
  let k₃ := min (min kmm kmp) (min kpm kpp)
  have hB₃ : 0 < B₃ := lt_of_lt_of_le hBmm (le_trans (le_max_left _ _) (le_max_left _ _))
  have hk₃ : 0 < k₃ := lt_min (lt_min hkmm hkmp) (lt_min hkpm hkpp)
  refine ⟨B₃, k₃, hB₃, hk₃, fun side σ hσ ξ t p hξ hp => ?_⟩
  have step : ∀ {B k : ℝ}, B ≤ B₃ → k₃ ≤ k → ∀ {v : ℝ}, |v| ≤ B * Real.exp (-k * |ξ|) →
      |v| ≤ B₃ * Real.exp (-k₃ * |ξ|) := fun {B k} hBB hkk {v} hv =>
    hv.trans (mul_le_mul (hBB) (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ]))
      (Real.exp_pos _).le (le_trans (le_of_lt hB₃) (by linarith)))
  rcases hσ with rfl | rfl <;> cases side
  · exact ⟨step (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (min_le_left _ _) (min_le_left _ _)) (hmm ξ t p hξ hp).1,
      step (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (min_le_left _ _) (min_le_left _ _)) (hmm ξ t p hξ hp).2.1,
      step (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (min_le_left _ _) (min_le_left _ _)) (hmm ξ t p hξ hp).2.2⟩
  · exact ⟨step (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (min_le_right _ _) (min_le_left _ _)) (hpm ξ t p hξ hp).1,
      step (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (min_le_right _ _) (min_le_left _ _)) (hpm ξ t p hξ hp).2.1,
      step (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (min_le_right _ _) (min_le_left _ _)) (hpm ξ t p hξ hp).2.2⟩
  · exact ⟨step (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _)) (hmp ξ t p hξ hp).1,
      step (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _)) (hmp ξ t p hξ hp).2.1,
      step (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _)) (hmp ξ t p hξ hp).2.2⟩
  · exact ⟨step (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (min_le_right _ _) (min_le_right _ _)) (hpp ξ t p hξ hp).1,
      step (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (min_le_right _ _) (min_le_right _ _)) (hpp ξ t p hξ hp).2.1,
      step (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (min_le_right _ _) (min_le_right _ _)) (hpp ξ t p hξ hp).2.2⟩
theorem c4StagePack_exists_q1Source_tail3
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ B₃ k₃ : ℝ, 0 < B₃ ∧ 0 < k₃ ∧ ∀ (side : Side) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) →
      ∀ (ξ t p : ℝ), ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      |q1Source P φm φp Qm Qp p₀ E (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t p| ≤
        B₃ * Real.exp (-k₃ * |ξ|) ∧
      |familyT (q1Source P φm φp Qm Qp p₀ E
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) ∧
      |familyP (q1Source P φm φp Qm Qp p₀ E
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p| ≤ B₃ * Real.exp (-k₃ * |ξ|) := by
  obtain ⟨B₃, k₃, hB₃, hk₃, hbd⟩ := c4StagePack_exists_q1ExplicitSource_tail3 i4 fixed remaining
  refine ⟨B₃, k₃, hB₃, hk₃, fun side σ hσ ξ t p hξ hp => ?_⟩
  have hopen := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have ht_eq : familyT (q1Source P φm φp Qm Qp p₀ E
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p =
      familyT (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p := by
    have hcont : ContinuousAt (fun τ : ℝ => (τ, p)) t := continuousAt_id.prodMk continuousAt_const
    have hev : (fun τ => q1Source P φm φp Qm Qp p₀ E
          (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ τ p) =ᶠ[𝓝 t]
        (fun τ => q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ τ p) := by
      filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hp)] with τ hτ
      exact c4StagePack_q1Source_eq_explicit i4 fixed remaining hm side σ hξ hτ
    exact hev.deriv_eq
  have hp_eq : familyP (q1Source P φm φp Qm Qp p₀ E
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p =
      familyP (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ) ξ t p := by
    have hcont : ContinuousAt (fun q : ℝ => (t, q)) p := continuousAt_const.prodMk continuousAt_id
    have hev : (fun q => q1Source P φm φp Qm Qp p₀ E
          (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t q) =ᶠ[𝓝 p]
        (fun q => q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) (c4StagePiecesQ2P2 i4 fixed remaining) side σ ξ t q) := by
      filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hp)] with q hq
      exact c4StagePack_q1Source_eq_explicit i4 fixed remaining hm side σ hξ hq
    exact hev.deriv_eq
  rw [c4StagePack_q1Source_eq_explicit i4 fixed remaining hm side σ hξ hp, ht_eq, hp_eq]
  exact hbd side σ hσ ξ t p hξ hp
end TailAssembly
end Rev128SecondOrderBarrier
