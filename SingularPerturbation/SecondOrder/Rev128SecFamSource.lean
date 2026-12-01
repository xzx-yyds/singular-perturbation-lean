import SingularPerturbation.SecondOrder.Rev128SecClampFam

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field} {q q' : ℝ}
noncomputable def Qfam (P : EquationData) (φm φp : Field) (q q' : ℝ) (side : Side) (p : ℝ) :
    ℝ → ℝ → ℝ :=
  fun ξ t => Qloc P φm φp q q' side ξ t p
noncomputable def Hfam (P : EquationData) (φm φp : Field) (q q' : ℝ) (p : ℝ) : ℝ → ℝ → ℝ :=
  DiplomPhysical.Pullback.FirstMatch.Hm P E φm (Qfam P φm φp q q' .minus p)
theorem Qfam_field (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (side : Side) (p : ℝ) :
    DiplomPhysical.Pullback.FirstMatch.Field (Iic 0) P.T (Qfam P φm φp q q' side p) :=
  Qloc_field i hq hq' hgap side p
theorem sideFacts_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    DiplomPhysical.Pullback.FirstMatch.SideFacts (Iic 0) P.T
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm (Qfam P φm φp q q' .minus p))
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm
        (Qfam P φm φp q q' .minus p))
      (Hfam (E := E) P φm φp q q' p)
      (DiplomPhysical.Pullback.FirstMatch.traceS P.Am P.fm P.x0 φm)
      (DiplomPhysical.Pullback.FirstMatch.Vm P E φm) := by
  let J := Iic (0:ℝ)
  let Y := Icc P.stateLo P.stateHi
  let e := fun t => φm (P.x0 t) t
  let Q := Qfam P φm φp q q' .minus p
  let u := fun x t => e t + Q x t
  have hi (t : ℝ) : (P.x0 t,t) ∈ leftClosed P.x0 := ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have er (t : ℝ) : e t ∈ Y := i.h.range_m _ (hi t)
  have ur (x : ℝ) (hx : x ∈ J) (t : ℝ) : u x t ∈ Y := by
    have h := Qloc_mem i hq hq' hgap .minus (ξ := x) (t := t) (p := p) (mem_Iic.mp hx)
    simpa only [u, e, Q, Qfam, Y, sideIv, phiTrace, traceM] using h
  have ce := DiplomPhysical.Pullback.JointCThree.left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  have pe : Function.Periodic e P.T := fun t => by
    simpa only [e, i.h.geometry.interface_periodic] using i.h.periodic_m _ (hi t)
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have h13 := h12.trans h23
  have fields {B : DiplomPhysical.Pullback.FirstJet.Coeff} (cb : ContDiffOn ℝ 2 (full B) (box P.stateLo P.stateHi E (leftClosed P.x0)))
      (pb : PeriodicData B P.stateLo P.stateHi E P.T (leftClosed P.x0)) :=
    DiplomPhysical.Pullback.FirstMatch.interface_fields
      (DiplomPhysical.Pullback.state_interval_nondegenerate i.h) i.hE i.hx.continuous
      i.h.geometry.interface_periodic
      (DiplomPhysical.Pullback.SideJets.uniqueDiff_left i.h.geometry (i.hx.of_le h13))
      (fun p => by simp only [leftClosed, mem_ofPred_eq, i.h.geometry.interface_periodic])
      (S := fun t => Icc (-1) (P.x0 t)) (fun t => hi t)
      (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).1 _ (hi t))
      (fun _ _ hz => hz) (cb.of_le h12) pb
  obtain ⟨av, au, axv, az⟩ := fields i.hAm i.pAm
  have fv := (fields i.hfm i.pfm).1
  have cq : DiplomPhysical.Pullback.FirstMatch.Field J P.T Q :=
    Qloc_field i hq hq' hgap .minus p
  have cΦ : DiplomPhysical.Pullback.FirstMatch.Field J P.T (fun x t => deriv (fun z => Q z t) x) := by
    have h := Qloc_deriv_field i hq hq' hgap .minus p
    simpa only [Q, Qfam] using h
  have cu : DiplomPhysical.Pullback.FirstMatch.Field J P.T u := by
    refine ⟨?_, ?_⟩
    · have h1 : Continuous (fun z : ℝ × ℝ => e z.2) := ce.continuous.comp continuous_snd
      exact h1.continuousOn.add cq.cont
    · intro x hx t
      simp only [u, pe t, cq.per x hx t]
  have cv := DiplomPhysical.Pullback.RegularData.left_correction_trace_continuous i.h i.hE
    (i.hx.of_le h23) (i.hum.of_le h23) i.hAm i.hfm i.pAm i.pfm
  have pv := (DiplomPhysical.Pullback.RegularData.left_correction i.h i.hE (i.hx.of_le h23)
    (i.hum.of_le h23) i.hAm i.hfm i.pAm i.pfm).2.1
  have hn (t : ℝ) : P.Am (e t) (P.x0 t) t 0 ≠ 0 := (i.h.sign_m _ (hi t)).ne'
  have cA := DiplomPhysical.Pullback.FirstMatch.state_sample av cu ur
  have cAu := DiplomPhysical.Pullback.FirstMatch.state_sample au cu ur
  obtain ⟨M, hM, HM⟩ := DiplomPhysical.Pullback.InterfaceJets.phase_bound
    i.h.geometry.period_pos av.cont av.per
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cv, pv, ⟨M, hM, fun t x hx => HM _ (ur x hx t) t⟩⟩
  ·
    have hgoal : DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm
          (Qfam P φm φp q q' .minus p) = fun x t => P.Am (u x t) (P.x0 t) t 0 := rfl
    rw [hgoal]; exact cA
  ·
    have hgoal : DiplomPhysical.Pullback.FirstMatch.layerAx P.Am (Icc P.stateLo P.stateHi) P.x0 φm
          (Qfam P φm φp q q' .minus p)
        = fun x t => derivWithin (fun z => P.Am z (P.x0 t) t 0) (Icc P.stateLo P.stateHi) (u x t)
          * deriv (fun z => Q z t) x := rfl
    rw [hgoal]
    exact ⟨cAu.cont.mul cΦ.cont, fun x hx => (cAu.per x hx).mul (cΦ.per x hx)⟩
  ·
    exact DiplomPhysical.Pullback.FirstMatch.source_field av fv au axv az ce.continuous pe er hn
      cv pv (i.hx.of_le h13).continuous_deriv_one
      (DiplomPhysical.Pullback.LayerForcing.period_deriv i.h.geometry.interface_periodic)
      cq cΦ ur
  ·
    intro t x hx
    have hx' : x ≤ 0 := mem_Iic.mp hx
    have hd := Qloc_ode i hq hq' hgap .minus (ξ := x) (t := t) (p := p) hx'
    have dz := (DiplomPhysical.Pullback.LayerSourceJet.coeff_jets (i.hAm.of_le h12) i.hE
      (ur x hx t) (S := Icc (-1) (P.x0 t)) (hi t) (fun _ hz => hz)).1
    have hderiv : deriv (fun z => Q z t) x
        = Diplom.FF (famCoeff P .minus t) (traceM P φm t) (traceM P φm t + Q x t) := hd.deriv
    have du : HasDerivWithinAt (fun z => u z t) (deriv (fun z => Q z t) x) J x := by
      have h2 : HasDerivWithinAt (fun z => e t + Q z t)
          (Diplom.FF (famCoeff P .minus t) (traceM P φm t) (traceM P φm t + Q x t)) J x :=
        hd.hasDerivWithinAt.const_add (e t)
      rw [← hderiv] at h2
      simpa only [u] using h2
    have hcomp := dz.comp x du (fun z hz => ur z hz t)
    have hgoal : (fun z => DiplomPhysical.Pullback.FirstMatch.layerA P.Am P.x0 φm Q z t)
        = fun z => P.Am (u z t) (P.x0 t) t 0 := rfl
    rw [hgoal]
    exact hcomp
  ·
    have h1 : Continuous (fun t => P.fm (e t) (P.x0 t) t 0) :=
      fv.cont.comp_continuous (ce.continuous.prodMk continuous_id) (fun t => ⟨er t, trivial⟩)
    have h2 : Continuous (fun t => P.Am (e t) (P.x0 t) t 0) :=
      av.cont.comp_continuous (ce.continuous.prodMk continuous_id) (fun t => ⟨er t, trivial⟩)
    have h3 : Continuous (fun t => -P.fm (e t) (P.x0 t) t 0 / P.Am (e t) (P.x0 t) t 0) :=
      (h1.neg).div h2 hn
    unfold DiplomPhysical.Pullback.FirstMatch.traceS
      DiplomPhysical.Pullback.LayerSourceJet.slope
    exact h3
  ·
    intro t
    unfold DiplomPhysical.Pullback.FirstMatch.traceS
      DiplomPhysical.Pullback.LayerSourceJet.slope
    simp only [i.h.geometry.interface_periodic, i.h.periodic_m _ (hi t)]
    exact congrArg₂ (fun n d : ℝ => -n/d)
      (i.pfm ((e t, P.x0 t, t),0) ⟨⟨er t, hi t⟩, le_rfl, i.hE.le⟩)
      (i.pAm ((e t, P.x0 t, t),0) ⟨⟨er t, hi t⟩, le_rfl, i.hE.le⟩)
theorem profileSource_congr {A f : DiplomPhysical.Pullback.FirstJet.Coeff} {l r E b : ℝ} {D : Set (ℝ × ℝ)} {S : ℝ → Set ℝ}
    {x₀ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {Q Q' : ℝ → ℝ} {ξ t : ℝ}
    (h1 : Q ξ = Q' ξ) (h2 : deriv Q ξ = deriv Q' ξ) :
    DiplomPhysical.Pullback.WeightedSource.profileSource A f l r E b D S x₀ φ Q ξ t
      = DiplomPhysical.Pullback.WeightedSource.profileSource A f l r E b D S x₀ φ Q' ξ t := by
  simp only [DiplomPhysical.Pullback.WeightedSource.profileSource, h1, h2]
theorem Qfam_eq_Qm (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {z t : ℝ} (hz : z < 0) :
    Qfam P φm φp q q' .minus (p₀ t) z t = Qm z t := by
  have hp : |p₀ t - p₀ t| < r := by simpa using hr0
  have h1 := Qloc_eq_Q0cand_minus i hq hq' hgap hr (ξ := z) (t := t) (p := p₀ t) hp
  have h2 := (Q0cand_identify i qf z t).1 hz.le
  simpa only [Qfam] using h1.trans h2
theorem Hfam_p0_interior (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {ξ t : ℝ} (hξ : ξ < 0) :
    Hfam (E := E) P φm φp q q' (p₀ t) ξ t
      = DiplomPhysical.Pullback.FirstMatch.Hm P E φm Qm ξ t := by
  have heq : (fun z => Qfam P φm φp q q' .minus (p₀ t) z t) =ᶠ[𝓝 ξ] (fun z => Qm z t) :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds hξ) (fun z hz => Qfam_eq_Qm i hq hq' hgap hr hr0 qf hz)
  have hval : Qfam P φm φp q q' .minus (p₀ t) ξ t = Qm ξ t :=
    Qfam_eq_Qm i hq hq' hgap hr hr0 qf hξ
  have hderiv : deriv (fun z => Qfam P φm φp q q' .minus (p₀ t) z t) ξ
      = deriv (fun z => Qm z t) ξ := heq.deriv_eq
  simp only [Hfam, DiplomPhysical.Pullback.FirstMatch.Hm,
    DiplomPhysical.Pullback.WeightedSource.profileSource, hval, hderiv]
end Rev128SecondOrderBarrier
