import SingularPerturbation.SecondOrder.Rev128SecQ1Side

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
theorem sideIv_plus_iff (u : ℝ) :
    u ∈ sideIv P .plus ↔ -u ∈ Icc P.stateLo P.stateHi := by
  rw [sideIv_eq]
  simp only [edgeLo, edgeHi]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
theorem Qcl_amp_plus (ξ t p : ℝ) :
    phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-ξ) t p
      = -(traceP P φp t + Qcl P φm φp q q' .plus ξ t p) := by
  simp only [Qcl, Qloc, phiTrace, traceP]; ring
theorem Qcl_plus_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {ξ t p : ℝ}
    (hξ : 0 ≤ ξ) :
    traceP P φp t + Qcl P φm φp q q' .plus ξ t p ∈ Icc P.stateLo P.stateHi := by
  have h := Qloc_mem i hq hq' hgap .plus (ξ := -ξ) (t := t) (p := p) (by simp only [mem_Iic]; linarith)
  have hneg := Qcl_amp_plus (P := P) (φm := φm) (φp := φp) (q := q) (q' := q') ξ t p
  rw [sideIv_plus_iff] at h
  rw [hneg, neg_neg] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
theorem Qcl_ode_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {ξ t p : ℝ}
    (hξ : 0 ≤ ξ) :
    HasDerivAt (fun y => Qcl P φm φp q q' .plus y t p)
      (Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t)
        (phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-ξ) t p)) ξ := by
  have h := Qloc_ode i hq hq' hgap .plus (ξ := -ξ) (t := t) (p := p) (by linarith)
  have h2 := hasDerivAt_neg_comp_neg h
  simpa only [Qcl, Qloc] using h2
theorem Qcl_ode_plus' (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {ξ t p : ℝ}
    (hξ : 0 ≤ ξ) :
    HasDerivAt (fun y => Qcl P φm φp q q' .plus y t p)
      (Diplom.FF (fun y => P.Ap y (P.x0 t) t 0) (traceP P φp t)
        (traceP P φp t + Qcl P φm φp q q' .plus ξ t p)) ξ := by
  have h := Qcl_ode_plus i hq hq' hgap (ξ := ξ) (t := t) (p := p) hξ
  have hmem := Qcl_plus_mem i hq hq' hgap (ξ := ξ) (t := t) (p := p) hξ
  have hamp : -(traceP P φp t + Qcl P φm φp q q' .plus ξ t p) ∈ sideIv P .plus :=
    (sideIv_plus_iff _).mpr (by simpa only [neg_neg] using hmem)
  have hFF : Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t)
        (phiTrace P φm φp .plus t + Qloc P φm φp q q' .plus (-ξ) t p)
      = Diplom.FF (fun y => P.Ap y (P.x0 t) t 0) (traceP P φp t)
        (traceP P φp t + Qcl P φm φp q q' .plus ξ t p) := by
    rw [Qcl_amp_plus (P := P) (φm := φm) (φp := φp) (q := q) (q' := q') ξ t p]
    rw [FF_famCoeff_eq i .plus t (sliceA_mem i t .plus) hamp]
    have hslice : (fun y => sliceA P .plus y t) = reflCoeff (fun y => P.Ap y (P.x0 t) t 0) := rfl
    rw [hslice]
    simp only [phiTrace, traceP]
    rw [FF_reflCoeff (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t)
      (-(φp (P.x0 t) t + Qcl P φm φp q q' .plus ξ t p))]
    simp only [neg_neg]
  rw [hFF] at h
  exact h
theorem deriv_Qcl_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {t ξ p : ℝ}
    (hξ : 0 ≤ ξ) :
    deriv (fun y => Qcl P φm φp q q' .plus y t p) ξ
      = deriv (fun y => Qloc P φm φp q q' .plus y t p) (-ξ) :=
  (Qcl_ode_plus i hq hq' hgap hξ).deriv.trans
    (Qloc_ode i hq hq' hgap .plus (ξ := -ξ) (t := t) (p := p) (by linarith)).deriv.symm
theorem Qcl_plus_deriv_field (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    DiplomPhysical.Pullback.FirstMatch.Field (Ici 0) P.T
      (fun ξ t => deriv (fun y => Qcl P φm φp q q' .plus y t p) ξ) := by
  obtain ⟨hc, hp⟩ := Qloc_deriv_field i hq hq' hgap .plus p
  refine ⟨?_, ?_⟩
  · have hmap : ContinuousOn (fun z : ℝ × ℝ => (-z.1, z.2)) (Ici 0 ×ˢ univ) := by fun_prop
    have h1 := hc.comp hmap (fun z hz => ⟨by
      have h := hz.1
      simp only [mem_Ici] at h
      simp only [mem_Iic]
      linarith, trivial⟩)
    refine h1.congr (fun z hz => ?_)
    exact deriv_Qcl_plus i hq hq' hgap hz.1
  · intro ξ hξ t
    show deriv (fun y => Qcl P φm φp q q' .plus y (t + P.T) p) ξ
      = deriv (fun y => Qcl P φm φp q q' .plus y t p) ξ
    rw [deriv_Qcl_plus i hq hq' hgap hξ, deriv_Qcl_plus i hq hq' hgap hξ]
    exact hp (-ξ) (by have h := hξ; simp only [mem_Ici] at h; simp only [mem_Iic]; linarith) t
theorem Qcl_plus_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) {c : ℝ} (hc : 0 < c)
    (hratio : ∀ t (u : ℝ), phiTrace P φm φp .plus t < u → u ≤ pmTrace P φm φp .plus t →
      c * (u - phiTrace P φm φp .plus t)
        ≤ Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t) u)
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∀ t (ξ : ℝ) (p : ℝ), 0 ≤ ξ →
      |Qcl P φm φp q q' .plus ξ t p|
        ≤ (P.stateHi - P.stateLo) * Real.exp (-c * |ξ|) := by
  intro t ξ p hξ
  have h1 := Qloc_tail_of i .plus hc hratio hq hq' hgap t (-ξ) p (by linarith)
  have he : c * -ξ = -c * |ξ| := by
    rw [abs_of_nonneg hξ]; ring
  have h2 : |Qcl P φm φp q q' .plus ξ t p|
      = |Qloc P φm φp q q' .plus (-ξ) t p| := by
    rw [show Qcl P φm φp q q' .plus ξ t p
        = -Qloc P φm φp q q' .plus (-ξ) t p from rfl, abs_neg]
  rw [h2]
  simpa only [he] using h1
theorem Qcl_plus_deriv_tail (i : SecondBarrierInputsSimple P φm φp p₀ E) {c : ℝ} (hc : 0 < c)
    (hratio : ∀ t (u : ℝ), phiTrace P φm φp .plus t < u → u ≤ pmTrace P φm φp .plus t →
      c * (u - phiTrace P φm φp .plus t)
        ≤ Diplom.FF (famCoeff P .plus t) (phiTrace P φm φp .plus t) u)
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t (ξ : ℝ) (p : ℝ), 0 ≤ ξ →
      |deriv (fun y => Qcl P φm φp q q' .plus y t p) ξ|
        ≤ C * Real.exp (-c * |ξ|) := by
  obtain ⟨C, hC, hD⟩ := Qloc_deriv_tail_of i .plus hc hratio hq hq' hgap
  refine ⟨C, hC, fun t ξ p hξ => ?_⟩
  rw [deriv_Qcl_plus i hq hq' hgap hξ]
  have he : c * -ξ = -c * |ξ| := by rw [abs_of_nonneg hξ]; ring
  simpa only [he] using hD t (-ξ) p (by linarith)
noncomputable def HfamP (P : EquationData) (φm φp : Field) (q q' : ℝ) (E : ℝ) (p : ℝ) :
    ℝ → ℝ → ℝ :=
  fun ξ t => DiplomPhysical.Pullback.FirstMatch.Hp P E φp
    (fun ξ t => Qcl P φm φp q q' .plus ξ t p) ξ t
theorem HfamP_decay (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧ ∀ t (p : ℝ) (ξ : ℝ), 0 ≤ ξ →
      |HfamP P φm φp q q' E p ξ t| ≤ B * Real.exp (-k * |ξ|) := by
  obtain ⟨c, hc, hratio⟩ := exists_ratio i hq hq' hgap .plus
  have hQ := Qcl_plus_tail i hc hratio hq hq' hgap
  obtain ⟨Cd, hCd, hD⟩ := Qcl_plus_deriv_tail i hc hratio hq hq' hgap
  have hL : 0 < P.stateHi - P.stateLo := sub_pos.mpr (stateLt i)
  have h12 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  set Cm : ℝ := max Cd (P.stateHi - P.stateLo) with hCm
  have hCm0 : 0 < Cm := lt_max_of_lt_left hCd
  obtain ⟨B, hB, henv⟩ := DiplomPhysical.Pullback.WeightedSource.right_source_envelope
    i.h i.hE (i.hx.of_le h12) (i.hup.of_le h12) i.hAp i.hfp i.pAp i.pfp (C := Cm) hCm0.le hc
  refine ⟨B, hB, c / 2, by linarith, ?_⟩
  intro t p ξ hξ
  have hq1 : |Qcl P φm φp q q' .plus ξ t p| ≤ Cm * Real.exp (-c * |ξ|) :=
    le_trans (hQ t ξ p hξ) (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hq2 : |deriv (fun y => Qcl P φm φp q q' .plus y t p) ξ| ≤ Cm * Real.exp (-c * |ξ|) :=
    le_trans (hD t ξ p hξ) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hmemY : φp (P.x0 t) t + Qcl P φm φp q q' .plus ξ t p ∈ Icc P.stateLo P.stateHi :=
    Qcl_plus_mem i hq hq' hgap hξ
  exact henv t ξ (Qcl P φm φp q q' .plus ξ t p)
    (deriv (fun y => Qcl P φm φp q q' .plus y t p) ξ) hmemY hq1 hq2
theorem sideFacts_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (p : ℝ) :
    DiplomPhysical.Pullback.FirstMatch.SideFacts (Ici 0) P.T
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp
        (fun ξ t => Qcl P φm φp q q' .plus ξ t p))
      (DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp
        (fun ξ t => Qcl P φm φp q q' .plus ξ t p))
      (HfamP P φm φp q q' E p)
      (DiplomPhysical.Pullback.FirstMatch.traceS P.Ap P.fp P.x0 φp)
      (DiplomPhysical.Pullback.FirstMatch.Vp P E φp) := by
  let J := Ici (0:ℝ)
  let Y := Icc P.stateLo P.stateHi
  let e := fun t => φp (P.x0 t) t
  let Q := fun ξ t => Qcl P φm φp q q' .plus ξ t p
  let u := fun x t => e t + Q x t
  have hi (t : ℝ) : (P.x0 t,t) ∈ rightClosed P.x0 :=
    ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have er (t : ℝ) : e t ∈ Y := i.h.range_p _ (hi t)
  have ur (x : ℝ) (hx : x ∈ J) (t : ℝ) : u x t ∈ Y := by
    have h := Qcl_plus_mem i hq hq' hgap (ξ := x) (t := t) (p := p) (mem_Ici.mp hx)
    simpa only [u, e, Q, Y, traceP] using h
  have ce := DiplomPhysical.Pullback.JointCThree.right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
  have pe : Function.Periodic e P.T := fun t => by
    simpa only [e, i.h.geometry.interface_periodic] using i.h.periodic_p _ (hi t)
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have h13 := h12.trans h23
  have fields {B : DiplomPhysical.Pullback.FirstJet.Coeff}
      (cb : ContDiffOn ℝ 2 (full B) (box P.stateLo P.stateHi E (rightClosed P.x0)))
      (pb : PeriodicData B P.stateLo P.stateHi E P.T (rightClosed P.x0)) :=
    DiplomPhysical.Pullback.FirstMatch.interface_fields
      (DiplomPhysical.Pullback.state_interval_nondegenerate i.h) i.hE i.hx.continuous
      i.h.geometry.interface_periodic
      (DiplomPhysical.Pullback.SideJets.uniqueDiff_right i.h.geometry (i.hx.of_le h13))
      (fun p => by simp only [rightClosed, mem_ofPred_eq, i.h.geometry.interface_periodic])
      (S := fun t => Icc (P.x0 t) 1) (fun t => hi t)
      (fun t => uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 _ (hi t))
      (fun _ _ hz => hz) (cb.of_le h12) pb
  obtain ⟨av, au, axv, az⟩ := fields i.hAp i.pAp
  have fv := (fields i.hfp i.pfp).1
  have cq : DiplomPhysical.Pullback.FirstMatch.Field J P.T Q := by
    have h := Qcl_field i hq hq' hgap .plus p
    have h2 : layerDomain Side.plus = Ici (0:ℝ) := rfl
    rw [h2] at h
    simpa only [J, Q] using h
  have cΦ : DiplomPhysical.Pullback.FirstMatch.Field J P.T (fun x t => deriv (fun z => Q z t) x) := by
    have h := Qcl_plus_deriv_field i hq hq' hgap p
    simpa only [J, Q] using h
  have cu : DiplomPhysical.Pullback.FirstMatch.Field J P.T u := by
    refine ⟨?_, ?_⟩
    · have h1 : Continuous (fun z : ℝ × ℝ => e z.2) := ce.continuous.comp continuous_snd
      exact h1.continuousOn.add cq.cont
    · intro x hx t
      simp only [u, pe t, cq.per x hx t]
  have cv := DiplomPhysical.Pullback.RegularData.right_correction_trace_continuous i.h i.hE
    (i.hx.of_le h23) (i.hup.of_le h23) i.hAp i.hfp i.pAp i.pfp
  have pv := (DiplomPhysical.Pullback.RegularData.right_correction i.h i.hE (i.hx.of_le h23)
    (i.hup.of_le h23) i.hAp i.hfp i.pAp i.pfp).2.1
  have hn (t : ℝ) : P.Ap (e t) (P.x0 t) t 0 ≠ 0 := (i.h.sign_p _ (hi t)).ne
  have cA := DiplomPhysical.Pullback.FirstMatch.state_sample av cu ur
  have cAu := DiplomPhysical.Pullback.FirstMatch.state_sample au cu ur
  obtain ⟨M, hM, HM⟩ := DiplomPhysical.Pullback.InterfaceJets.phase_bound
    i.h.geometry.period_pos av.cont av.per
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cv, pv, ⟨M, hM, fun t x hx => HM _ (ur x hx t) t⟩⟩
  · have hgoal : DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Q
        = fun x t => P.Ap (u x t) (P.x0 t) t 0 := rfl
    rw [hgoal]; exact cA
  · have hgoal : DiplomPhysical.Pullback.FirstMatch.layerAx P.Ap (Icc P.stateLo P.stateHi) P.x0 φp Q
        = fun x t => derivWithin (fun z => P.Ap z (P.x0 t) t 0) (Icc P.stateLo P.stateHi) (u x t)
          * deriv (fun z => Q z t) x := rfl
    rw [hgoal]
    exact ⟨cAu.cont.mul cΦ.cont, fun x hx => (cAu.per x hx).mul (cΦ.per x hx)⟩
  · exact DiplomPhysical.Pullback.FirstMatch.source_field av fv au axv az ce.continuous pe er hn
      cv pv (i.hx.of_le h13).continuous_deriv_one
      (DiplomPhysical.Pullback.LayerForcing.period_deriv i.h.geometry.interface_periodic)
      cq cΦ ur
  · intro t x hx
    have hx' : 0 ≤ x := mem_Ici.mp hx
    have hd := Qcl_ode_plus' i hq hq' hgap (ξ := x) (t := t) (p := p) hx'
    have dz := (DiplomPhysical.Pullback.LayerSourceJet.coeff_jets (i.hAp.of_le h12) i.hE
      (ur x hx t) (S := Icc (P.x0 t) 1) (hi t) (fun _ hz => hz)).1
    have hderiv : deriv (fun z => Q z t) x
        = Diplom.FF (fun y => P.Ap y (P.x0 t) t 0) (traceP P φp t)
            (traceP P φp t + Q x t) := hd.deriv
    have du : HasDerivWithinAt (fun z => u z t) (deriv (fun z => Q z t) x) J x := by
      have h2 : HasDerivWithinAt (fun z => e t + Q z t)
          (Diplom.FF (fun y => P.Ap y (P.x0 t) t 0) (traceP P φp t)
            (traceP P φp t + Q x t)) J x :=
        hd.hasDerivWithinAt.const_add (e t)
      rw [← hderiv] at h2
      simpa only [u] using h2
    have hcomp := dz.comp x du (fun z hz => ur z hz t)
    have hgoal : (fun z => DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Q z t)
        = fun z => P.Ap (u z t) (P.x0 t) t 0 := rfl
    rw [hgoal]
    exact hcomp
  · have h1 : Continuous (fun t => P.fp (e t) (P.x0 t) t 0) :=
      fv.cont.comp_continuous (ce.continuous.prodMk continuous_id) (fun t => ⟨er t, trivial⟩)
    have h2 : Continuous (fun t => P.Ap (e t) (P.x0 t) t 0) :=
      av.cont.comp_continuous (ce.continuous.prodMk continuous_id) (fun t => ⟨er t, trivial⟩)
    have h3 : Continuous (fun t => -P.fp (e t) (P.x0 t) t 0 / P.Ap (e t) (P.x0 t) t 0) :=
      (h1.neg).div h2 hn
    unfold DiplomPhysical.Pullback.FirstMatch.traceS
      DiplomPhysical.Pullback.LayerSourceJet.slope
    exact h3
  · intro t
    unfold DiplomPhysical.Pullback.FirstMatch.traceS
      DiplomPhysical.Pullback.LayerSourceJet.slope
    simp only [i.h.geometry.interface_periodic, i.h.periodic_p _ (hi t)]
    exact congrArg₂ (fun n d : ℝ => -n/d)
      (i.pfp ((e t, P.x0 t, t),0) ⟨⟨er t, hi t⟩, le_rfl, i.hE.le⟩)
      (i.pAp ((e t, P.x0 t, t),0) ⟨⟨er t, hi t⟩, le_rfl, i.hE.le⟩)
theorem Qcl_plus_eq_Qp (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {ξ t : ℝ} (hξ : 0 ≤ ξ) :
    Qcl P φm φp q q' .plus ξ t (p₀ t) = Qp ξ t := by
  have hp : |p₀ t - p₀ t| < r := by simpa using hr0
  have h1 := Qcl_eq_Q0cand i hq hq' hgap hr (side := .plus) (ξ := ξ) (t := t) (p := p₀ t) hp
  exact h1.trans ((Q0cand_identify i qf ξ t).2 hξ)
theorem deriv_Qcl_plus_eq_Qp_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    deriv (fun y => Qcl P φm φp q q' .plus y t (p₀ t)) 0 = deriv (fun y => Qp y t) 0 := by
  have hp : |p₀ t - p₀ t| < r := by simpa using hr0
  have hpc : pclamp P φm φp q q' .plus t (p₀ t) = -p₀ t :=
    pclamp_eq_plus i (fun s => (hgap s).1) (fun s => (hgap s).2) hr hp
  have hb := Qloc_boundary i hq hq' hgap .plus t (p₀ t)
  have hamp0 : traceP P φp t + Qcl P φm φp q q' .plus 0 t (p₀ t) = p₀ t := by
    have hQ : Qcl P φm φp q q' .plus 0 t (p₀ t)
        = -(pclamp P φm φp q q' .plus t (p₀ t) - phiTrace P φm φp .plus t) := by
      have hb' : famQ0 (famCoeff P .plus t) (phiTrace P φm φp .plus t) (pmTrace P φm φp .plus t) 0
          (pclamp P φm φp q q' .plus t (p₀ t))
          = pclamp P φm φp q q' .plus t (p₀ t) - phiTrace P φm φp .plus t := hb
      simp only [Qcl, neg_zero]
      rw [hb']
    simp only [phiTrace, traceP] at hQ hpc ⊢
    linarith
  have h1 : HasDerivAt (fun y => Qp y t)
      (Diplom.FF (fun y => P.Ap y (P.x0 t) t 0) (φp (P.x0 t) t) (φp (P.x0 t) t + Qp 0 t)) 0 :=
    (qf.R t).first_integral 0 le_rfl
  have h2 := Qcl_ode_plus' i hq hq' hgap (ξ := 0) (t := t) (p := p₀ t) le_rfl
  rw [h1.deriv, h2.deriv]
  have hmatch : φp (P.x0 t) t + Qp 0 t = p₀ t := by
    have := (qf.R t).match_value
    linarith
  rw [hmatch, hamp0, traceP]
theorem deriv_Qcl_plus_eq_Qp (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q)
    (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {z t : ℝ} (hz : 0 ≤ z) :
    deriv (fun y => Qcl P φm φp q q' .plus y t (p₀ t)) z = deriv (fun y => Qp y t) z := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · have hev : (fun y => Qcl P φm φp q q' .plus y t (p₀ t)) =ᶠ[𝓝 z] (fun y => Qp y t) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlt)
        (fun y hy => Qcl_plus_eq_Qp i hq hq' hgap hr hr0 qf (le_of_lt hy))
    exact hev.deriv_eq
  · subst heq
    exact deriv_Qcl_plus_eq_Qp_zero i hq hq' hgap hr hr0 qf t
theorem HfamP_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E) (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) {r : ℝ}
    (hr : r ≤ min (q / 2) (q' / 2)) (hr0 : 0 < r)
    (qf : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) {ξ t : ℝ} (hξ : 0 ≤ ξ) :
    HfamP P φm φp q q' E (p₀ t) ξ t
      = DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp ξ t := by
  have hval := Qcl_plus_eq_Qp i hq hq' hgap hr hr0 qf (t := t) hξ
  have hderiv := deriv_Qcl_plus_eq_Qp i hq hq' hgap hr hr0 qf (t := t) hξ
  simp only [HfamP, DiplomPhysical.Pullback.FirstMatch.Hp,
    DiplomPhysical.Pullback.WeightedSource.profileSource, hval, hderiv]
end Rev128SecondOrderBarrier
