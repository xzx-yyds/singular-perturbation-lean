import SingularPerturbation.SecondOrder.Rev128SecFamSide
import SingularPerturbation.SecondOrder.Rev128SecParamIntegralWithin

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem sideCoeff_contDiffOn_closed (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ => sideCoeff P side p.2 p.1)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hγ : ContDiff ℝ 3 (fun p : ℝ × ℝ => (⟨(p.1, (P.x0 p.2, p.2)), (0:ℝ)⟩ : BoxPoint)) := by
    have hx : ContDiff ℝ 3 (fun p : ℝ × ℝ => P.x0 p.2) := i.hx.comp contDiff_snd
    fun_prop
  have hmapsM : MapsTo (fun p : ℝ × ℝ => (⟨(p.1, (P.x0 p.2, p.2)), (0:ℝ)⟩ : BoxPoint))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (Kminus P E) := by
    rintro ⟨u, t⟩ ⟨hu, -⟩
    exact ⟨⟨hu, interface_mem_left i t⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hmapsP : MapsTo (fun p : ℝ × ℝ => (⟨(p.1, (P.x0 p.2, p.2)), (0:ℝ)⟩ : BoxPoint))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (Kplus P E) := by
    rintro ⟨u, t⟩ ⟨hu, -⟩
    exact ⟨⟨hu, interface_mem_right i t⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hcongr : ∀ p ∈ Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ),
      sideCoeff P side p.2 p.1 =
        full (sideA P side) (⟨(p.1, (P.x0 p.2, p.2)), (0:ℝ)⟩ : BoxPoint) := by
    rintro ⟨u, t⟩ ⟨hu, -⟩
    have hcl := clampState_eq P hu
    cases side <;>
      simp [sideCoeff, sideSlice, full, sideA, hcl]
  cases side
  · exact ((i.hAm4.of_le (by norm_num : ((3 : ℕ) : ℕ∞ω) ≤ 4)).comp hγ.contDiffOn hmapsM).congr
      (fun p hp => hcongr p hp)
  · exact ((i.hAp4.of_le (by norm_num : ((3 : ℕ) : ℕ∞ω) ≤ 4)).comp hγ.contDiffOn hmapsP).congr
      (fun p hp => hcongr p hp)
theorem sideCoeff_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {s₀ t₀ : ℝ} (hs : s₀ ∈ Ioo P.stateLo P.stateHi) :
    ContDiffAt ℝ 3 (fun z : ℝ × ℝ => sideCoeff P side z.2 z.1) (s₀, t₀) :=
  (sideCoeff_contDiffOn_closed i side).contDiffAt (by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds hs.1 hs.2) univ_mem)
theorem sideCoeff_contDiffAt_param (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u₀ t₀ s₀ : ℝ} (hu : u₀ ∈ Ioo P.stateLo P.stateHi) :
    ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) => sideCoeff P side p.2.2 p.1) (u₀, (s₀, t₀)) := by
  have h1 : ContDiffAt ℝ 3 (fun z : ℝ × ℝ => sideCoeff P side z.2 z.1) (u₀, t₀) :=
    sideCoeff_contDiffAt i side hu
  have h2 : ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.2)) (u₀, (s₀, t₀)) := by
    fun_prop
  exact h1.comp (u₀, (s₀, t₀)) h2
theorem outer_trace_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (fun t => outer φm φp side (P.x0 t) t) := by
  cases side
  · exact DiplomPhysical.Pullback.JointCThree.left_trace_c3 i.h i.hx i.sAm i.sfm i.hum
  · exact DiplomPhysical.Pullback.JointCThree.right_trace_c3 i.h i.hx i.sAp i.sfp i.hup
theorem stateLo_lt_stateHi (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    P.stateLo < P.stateHi := by
  have hφ := rangeM i 0
  have hpm := rangeP i 0
  have hlt := (famCoreM i 0).lt
  linarith [hφ.1, hφ.2, hpm.1, hpm.2, hlt]
noncomputable def anchor (P : EquationData) : ℝ := (P.stateLo + P.stateHi) / 2
theorem anchor_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    anchor P ∈ Ioo P.stateLo P.stateHi := by
  have h := stateLo_lt_stateHi i
  exact ⟨by unfold anchor; linarith, by unfold anchor; linarith⟩
theorem phiPartA_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {s₀ t₀ : ℝ} (hs : s₀ ∈ Ioo P.stateLo P.stateHi) :
    ContDiffAt ℝ 3 (fun z : ℝ × ℝ => ∫ v in (anchor P)..z.1, sideCoeff P side z.2 v)
      (s₀, t₀) := by
  have hc := anchor_mem i
  refine contDiffAt_intervalIntegral (n := 3) (X := ℝ × ℝ) (g := fun v z => sideCoeff P side z.2 v)
    (a := fun _ => anchor P) (b := fun z : ℝ × ℝ => z.1) (x₀ := (s₀, t₀)) ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · rintro v hv
    have hv' : v ∈ Ioo P.stateLo P.stateHi := by
      rw [mem_uIcc] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hs.2⟩
      · exact ⟨lt_of_lt_of_le hs.1 h1, lt_of_le_of_lt h2 hc.2⟩
    exact sideCoeff_contDiffAt_param i side hv'
noncomputable def phiSub (P : EquationData) (φm φp : Field) (side : Side) : ℝ → ℝ → ℝ :=
  fun r t => sideCoeff P side t (anchor P + (outer φm φp side (P.x0 t) t - anchor P) * r)
theorem phiSub_arg_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    anchor P + (outer φm φp side (P.x0 t) t - anchor P) * r ∈ Icc P.stateLo P.stateHi := by
  have hc := anchor_mem i
  have hφ : outer φm φp side (P.x0 t) t ∈ Icc P.stateLo P.stateHi := by
    cases side
    · exact rangeM i t
    · exact rangeP i t
  have hr0 : (0:ℝ) ≤ r := hr.1
  have hr1 : r ≤ 1 := hr.2
  have hc1 : P.stateLo < anchor P := hc.1
  have hc2 : anchor P < P.stateHi := hc.2
  have hφ1 : P.stateLo ≤ outer φm φp side (P.x0 t) t := hφ.1
  have hφ2 : outer φm φp side (P.x0 t) t ≤ P.stateHi := hφ.2
  constructor
  · have hA : (0:ℝ) ≤ (1 - r) * (anchor P - P.stateLo) := by
      apply mul_nonneg <;> linarith
    have hB : (0:ℝ) ≤ r * (outer φm φp side (P.x0 t) t - P.stateLo) := by
      apply mul_nonneg <;> linarith
    nlinarith [hA, hB]
  · have hA : (0:ℝ) ≤ (1 - r) * (P.stateHi - anchor P) := by
      apply mul_nonneg <;> linarith
    have hB : (0:ℝ) ≤ r * (P.stateHi - outer φm φp side (P.x0 t) t) := by
      apply mul_nonneg <;> linarith
    nlinarith [hA, hB]
theorem phiSub_contDiffWithinAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t₀ : ℝ} :
    ∀ r ∈ Icc (0:ℝ) 1,
      ContDiffWithinAt ℝ 3 (fun p : ℝ × ℝ => phiSub P φm φp side p.1 p.2) (unitStrip ℝ) (r, t₀) := by
  intro r hr
  have hφ := outer_trace_contDiff i side
  have hmap : ContDiffAt ℝ 3 (fun p : ℝ × ℝ =>
      (anchor P + (outer φm φp side (P.x0 p.2) p.2 - anchor P) * p.1, p.2)) (r, t₀) := by
    have hφp : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => outer φm φp side (P.x0 p.2) p.2) (r, t₀) :=
      hφ.contDiffAt.comp (r, t₀) contDiffAt_snd
    have h1 : ContDiffAt ℝ 3 (fun p : ℝ × ℝ =>
        anchor P + (outer φm φp side (P.x0 p.2) p.2 - anchor P) * p.1) (r, t₀) :=
      contDiffAt_const.add ((hφp.sub contDiffAt_const).mul contDiffAt_fst)
    exact h1.prodMk contDiffAt_snd
  have hmaps : MapsTo (fun p : ℝ × ℝ =>
      (anchor P + (outer φm φp side (P.x0 p.2) p.2 - anchor P) * p.1, p.2))
      (unitStrip ℝ) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
    rintro ⟨r', t'⟩ hr'
    rw [mem_unitStrip] at hr'
    exact ⟨phiSub_arg_mem i side hr', mem_univ t'⟩
  have htarget : ContDiffWithinAt ℝ 3 (fun q : ℝ × ℝ => sideCoeff P side q.2 q.1)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ))
      ((anchor P + (outer φm φp side (P.x0 t₀) t₀ - anchor P) * r, t₀)) :=
    (sideCoeff_contDiffOn_closed i side).contDiffWithinAt
      (hmaps (show (r, t₀) ∈ unitStrip ℝ from mem_unitStrip.mpr hr))
  exact htarget.comp (r, t₀) hmap.contDiffWithinAt hmaps
theorem phiPartB_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (fun t => ∫ v in (anchor P)..(outer φm φp side (P.x0 t) t),
      sideCoeff P side t v) := by
  have hφ := outer_trace_contDiff i side
  have hsub : ContDiff ℝ 3 (fun t => ∫ r in (0:ℝ)..1, phiSub P φm φp side r t) := by
    refine contDiff_iff_contDiffAt.mpr fun t₀ => ?_
    exact contDiffAt_unitIntegral_within (n := 3) (X := ℝ) (x₀ := t₀)
      (g := phiSub P φm φp side) (phiSub_contDiffWithinAt i side)
  have hEq : (fun t => ∫ v in (anchor P)..(outer φm φp side (P.x0 t) t),
        sideCoeff P side t v)
      = fun t => (outer φm φp side (P.x0 t) t - anchor P) *
          ∫ r in (0:ℝ)..1, phiSub P φm φp side r t := by
    funext t
    have h := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1)
      (f := fun v => sideCoeff P side t v)
      (c := outer φm φp side (P.x0 t) t - anchor P) (d := anchor P)
    simp only [phiSub, smul_eq_mul] at h ⊢
    rw [show anchor P + (outer φm φp side (P.x0 t) t - anchor P) * 0 = anchor P by ring,
      show anchor P + (outer φm φp side (P.x0 t) t - anchor P) * 1
        = outer φm φp side (P.x0 t) t by ring] at h
    exact h.symm
  rw [hEq]
  exact (hφ.sub contDiff_const).mul hsub
theorem phi_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {s₀ t₀ : ℝ} (hs : s₀ ∈ Ioo P.stateLo P.stateHi) :
    ContDiffAt ℝ 3 (fun z : ℝ × ℝ =>
      ∫ v in (outer φm φp side (P.x0 z.2) z.2)..z.1, sideCoeff P side z.2 v) (s₀, t₀) := by
  have hA : ContDiffAt ℝ 3 (fun z : ℝ × ℝ =>
      ∫ v in (anchor P)..z.1, sideCoeff P side z.2 v) (s₀, t₀) :=
    phiPartA_contDiffAt (t₀ := t₀) i side hs
  have hB : ContDiffAt ℝ 3 (fun t => ∫ v in (anchor P)..(outer φm φp side (P.x0 t) t),
      sideCoeff P side t v) t₀ := (phiPartB_contDiff i side).contDiffAt
  have hEq : (fun z : ℝ × ℝ =>
        ∫ v in (outer φm φp side (P.x0 z.2) z.2)..z.1, sideCoeff P side z.2 v)
      = fun z : ℝ × ℝ => (∫ v in (anchor P)..z.1, sideCoeff P side z.2 v)
          - ∫ v in (anchor P)..(outer φm φp side (P.x0 z.2) z.2), sideCoeff P side z.2 v := by
    funext z
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((sideCoeff_continuous i side z.2).intervalIntegrable (μ := volume) (anchor P)
        (outer φm φp side (P.x0 z.2) z.2))
      ((sideCoeff_continuous i side z.2).intervalIntegrable (μ := volume)
        (outer φm φp side (P.x0 z.2) z.2) z.1)
    linarith [h1]
  rw [hEq]
  exact hA.sub (hB.comp (s₀, t₀) contDiffAt_snd)
theorem invPhi_contDiffAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {v₀ t₀ : ℝ} (hs : v₀ ∈ Ioo P.stateLo P.stateHi)
    (hne : (∫ u in (outer φm φp side (P.x0 t₀) t₀)..v₀, sideCoeff P side t₀ u) ≠ 0) :
    ContDiffAt ℝ 3 (fun z : ℝ × ℝ =>
      (∫ u in (outer φm φp side (P.x0 z.2) z.2)..z.1, sideCoeff P side z.2 u)⁻¹) (v₀, t₀) :=
  (phi_contDiffAt i side hs).inv hne
end Rev128SecondOrderBarrier
