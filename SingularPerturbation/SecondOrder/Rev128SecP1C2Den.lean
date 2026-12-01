import SingularPerturbation.SecondOrder.Rev128SecP1C2Reduce

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
theorem p0_mem_Ioo (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    p₀ t ∈ Ioo P.stateLo P.stateHi := by
  have ht := i.tr.in_interval t
  have h1 : P.stateLo ≤ φm (P.x0 t) t := (rangeM i t).1
  have h2 : φp (P.x0 t) t ≤ P.stateHi := (rangeP i t).2
  exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
theorem sideA_slice_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) :
    ContinuousOn (fun s => sideA P side s (P.x0 t) t 0) (Icc P.stateLo P.stateHi) := by
  have hc : ContinuousOn (fun s : ℝ => (⟨(s, (P.x0 t, t)), (0 : ℝ)⟩ : (ℝ × (ℝ × ℝ)) × ℝ))
      (Icc P.stateLo P.stateHi) := by fun_prop
  cases side
  · have hmaps : MapsTo (fun s : ℝ => (⟨(s, (P.x0 t, t)), (0 : ℝ)⟩ : (ℝ × (ℝ × ℝ)) × ℝ))
        (Icc P.stateLo P.stateHi) (Kminus P E) := by
      intro s hs
      exact ⟨⟨hs, interface_mem_left i t⟩, ⟨le_rfl, i.hE.le⟩⟩
    have h := (i.hAm4.continuousOn).comp hc hmaps
    simpa only [Function.comp_def, full, sideA] using h
  · have hmaps : MapsTo (fun s : ℝ => (⟨(s, (P.x0 t, t)), (0 : ℝ)⟩ : (ℝ × (ℝ × ℝ)) × ℝ))
        (Icc P.stateLo P.stateHi) (Kplus P E) := by
      intro s hs
      exact ⟨⟨hs, interface_mem_right i t⟩, ⟨le_rfl, i.hE.le⟩⟩
    have h := (i.hAp4.continuousOn).comp hc hmaps
    simpa only [Function.comp_def, full, sideA] using h
theorem sideA_integral_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) :
    HasDerivAt (fun y => ∫ s in (outer φm φp side (P.x0 t) t)..y,
        sideA P side s (P.x0 t) t 0)
      (sideA P side (p₀ t) (P.x0 t) t 0) (p₀ t) := by
  have hcont := sideA_slice_continuousOn (p₀ := p₀) i side t
  have hmem := p0_mem_Ioo (p₀ := p₀) i t
  have hφ : outer φm φp side (P.x0 t) t ∈ Icc P.stateLo P.stateHi := by
    cases side
    · exact rangeM i t
    · exact rangeP i t

  have hint : IntervalIntegrable (fun s => sideA P side s (P.x0 t) t 0) volume
      (outer φm φp side (P.x0 t) t) (p₀ t) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hcont.mono ?_
    intro x hx
    rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans hφ.1 h1, le_trans h2 hmem.2.le⟩
    · exact ⟨le_trans hmem.1.le h1, le_trans h2 hφ.2⟩
  have hcts : ContinuousAt (fun s => sideA P side s (P.x0 t) t 0) (p₀ t) :=
    hcont.continuousAt (Icc_mem_nhds hmem.1 hmem.2)
  have hmeas : StronglyMeasurableAtFilter (fun s => sideA P side s (P.x0 t) t 0) (𝓝 (p₀ t)) :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun x hx => hcont.continuousAt (Icc_mem_nhds hx.1 hx.2)) (p₀ t) hmem
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcts
theorem deriv_H0_at_p0 (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    deriv (fun p => Diplom.H0 P.Am P.Ap P.x0 φm φp t p) (p₀ t)
      = P.Ap (p₀ t) (P.x0 t) t 0 - P.Am (p₀ t) (P.x0 t) t 0 := by
  have hp := sideA_integral_hasDerivAt (p₀ := p₀) i .plus t
  have hm := sideA_integral_hasDerivAt (p₀ := p₀) i .minus t
  have h : HasDerivAt (fun p => Diplom.H0 P.Am P.Ap P.x0 φm φp t p)
      (P.Ap (p₀ t) (P.x0 t) t 0 - P.Am (p₀ t) (P.x0 t) t 0) (p₀ t) := by
    simp only [Diplom.H0]
    exact hp.sub hm
  exact h.deriv
theorem levelDen_eq_deriv_H0 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    levelDen P φm φp Qm Qp t
      = deriv (fun p => Diplom.H0 P.Am P.Ap P.x0 φm φp t p) (p₀ t) := by
  have hAp : layerA P.Ap P.x0 φp Qp 0 t = P.Ap (p₀ t) (P.x0 t) t 0 := by
    simp only [layerA, Qp_zero_eq i q t]
    congr 1
    ring
  have hAm : layerA P.Am P.x0 φm Qm 0 t = P.Am (p₀ t) (P.x0 t) t 0 := by
    simp only [layerA, Qm_zero_eq i q t]
    congr 1
    ring
  rw [deriv_H0_at_p0 (p₀ := p₀) i t]
  simp only [levelDen, hAp, hAm]
theorem levelDen_ne_zero (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    levelDen P φm φp Qm Qp t ≠ 0 := by
  rw [levelDen_eq_deriv_H0 (p₀ := p₀) i q t]
  exact ne_of_lt (i.tr.deriv_neg t)
theorem p1_c2_of_massC2 (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp)
    (hmm : ContDiff ℝ 2 (fun t => massM (Hm P E φm Qm) t))
    (hmp : ContDiff ℝ 2 (fun t => massP (Hp P E φp Qp) t)) :
    ContDiff ℝ 2 (p1 P φm φp Qm Qp E) :=
  p1_c2_of_masses (p₀ := p₀) i q hmm hmp (fun t => levelDen_ne_zero (p₀ := p₀) i q t)
end Rev128SecondOrderBarrier
