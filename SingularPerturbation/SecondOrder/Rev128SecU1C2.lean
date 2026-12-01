import SingularPerturbation.SecondOrder.Rev128SecU1C1

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.JointCTwo
open DiplomPhysical.Pullback.VariationTwo
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
section Congr
variable {α β₁ β₂ : ℝ → ℝ} {d : ℝ}
theorem variation_congr_Ioo (h : ∀ s, s ∈ Ioo (0 : ℝ) 1 → β₁ s = β₂ s) :
    variation α β₁ d 1 = variation α β₂ d 1 := by
  have hint : (∫ s in (0 : ℝ)..1, β₁ s / factor α s)
      = ∫ s in (0 : ℝ)..1, β₂ s / factor α s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (t := ({1} : Set ℝ)) ?_ (by simp)
    intro s hs
    rw [Set.mem_singleton_iff]
    by_contra h1
    exact hs (fun hsin => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hsin
      obtain ⟨h0, hle⟩ := Set.mem_Ioc.mpr hsin
      rw [h s ⟨h0, lt_of_le_of_ne hle h1⟩])
  show factor α 1 * (d + ∫ s in (0 : ℝ)..1, β₁ s / factor α s)
      = factor α 1 * (d + ∫ s in (0 : ℝ)..1, β₂ s / factor α s)
  rw [hint]
variable {a W h₁ h₂ : ℝ → ℝ → ℝ} {b t : ℝ} {x₀ : ℝ → ℝ}
theorem sol_congr_Ioo (h : ∀ s, s ∈ Ioo (0 : ℝ) 1 → h₁ s t = h₂ s t) :
    sol a W h₁ b x₀ 1 t = sol a W h₂ b x₀ 1 t := by
  have hv := variation_congr_Ioo (α := fun z => -(x₀ t - b) * W z t / a z t)
    (β₁ := fun z => (x₀ t - b) * h₁ z t / a z t) (β₂ := fun z => (x₀ t - b) * h₂ z t / a z t)
    (d := 0) (fun s hs => by rw [h s hs])
  simpa only [sol] using hv
end Congr
theorem sol_contDiffOn_two {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 2 x₀) :
    ContDiffOn ℝ 2 (Function.uncurry (sol a W h b x₀)) strip := by
  have ha1 : ContDiffOn ℝ 1 (Function.uncurry a) strip := ha.of_le (by norm_num)
  have hW1 : ContDiffOn ℝ 1 (Function.uncurry W) strip := hW.of_le (by norm_num)
  have hh1 : ContDiffOn ℝ 1 (Function.uncurry h) strip := hh.of_le (by norm_num)
  have hx1 : ContDiff ℝ 1 x₀ := hx0.of_le (by norm_num)
  have hcont : ContinuousOn (Function.uncurry (sol a W h b x₀)) strip :=
    sol_continuousOn_strip ha1.continuousOn hW1.continuousOn hh1.continuousOn hn hx1.continuous
  have hsol1 : ContDiffOn ℝ 1 (Function.uncurry (sol a W h b x₀)) strip :=
    sol_contDiffOn_one ha1 hW1 hh1 hn hx1
  have hslope : ContDiffOn ℝ ((1 : ℕ) : ℕ∞ω)
      (Function.uncurry (solSlope a W h b x₀)) strip :=
    solSlope_contDiffOn_one ha1 hW1 hh1 hn hx1 hsol1
  have hdrift : ContDiffOn ℝ ((1 : ℕ) : ℕ∞ω)
      (Function.uncurry (varDrift (solA a W b x₀) (solB a h b x₀) 0)) strip :=
    varDrift_contDiffOn_one _ _ 0 (solA_contDiffOn_two ha hW hn hx0)
      (solB_contDiffOn_two ha hh hn hx0)
  have hs : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t,
      HasDerivAt (fun z => sol a W h b x₀ z t) (solSlope a W h b x₀ s t) s := by
    intro s hs' t
    exact (sol_sDeriv_within ha1 hW1 hh1 hn s (Ioo_subset_Icc_self hs') t).hasDerivAt
      (Icc_mem_nhds hs'.1 hs'.2)
  have ht : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t,
      HasDerivAt (fun r => sol a W h b x₀ s r)
        (varDrift (solA a W b x₀) (solB a h b x₀) 0 s t) t :=
    fun s hs' t => sol_hasDerivAt_time ha1 hW1 hh1 hn hx1 hs'
  have key := strip_step 1 hcont hslope hdrift hs ht
  have h2 : ((1 : ℕ) : ℕ∞ω) + 1 = 2 := by norm_num
  rwa [h2] at key
theorem physical_diag_contDiff_two {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 2 x₀) (hne : ∀ t, x₀ t - b ≠ 0) :
    ContDiff ℝ 2 (fun t => physical a W h b x₀ (x₀ t) t) := by
  have hsol := sol_contDiffOn_two (b := b) ha hW hh hn hx0
  have hcurve : ContDiffOn ℝ 2 (fun t : ℝ => ((1 : ℝ), t)) univ :=
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 (fun t : ℝ => ((1 : ℝ), t))).contDiffOn
  have hmap : MapsTo (fun t : ℝ => ((1 : ℝ), t)) univ strip := by
    intro t _
    exact ⟨⟨zero_le_one, le_rfl⟩, mem_univ t⟩
  have hcomp := hsol.comp hcurve hmap
  have hcc : ContDiff ℝ 2 (fun t => sol a W h b x₀ 1 t) := by
    have := contDiffOn_univ.mp hcomp
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
  have hfun : (fun t => physical a W h b x₀ (x₀ t) t) = fun t => sol a W h b x₀ 1 t := by
    funext t
    simp only [physical]
    rw [div_self (hne t)]
  rw [hfun]
  exact hcc
theorem Vm_eq_sol (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    Vm P E φm t
      = sol (u1A P φm φp E .minus) (u1W P φm φp E .minus) (u1H P φm φp E .minus)
          (outerEndpoint .minus) P.x0 1 t := by
  have hne : P.x0 t - outerEndpoint .minus ≠ 0 := by
    have h := (i.toInputs.h.geometry.interface_inside t).1
    show P.x0 t - (-1) ≠ 0
    linarith
  have h1 : Vm P E φm t
      = sol (u1A P φm φp E .minus) (u1W P φm φp E .minus)
          (fun s r => source P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0))
            (leftClosed P.x0) (Function.uncurry φm)
            (coordinate (outerEndpoint .minus) P.x0 s r, r))
          (outerEndpoint .minus) P.x0 1 t := by
    have hne' : P.x0 t - (-1) ≠ 0 := hne
    have ha : (fun s r => weightA P.Am (Function.uncurry φm)
        (coordinate (-1) P.x0 s r, r)) = u1A P φm φp E .minus := by
      funext s r
      rfl
    have hWa : (fun s r => weightW P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0))
        (leftClosed P.x0) (Function.uncurry φm)
        (coordinate (-1) P.x0 s r, r)) = u1W P φm φp E .minus := by
      funext s r
      rfl
    simp only [Vm, traceV, correction, physical, outerEndpoint]
    rw [div_self hne', ha, hWa]
  rw [h1]
  exact sol_congr_Ioo (a := u1A P φm φp E .minus) (W := u1W P φm φp E .minus)
    (fun s hs => (corrHC2_eq_corrH (φp := φp) (E := E) i hs).symm)
theorem Vp_eq_sol (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    Vp P E φp t
      = sol (u1A P φm φp E .plus) (u1W P φm φp E .plus) (u1H P φm φp E .plus)
          (outerEndpoint .plus) P.x0 1 t := by
  have hne : P.x0 t - outerEndpoint .plus ≠ 0 := by
    have h := (i.toInputs.h.geometry.interface_inside t).2
    show P.x0 t - 1 ≠ 0
    linarith
  have h1 : Vp P E φp t
      = sol (u1A P φm φp E .plus) (u1W P φm φp E .plus)
          (fun s r => source P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0))
            (rightClosed P.x0) (Function.uncurry φp)
            (coordinate (outerEndpoint .plus) P.x0 s r, r))
          (outerEndpoint .plus) P.x0 1 t := by
    have hne' : P.x0 t - 1 ≠ 0 := hne
    have ha : (fun s r => weightA P.Ap (Function.uncurry φp)
        (coordinate 1 P.x0 s r, r)) = u1A P φm φp E .plus := by
      funext s r
      rfl
    have hWa : (fun s r => weightW P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0))
        (rightClosed P.x0) (Function.uncurry φp)
        (coordinate 1 P.x0 s r, r)) = u1W P φm φp E .plus := by
      funext s r
      rfl
    simp only [Vp, traceV, correction, physical, outerEndpoint]
    rw [div_self hne', ha, hWa]
  rw [h1]
  exact sol_congr_Ioo (a := u1A P φm φp E .plus) (W := u1W P φm φp E .plus)
    (fun s hs => (corrHC2_eq_corrHp (φm := φm) (E := E) i hs).symm)
theorem Vm_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 2 (fun t => Vm P E φm t) := by
  have hcc : ContDiff ℝ 2
      (fun t => sol (u1A P φm φp E .minus) (u1W P φm φp E .minus)
        (u1H P φm φp E .minus) (outerEndpoint .minus) P.x0 1 t) := by
    have hsol := sol_contDiffOn_two (a := u1A P φm φp E .minus) (W := u1W P φm φp E .minus)
      (h := u1H P φm φp E .minus) (b := outerEndpoint .minus) (x₀ := P.x0)
      (u1A_contDiffOn_two i .minus) (u1W_contDiffOn_two i .minus) (u1H_contDiffOn_two i .minus)
      (u1A_ne i .minus) (i.toInputs.hx.of_le (by norm_num))
    have hcurve : ContDiffOn ℝ 2 (fun t : ℝ => ((1 : ℝ), t)) univ :=
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 (fun t : ℝ => ((1 : ℝ), t))).contDiffOn
    have hmap : MapsTo (fun t : ℝ => ((1 : ℝ), t)) univ strip := by
      intro t _
      exact ⟨⟨zero_le_one, le_rfl⟩, mem_univ t⟩
    have hcomp := hsol.comp hcurve hmap
    have := contDiffOn_univ.mp hcomp
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
  have hfun : (fun t => Vm P E φm t)
      = fun t => sol (u1A P φm φp E .minus) (u1W P φm φp E .minus)
          (u1H P φm φp E .minus) (outerEndpoint .minus) P.x0 1 t := by
    funext x
    exact Vm_eq_sol i x
  rw [hfun]
  exact hcc
theorem Vp_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 2 (fun t => Vp P E φp t) := by
  have hcc : ContDiff ℝ 2
      (fun t => sol (u1A P φm φp E .plus) (u1W P φm φp E .plus)
        (u1H P φm φp E .plus) (outerEndpoint .plus) P.x0 1 t) := by
    have hsol := sol_contDiffOn_two (a := u1A P φm φp E .plus) (W := u1W P φm φp E .plus)
      (h := u1H P φm φp E .plus) (b := outerEndpoint .plus) (x₀ := P.x0)
      (u1A_contDiffOn_two i .plus) (u1W_contDiffOn_two i .plus) (u1H_contDiffOn_two i .plus)
      (u1A_ne i .plus) (i.toInputs.hx.of_le (by norm_num))
    have hcurve : ContDiffOn ℝ 2 (fun t : ℝ => ((1 : ℝ), t)) univ :=
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 (fun t : ℝ => ((1 : ℝ), t))).contDiffOn
    have hmap : MapsTo (fun t : ℝ => ((1 : ℝ), t)) univ strip := by
      intro t _
      exact ⟨⟨zero_le_one, le_rfl⟩, mem_univ t⟩
    have hcomp := hsol.comp hcurve hmap
    have := contDiffOn_univ.mp hcomp
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
  have hfun : (fun t => Vp P E φp t)
      = fun t => sol (u1A P φm φp E .plus) (u1W P φm φp E .plus)
          (u1H P φm φp E .plus) (outerEndpoint .plus) P.x0 1 t := by
    funext x
    exact Vp_eq_sol i x
  rw [hfun]
  exact hcc
end Rev128SecondOrderBarrier
