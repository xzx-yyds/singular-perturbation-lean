import SingularPerturbation.SecondOrder.Rev128SecQ2LayerJets

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem slice_set_eq_sideInterval {side : Side} (t : ℝ) :
    {y : ℝ | (y, t) ∈ sideDomain P side} = sideInterval P side t := by
  cases side <;> rfl
theorem slice_contDiffOn {F : ℝ → ℝ → ℝ} {side : Side} {t : ℝ} {n : ℕ}
    (hF : ContDiffOn ℝ n (Function.uncurry F) (sideDomain P side)) :
    ContDiffOn ℝ n (fun y => F y t) (sideInterval P side t) := by
  have hc : ContDiffOn ℝ n (fun y : ℝ => (y, t)) (sideInterval P side t) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hmap : MapsTo (fun y : ℝ => (y, t)) (sideInterval P side t) (sideDomain P side) := by
    intro y hy
    have hmem : y ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hy
    exact hmem
  have h := hF.comp hc hmap
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
theorem param_xi_chain {F : ℝ → ℝ → ℝ} {side : Side} {K : Set ℝ} {s ξ t : ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (sideDomain P side))
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hξK : ξ ∈ K) (hKmem : K ∈ 𝓝[layerDomain side] ξ) :
    HasDerivWithinAt (fun z => F (P.x0 t + s * z) t)
      (s * derivWithin (fun y => F y t) (sideInterval P side t) (P.x0 t + s * ξ))
      (layerDomain side) ξ := by

  have hcurve : HasDerivWithinAt (fun z : ℝ => P.x0 t + s * z) s K ξ := by
    have h1 : HasDerivAt (fun z : ℝ => P.x0 t + s * z) s ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul s).const_add (P.x0 t)
    exact h1.hasDerivWithinAt

  have hsliceC : ContDiffOn ℝ 1 (fun y => F y t) (sideInterval P side t) :=
    slice_contDiffOn (P := P) (side := side) (t := t) hF
  have himg : P.x0 t + s * ξ ∈ sideInterval P side t := by
    have := hK ξ hξK
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact this
  have hslice : HasDerivWithinAt (fun y => F y t)
      (derivWithin (fun y => F y t) (sideInterval P side t) (P.x0 t + s * ξ))
      (sideInterval P side t) (P.x0 t + s * ξ) :=
    ((hsliceC.differentiableOn (by norm_num)) _ himg).hasDerivWithinAt

  have hmap : MapsTo (fun z : ℝ => P.x0 t + s * z) K (sideInterval P side t) := by
    intro z hz
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hK z hz
  have hcomp : HasDerivWithinAt (fun z => F (P.x0 t + s * z) t)
      (s * derivWithin (fun y => F y t) (sideInterval P side t) (P.x0 t + s * ξ)) K ξ := by
    have hF' := HasFDerivWithinAt.comp_hasDerivWithinAt
      (l := fun y : ℝ => F y t)
      (l' := ContinuousLinearMap.toSpanSingleton ℝ
        (derivWithin (fun y => F y t) (sideInterval P side t) (P.x0 t + s * ξ)))
      (f := fun z : ℝ => P.x0 t + s * z) (f' := s) (s := K) (t := sideInterval P side t) (x := ξ)
      hslice.hasFDerivWithinAt hcurve hmap
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      using hF'
  exact HasDerivWithinAt.mono_of_mem_nhdsWithin hcomp hKmem
theorem outer_xi_chain {side : Side} {K : Set ℝ} {s ξ t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hξK : ξ ∈ K) (hKmem : K ∈ 𝓝[layerDomain side] ξ) :
    HasDerivWithinAt (fun z => outer φm φp side (P.x0 t + s * z) t)
      (s * derivWithin (fun y => outer φm φp side y t) (sideInterval P side t) (P.x0 t + s * ξ))
      (layerDomain side) ξ :=
  param_xi_chain (P := P) (side := side) (F := outer φm φp side)
    ((outer_contDiffOn_three i side).of_le (by norm_num)) hK hξK hKmem
end Rev128SecondOrderBarrier
