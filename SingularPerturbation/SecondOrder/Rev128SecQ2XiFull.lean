import SingularPerturbation.SecondOrder.Rev128SecQ2ChartLift

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem regPoly_xi_hasDeriv {side : Side} {D : Pieces} {K : Set ℝ} {s ξ t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hξK : ξ ∈ K) (hKmem : K ∈ 𝓝[layerDomain side] ξ) :
    HasDerivWithinAt (fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t)
      (s * (derivWithin (fun y => outer φm φp side y t) (sideInterval P side t) (P.x0 t + s * ξ)
        + s * derivWithin (fun y => regular1 P φm φp E side y t) (sideInterval P side t)
            (P.x0 t + s * ξ)
        + s ^ 2 * derivWithin (fun y => D.outer2 side y t) (sideInterval P side t)
            (P.x0 t + s * ξ))) (layerDomain side) ξ := by

  set dφ := derivWithin (fun y => outer φm φp side y t) (sideInterval P side t) (P.x0 t + s * ξ)
    with hdφ
  set d1 := derivWithin (fun y => regular1 P φm φp E side y t) (sideInterval P side t)
    (P.x0 t + s * ξ) with hd1
  set d2 := derivWithin (fun y => D.outer2 side y t) (sideInterval P side t) (P.x0 t + s * ξ)
    with hd2
  have hφ : HasDerivWithinAt (fun z => outer φm φp side (P.x0 t + s * z) t) (s * dφ)
      (layerDomain side) ξ :=
    outer_xi_chain (P := P) (side := side) (K := K) i hK hξK hKmem
  have hv1 : HasDerivWithinAt (fun z => regular1 P φm φp E side (P.x0 t + s * z) t) (s * d1)
      (layerDomain side) ξ :=
    regular1_xi_chain (P := P) (side := side) (K := K) i hK hξK hKmem
  have hv2 : HasDerivWithinAt (fun z => D.outer2 side (P.x0 t + s * z) t) (s * d2)
      (layerDomain side) ξ :=
    param_xi_chain (P := P) (side := side) (F := D.outer2 side) (K := K) hO hK hξK hKmem
  have hsum : HasDerivWithinAt
      (fun z => outer φm φp side (P.x0 t + s * z) t
        + s * regular1 P φm φp E side (P.x0 t + s * z) t
        + s ^ 2 * D.outer2 side (P.x0 t + s * z) t)
      (s * dφ + s * (s * d1) + s ^ 2 * (s * d2)) (layerDomain side) ξ :=
    (hφ.add (hv1.const_mul s)).add (hv2.const_mul (s ^ 2))
  have hval : s * dφ + s * (s * d1) + s ^ 2 * (s * d2) = s * (dφ + s * d1 + s ^ 2 * d2) := by ring
  rw [hval] at hsum
  have hfun : (fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t)
      = fun z => outer φm φp side (P.x0 t + s * z) t
          + s * regular1 P φm φp E side (P.x0 t + s * z) t
          + s ^ 2 * D.outer2 side (P.x0 t + s * z) t := by
    funext z
    simp only [regPoly]
  rw [hfun]
  exact hsum
theorem regPoly_xi_chain {side : Side} {D : Pieces} {K : Set ℝ} {s ξ t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hξJ : ξ ∈ layerDomain side)
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hξK : ξ ∈ K) (hKmem : K ∈ 𝓝[layerDomain side] ξ) :
    derivWithin (fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t) (layerDomain side) ξ
      = s * (derivWithin (fun y => outer φm φp side y t) (sideInterval P side t) (P.x0 t + s * ξ)
        + s * derivWithin (fun y => regular1 P φm φp E side y t) (sideInterval P side t)
            (P.x0 t + s * ξ)
        + s ^ 2 * derivWithin (fun y => D.outer2 side y t) (sideInterval P side t)
            (P.x0 t + s * ξ)) :=
  (regPoly_xi_hasDeriv (P := P) (side := side) (D := D) (K := K) i hO hK hξK hKmem).derivWithin
    (layerDomain_uniqueDiff side hξJ)
theorem centerBase_xi_full {side : Side} {D : Pieces} {K : Set ℝ} {s ξ t p r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1 : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hξJ : ξ ∈ layerDomain side)
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hξK : ξ ∈ K) (hKmem : K ∈ 𝓝[layerDomain side] ξ) (hp : |p - p₀ t| < r) :
    derivWithin (fun z => centerBase P φm φp E D side s z t p) (layerDomain side) ξ
      = familyXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXi (layerDomain side) (D.Q1 side) ξ t p
        + s * (derivWithin (fun y => outer φm φp side y t) (sideInterval P side t) (P.x0 t + s * ξ)
          + s * derivWithin (fun y => regular1 P φm φp E side y t) (sideInterval P side t)
              (P.x0 t + s * ξ)
          + s ^ 2 * derivWithin (fun y => D.outer2 side y t) (sideInterval P side t)
              (P.x0 t + s * ξ)) := by
  have hreg := regPoly_xi_hasDeriv (P := P) (side := side) (D := D) (K := K) i hO hK hξK hKmem
  have hregJ : HasDerivWithinAt (fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t)
      (derivWithin (fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t) (layerDomain side) ξ)
      (layerDomain side) ξ :=
    hreg.differentiableWithinAt.hasDerivWithinAt
  rw [centerBase_xi_split (P := P) (side := side) (D := D) (s := s) (ξ := ξ) (t := t) (p := p)
    hξJ hregJ (centerBase_layer_xi_of_class (s := s) hQ0 hQ1 hξJ hp)]
  rw [hreg.derivWithin (layerDomain_uniqueDiff side hξJ)]
  ring
end Rev128SecondOrderBarrier
