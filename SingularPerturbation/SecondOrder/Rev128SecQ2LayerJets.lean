import SingularPerturbation.SecondOrder.Rev128SecQ2PeanoToolkit

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem centerBase_eq_regPoly_add {D : Pieces} {side : Side} (s ξ t p : ℝ) :
    centerBase P φm φp E D side s ξ t p
      = regPoly P φm φp E D side s (P.x0 t + s * ξ) t
        + (D.Q0 side ξ t p + s * D.Q1 side ξ t p) := by
  simp only [centerBase]
  ring
theorem centerBase_xi_split {D : Pieces} {side : Side} {s ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side)
    (hreg : HasDerivWithinAt (fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t)
      (derivWithin (fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t) (layerDomain side) ξ)
      (layerDomain side) ξ)
    (hlay : HasDerivWithinAt (fun z => D.Q0 side z t p + s * D.Q1 side z t p)
      (familyXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXi (layerDomain side) (D.Q1 side) ξ t p) (layerDomain side) ξ) :
    derivWithin (fun z => centerBase P φm φp E D side s z t p) (layerDomain side) ξ
      = derivWithin (fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t) (layerDomain side) ξ
        + (familyXi (layerDomain side) (D.Q0 side) ξ t p
          + s * familyXi (layerDomain side) (D.Q1 side) ξ t p) := by
  have hfun : (fun z => centerBase P φm φp E D side s z t p)
      = fun z => regPoly P φm φp E D side s (P.x0 t + s * z) t
          + (D.Q0 side z t p + s * D.Q1 side z t p) := by
    funext z; exact centerBase_eq_regPoly_add s z t p
  rw [hfun]
  exact (hreg.add hlay).derivWithin (layerDomain_uniqueDiff side hξ)
theorem centerBase_layer_xi {D : Pieces} {side : Side} {s ξ t p : ℝ}
    (h0 : HasDerivWithinAt (fun z => D.Q0 side z t p) (familyXi (layerDomain side) (D.Q0 side) ξ t p)
      (layerDomain side) ξ)
    (h1 : HasDerivWithinAt (fun z => D.Q1 side z t p) (familyXi (layerDomain side) (D.Q1 side) ξ t p)
      (layerDomain side) ξ) :
    HasDerivWithinAt (fun z => D.Q0 side z t p + s * D.Q1 side z t p)
      (familyXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXi (layerDomain side) (D.Q1 side) ξ t p) (layerDomain side) ξ :=
  h0.add (h1.const_mul s)
theorem centerBase_layer_xi_of_class {D : Pieces} {side : Side} {s ξ t p r : ℝ}
    (h0 : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (h1 : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    HasDerivWithinAt (fun z => D.Q0 side z t p + s * D.Q1 side z t p)
      (familyXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXi (layerDomain side) (D.Q1 side) ξ t p) (layerDomain side) ξ :=
  centerBase_layer_xi (h0.has_xi ξ t p hξ hp) (h1.has_xi ξ t p hξ hp)
theorem centerBase_layer_xixi {D : Pieces} {side : Side} {s ξ t p : ℝ}
    (h1 : HasDerivWithinAt (fun z => familyXi (layerDomain side) (D.Q0 side) z t p)
      (familyXiXi (layerDomain side) (D.Q0 side) ξ t p) (layerDomain side) ξ)
    (h2 : HasDerivWithinAt (fun z => familyXi (layerDomain side) (D.Q1 side) z t p)
      (familyXiXi (layerDomain side) (D.Q1 side) ξ t p) (layerDomain side) ξ) :
    HasDerivWithinAt (fun z => familyXi (layerDomain side) (D.Q0 side) z t p
        + s * familyXi (layerDomain side) (D.Q1 side) z t p)
      (familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p) (layerDomain side) ξ :=
  h1.add (h2.const_mul s)
theorem centerBase_layer_xixi_of_class {D : Pieces} {side : Side} {s ξ t p r : ℝ}
    (h0 : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (h1 : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    HasDerivWithinAt (fun z => familyXi (layerDomain side) (D.Q0 side) z t p
        + s * familyXi (layerDomain side) (D.Q1 side) z t p)
      (familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p) (layerDomain side) ξ :=
  centerBase_layer_xixi (h0.has_xixi ξ t p hξ hp) (h1.has_xixi ξ t p hξ hp)
theorem centerBase_p {D : Pieces} {side : Side} (s ξ t p : ℝ)
    (h0 : HasDerivAt (fun q => D.Q0 side ξ t q) (familyP (D.Q0 side) ξ t p) p)
    (h1 : HasDerivAt (fun q => D.Q1 side ξ t q) (familyP (D.Q1 side) ξ t p) p) :
    deriv (fun q => centerBase P φm φp E D side s ξ t q) p
      = familyP (D.Q0 side) ξ t p + s * familyP (D.Q1 side) ξ t p := by
  have hfun : (fun q => centerBase P φm φp E D side s ξ t q)
      = fun q => regPoly P φm φp E D side s (P.x0 t + s * ξ) t
          + (D.Q0 side ξ t q + s * D.Q1 side ξ t q) := by
    funext q; exact centerBase_eq_regPoly_add s ξ t q
  have h := (h0.const_add (regPoly P φm φp E D side s (P.x0 t + s * ξ) t)).add (h1.const_mul s)
  have heq : (fun q => regPoly P φm φp E D side s (P.x0 t + s * ξ) t
        + (D.Q0 side ξ t q + s * D.Q1 side ξ t q))
      = ((fun x => regPoly P φm φp E D side s (P.x0 t + s * ξ) t + D.Q0 side ξ t x)
          + fun y => s * D.Q1 side ξ t y) := by
    funext q
    simp only [Pi.add_apply]
    ring
  rw [hfun, heq]
  exact h.deriv
end Rev128SecondOrderBarrier
