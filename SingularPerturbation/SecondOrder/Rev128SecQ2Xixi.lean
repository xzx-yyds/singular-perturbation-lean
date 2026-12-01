import SingularPerturbation.SecondOrder.Rev128SecQ2XiFull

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
theorem sideInterval_uniqueDiff {P : EquationData} (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1)
    (side : Side) (t : ℝ) : UniqueDiffOn ℝ (sideInterval P side t) := by
  have h := hgeo t
  cases side with
  | minus =>
    have := uniqueDiffOn_Icc (show (-1 : ℝ) < P.x0 t by exact h.1)
    simpa only [sideInterval] using this
  | plus =>
    have := uniqueDiffOn_Icc (show P.x0 t < (1 : ℝ) by exact h.2)
    simpa only [sideInterval] using this
noncomputable def sideDx (P : EquationData) (side : Side) (F : Field) (t : ℝ) : ℝ → ℝ :=
  fun x => derivWithin (fun y => F y t) (sideInterval P side t) x
noncomputable def sideDx2 (P : EquationData) (side : Side) (F : Field) (t : ℝ) : ℝ → ℝ :=
  fun x => derivWithin (sideDx P side F t) (sideInterval P side t) x
theorem sideDx_contDiffOn {P : EquationData} {F : ℝ → ℝ → ℝ} {side : Side} {t : ℝ} {n m : ℕ}
    (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1)
    (hF : ContDiffOn ℝ n (Function.uncurry F) (sideDomain P side)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (sideDx P side F t) (sideInterval P side t) :=
  (slice_contDiffOn (P := P) (side := side) (t := t) hF).derivWithin
    (sideInterval_uniqueDiff hgeo side t) (by exact_mod_cast hmn)
theorem sideDx_hasDerivWithinAt {P : EquationData} {F : ℝ → ℝ → ℝ} {side : Side} {t : ℝ}
    (hS : ContDiffOn ℝ 1 (sideDx P side F t) (sideInterval P side t)) {x : ℝ}
    (hx : x ∈ sideInterval P side t) :
    HasDerivWithinAt (sideDx P side F t) (sideDx2 P side F t x) (sideInterval P side t) x :=
  ((hS.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
theorem sideDx_xi_chain {P : EquationData} {F : ℝ → ℝ → ℝ} {side : Side} {K : Set ℝ} {s ξ t : ℝ}
    (hS : ContDiffOn ℝ 1 (sideDx P side F t) (sideInterval P side t))
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hξK : ξ ∈ K) :
    HasDerivWithinAt (fun z => sideDx P side F t (P.x0 t + s * z))
      (s * sideDx2 P side F t (P.x0 t + s * ξ)) K ξ := by
  have hcurve : HasDerivWithinAt (fun z : ℝ => P.x0 t + s * z) s K ξ := by
    have h1 : HasDerivAt (fun z : ℝ => P.x0 t + s * z) s ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul s).const_add (P.x0 t)
    exact h1.hasDerivWithinAt
  have himg : P.x0 t + s * ξ ∈ sideInterval P side t := by
    have := hK ξ hξK
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact this
  have hd := sideDx_hasDerivWithinAt (P := P) (side := side) (t := t) (F := F) hS himg
  have hmap : MapsTo (fun z : ℝ => P.x0 t + s * z) K (sideInterval P side t) := by
    intro z hz
    rw [← slice_set_eq_sideInterval (P := P) (side := side) t]
    exact hK z hz
  have hF' := HasFDerivWithinAt.comp_hasDerivWithinAt
    (l := sideDx P side F t)
    (l' := ContinuousLinearMap.toSpanSingleton ℝ (sideDx2 P side F t (P.x0 t + s * ξ)))
    (f := fun z : ℝ => P.x0 t + s * z) (f' := s) (s := K) (t := sideInterval P side t) (x := ξ)
    hd.hasFDerivWithinAt hcurve hmap
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    using hF'
theorem centerBase_xixi_hasDeriv {side : Side} {D : Pieces} {K : Set ℝ} {s ξ t p r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1 : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hS1 : ContDiffOn ℝ 1 (sideDx P side (regular1 P φm φp E side) t) (sideInterval P side t))
    (hS2 : ContDiffOn ℝ 1 (sideDx P side (D.outer2 side) t) (sideInterval P side t))
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hKJ : K ⊆ layerDomain side) (hξK : ξ ∈ K)
    (hKmem : ∀ z ∈ K, K ∈ 𝓝[layerDomain side] z) (hp : |p - p₀ t| < r) :
    HasDerivWithinAt (fun z => derivWithin (fun y => centerBase P φm φp E D side s y t p)
        (layerDomain side) z)
      (familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p
        + s * (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
          + s ^ 2 * (s * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ))))
      (layerDomain side) ξ := by

  have hpt : ∀ z ∈ K, derivWithin (fun y => centerBase P φm φp E D side s y t p)
      (layerDomain side) z
      = familyXi (layerDomain side) (D.Q0 side) z t p
        + s * familyXi (layerDomain side) (D.Q1 side) z t p
        + s * (sideDx P side (outer φm φp side) t (P.x0 t + s * z)
          + s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * z)
          + s ^ 2 * sideDx P side (D.outer2 side) t (P.x0 t + s * z)) := by
    intro z hz
    exact centerBase_xi_full (P := P) (side := side) (D := D) (K := K) (s := s) (ξ := z) (t := t)
      (p := p) (r := r) i hO hQ0 hQ1 (hKJ hz) hK hz (hKmem z hz) hp

  have hφS : ContDiffOn ℝ 1 (sideDx P side (outer φm φp side) t) (sideInterval P side t) :=
    sideDx_contDiffOn (P := P) (side := side) (t := t) (F := outer φm φp side)
      i.toInputs.h.geometry.interface_inside (outer_contDiffOn_three i side) (by norm_num)
  have h1 := sideDx_xi_chain (P := P) (side := side) (F := outer φm φp side) (K := K) hφS hK hξK
  have h2 := sideDx_xi_chain (P := P) (side := side) (F := regular1 P φm φp E side) (K := K) hS1 hK hξK
  have h3 := sideDx_xi_chain (P := P) (side := side) (F := D.outer2 side) (K := K) hS2 hK hξK
  have hQ0' : HasDerivWithinAt (fun z => familyXi (layerDomain side) (D.Q0 side) z t p)
      (familyXiXi (layerDomain side) (D.Q0 side) ξ t p) K ξ :=
    (hQ0.has_xixi ξ t p (hKJ hξK) hp).mono hKJ
  have hQ1' : HasDerivWithinAt (fun z => familyXi (layerDomain side) (D.Q1 side) z t p)
      (familyXiXi (layerDomain side) (D.Q1 side) ξ t p) K ξ :=
    (hQ1.has_xixi ξ t p (hKJ hξK) hp).mono hKJ
  have hsum : HasDerivWithinAt
      (fun z => familyXi (layerDomain side) (D.Q0 side) z t p
        + s * familyXi (layerDomain side) (D.Q1 side) z t p
        + s * (sideDx P side (outer φm φp side) t (P.x0 t + s * z)
          + s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * z)
          + s ^ 2 * sideDx P side (D.outer2 side) t (P.x0 t + s * z)))
      (familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p
        + s * (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
          + s ^ 2 * (s * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ)))) K ξ := by
    have hinner : HasDerivWithinAt
        (fun z => sideDx P side (outer φm φp side) t (P.x0 t + s * z)
          + s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * z)
          + s ^ 2 * sideDx P side (D.outer2 side) t (P.x0 t + s * z))
        (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
          + s ^ 2 * (s * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ))) K ξ :=
      (h1.add (h2.const_mul s)).add (h3.const_mul (s ^ 2))
    have houter : HasDerivWithinAt
        (fun z => s * (sideDx P side (outer φm φp side) t (P.x0 t + s * z)
          + s * sideDx P side (regular1 P φm φp E side) t (P.x0 t + s * z)
          + s ^ 2 * sideDx P side (D.outer2 side) t (P.x0 t + s * z)))
        (s * (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
          + s ^ 2 * (s * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ)))) K ξ :=
      hinner.const_mul s
    have hval : s * (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
          + s ^ 2 * (s * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ)))
        = s * (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
          + s ^ 2 * (s * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ))) := rfl
    exact (hQ0'.add (hQ1'.const_mul s)).add houter

  have hcongr : HasDerivWithinAt (fun z => derivWithin (fun y => centerBase P φm φp E D side s y t p)
        (layerDomain side) z)
      (familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p
        + s * (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
          + s ^ 2 * (s * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ)))) K ξ :=
    hsum.congr (fun z hz => hpt z hz) (hpt ξ hξK)
  exact hcongr.mono_of_mem_nhdsWithin (hKmem ξ hξK)
theorem centerBase_xixi_full {side : Side} {D : Pieces} {K : Set ℝ} {s ξ t p r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1 : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hS1 : ContDiffOn ℝ 1 (sideDx P side (regular1 P φm φp E side) t) (sideInterval P side t))
    (hS2 : ContDiffOn ℝ 1 (sideDx P side (D.outer2 side) t) (sideInterval P side t))
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hKJ : K ⊆ layerDomain side) (hξK : ξ ∈ K)
    (hKmem : ∀ z ∈ K, K ∈ 𝓝[layerDomain side] z) (hp : |p - p₀ t| < r) :
    familyXiXi (layerDomain side) (centerBase P φm φp E D side s) ξ t p
      = familyXiXi (layerDomain side) (D.Q0 side) ξ t p
        + s * familyXiXi (layerDomain side) (D.Q1 side) ξ t p
        + s * (s * sideDx2 P side (outer φm φp side) t (P.x0 t + s * ξ)
          + s * (s * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t + s * ξ))
          + s ^ 2 * (s * sideDx2 P side (D.outer2 side) t (P.x0 t + s * ξ))) := by
  have h := centerBase_xixi_hasDeriv (P := P) (side := side) (D := D) (K := K) (s := s) (ξ := ξ)
    (t := t) (p := p) (r := r) i hO hQ0 hQ1 hS1 hS2 hK hKJ hξK hKmem hp
  exact h.derivWithin (layerDomain_uniqueDiff side (hKJ hξK))
end Rev128SecondOrderBarrier
