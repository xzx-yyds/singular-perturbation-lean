import SingularPerturbation.SecondOrder.Rev128SecQ2OuterXi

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
noncomputable def chartInv (b : ℝ) (x₀ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - b) / (x₀ p.2 - b), p.2)
theorem chartInv_apply (b : ℝ) (x₀ : ℝ → ℝ) (x t : ℝ) :
    chartInv b x₀ (x, t) = ((x - b) / (x₀ t - b), t) := rfl
theorem chartInv_contDiffOn_three {side : Side} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 3 (chartInv (outerEndpoint side) P.x0) (sideDomain P side) := by
  have hgeo := i.toInputs.h.geometry
  have hnum : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => p.1 - outerEndpoint side) (sideDomain P side) := by
    fun_prop
  have hden : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => P.x0 p.2 - outerEndpoint side)
      (sideDomain P side) := by
    have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ => P.x0 p.2) := i.toInputs.hx.comp contDiff_snd
    exact h1.contDiffOn.sub contDiffOn_const
  have hne : ∀ p ∈ sideDomain P side,
      P.x0 p.2 - outerEndpoint side ≠ 0 :=
    fun p _ => x0_sub_endpoint_ne hgeo.interface_inside side p.2
  have hdiv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => (p.1 - outerEndpoint side)
      / (P.x0 p.2 - outerEndpoint side)) (sideDomain P side) := hnum.div hden hne
  have hsnd : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => p.2) (sideDomain P side) := contDiffOn_snd
  exact hdiv.prodMk hsnd
theorem chartInv_contDiffOn {side : Side} {n : ℕ} (hn : n ≤ 3)
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ n (chartInv (outerEndpoint side) P.x0) (sideDomain P side) :=
  (chartInv_contDiffOn_three (P := P) (side := side) i).of_le (by exact_mod_cast hn)
theorem chartInv_mapsTo {side : Side} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    MapsTo (chartInv (outerEndpoint side) P.x0) (sideDomain P side) strip := by
  intro p hp
  have h := chart_of_sideDomain (P := P) (side := side) i.toInputs.h.geometry.interface_inside hp
  simpa only [chartInv, strip, mem_prod, mem_univ, and_true, spatialInterval] using h
theorem chartComp_contDiffOn {G : ℝ → ℝ → ℝ} {side : Side} {n : ℕ} (hn : n ≤ 3)
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hG : ContDiffOn ℝ n (Function.uncurry G) strip) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => Function.uncurry G (chartInv (outerEndpoint side) P.x0 p))
      (sideDomain P side) :=
  hG.comp (chartInv_contDiffOn (P := P) (side := side) hn i)
    (chartInv_mapsTo (P := P) (side := side) i)
theorem uncurry_outer2Frozen_eq {side : Side} :
    Function.uncurry (outer2Frozen P φm φp E side)
      = fun p : ℝ × ℝ => Function.uncurry (sol (u1A P φm φp E side) (u1W P φm φp E side)
          (h2Chart P φm φp E side) (outerEndpoint side) P.x0)
          (chartInv (outerEndpoint side) P.x0 p) := by
  funext p
  obtain ⟨x, t⟩ := p
  rfl
theorem outer2Frozen_contDiffOn_one_closed {side : Side}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Function.uncurry (outer2Frozen P φm φp E side)) (sideDomain P side) := by
  have hsol : ContDiffOn ℝ 1 (Function.uncurry (sol (u1A P φm φp E side) (u1W P φm φp E side)
      (h2Chart P φm φp E side) (outerEndpoint side) P.x0)) strip :=
    sol_contDiffOn_one
      ((u1A_contDiffOn_two i side).of_le (by norm_num))
      ((u1W_contDiffOn_two i side).of_le (by norm_num))
      (h2Chart_contDiffOn_one i side)
      (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num))
  rw [uncurry_outer2Frozen_eq (P := P) (side := side)]
  exact chartComp_contDiffOn (P := P) (side := side) (n := 1) (by norm_num) i hsol
theorem outer2Frozen_xi_chain {side : Side} {K : Set ℝ} {s ξ t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hξK : ξ ∈ K) (hKmem : K ∈ 𝓝[layerDomain side] ξ) :
    HasDerivWithinAt (fun z => outer2Frozen P φm φp E side (P.x0 t + s * z) t)
      (s * derivWithin (fun y => outer2Frozen P φm φp E side y t) (sideInterval P side t)
        (P.x0 t + s * ξ)) (layerDomain side) ξ :=
  param_xi_chain (P := P) (side := side) (F := outer2Frozen P φm φp E side)
    (outer2Frozen_contDiffOn_one_closed i) hK hξK hKmem
theorem source_contDiffOn_one {l r E : ℝ} {A f : Coeff} {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hl : l < r) (hE : 0 < E) (hu : UniqueDiffOn ℝ D)
    (hA : ContDiffOn ℝ 2 (full A) (box l r E D))
    (hf : ContDiffOn ℝ 2 (full f) (box l r E D))
    (hg : ContDiffOn ℝ 3 g D) (hr : MapsTo g D (Icc l r)) :
    ContDiffOn ℝ 1 (source A f (box l r E D) D g) D := by
  let K := box l r E D
  have hK : UniqueDiffOn ℝ K := ((uniqueDiffOn_Icc hl).prod hu).prod (uniqueDiffOn_Icc hE)
  have hg2 : ContDiffOn ℝ 2 g D := hg.of_le (by norm_num)
  have hg1 : ContDiffOn ℝ 1 g D := hg.of_le (by norm_num)

  have hd1 : ContDiffOn ℝ 1 (direction D g (1, 0)) D := direction_smooth hu hg2 (1, 0)
  have hd1' : ContDiffOn ℝ 2 (direction D g (1, 0)) D := direction_smooth hu hg (1, 0)
  have hdd : ContDiffOn ℝ 1 (direction D (direction D g (1, 0)) (1, 0)) D :=
    direction_smooth hu hd1' (1, 0)
  have hd0 : ContDiffOn ℝ 1 (direction D g (0, 1)) D := direction_smooth hu hg2 (0, 1)

  have hgraph : ContDiffOn ℝ 1 (graph g) D := by
    unfold graph
    exact ((hg1.prodMk contDiffOn_id).prodMk contDiffOn_const)
  have hgK : MapsTo (graph g) D K := by
    intro p hp
    exact ⟨⟨hr hp, hp⟩, le_rfl, hE.le⟩

  have hA1 : ContDiffOn ℝ 1 (direction K (full A) (0, 1)) K := direction_smooth hK hA (0, 1)
  have hf1 : ContDiffOn ℝ 1 (direction K (full f) (0, 1)) K := direction_smooth hK hf (0, 1)
  have hAc : ContDiffOn ℝ 1 (fun p => direction K (full A) (0, 1) (graph g p)) D :=
    hA1.comp hgraph hgK
  have hfc : ContDiffOn ℝ 1 (fun p => direction K (full f) (0, 1) (graph g p)) D :=
    hf1.comp hgraph hgK
  have h := ((hdd.sub hd0).sub (hAc.mul hd1)).sub hfc
  exact h
theorem corrH_contDiffOn_one {side : Side} (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Function.uncurry (fun s t => source (sideA P side) (sideF P side)
      (box P.stateLo P.stateHi E (sideDomain P side)) (sideDomain P side)
      (Function.uncurry (outer φm φp side)) (coordinate (outerEndpoint side) P.x0 s t, t))) strip := by
  have hgeo := i.toInputs.h.geometry
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  have hA2 : ContDiffOn ℝ 2 (full (sideA P side)) (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 (full (sideF P side)) (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact i.hfm3.of_le (by norm_num)
    | plus => exact i.hfp3.of_le (by norm_num)
  have hsrc := source_contDiffOn_one (l := P.stateLo) (r := P.stateHi) (E := E)
    (A := sideA P side) (f := sideF P side) (D := sideDomain P side)
    (g := Function.uncurry (outer φm φp side)) hlr i.toInputs.hE
    (uniqueDiff_sideDomain i side) hA2 hf2 (outer_contDiffOn_three i side) (range_of_side i side)

  have hx3 : ContDiff ℝ 3 P.x0 := i.toInputs.hx
  have hc : ContDiff ℝ 3 (fun q : ℝ × ℝ =>
      (coordinate (outerEndpoint side) P.x0 q.1 q.2, q.2)) := by
    have h1 : ContDiff ℝ 3 (fun q : ℝ × ℝ => outerEndpoint side + q.1 * (P.x0 q.2 - outerEndpoint side)) := by
      fun_prop
    simpa only [coordinate] using h1.prodMk contDiff_snd
  have hm : ∀ s ∈ spatialInterval, ∀ t,
      (coordinate (outerEndpoint side) P.x0 s t, t) ∈ sideDomain P side := by
    intro s hs t
    cases side with
    | minus => exact coordinate_left_closed P.x0 s t (hgeo.interface_inside t).1 hs
    | plus => exact coordinate_right_closed P.x0 s t (hgeo.interface_inside t).2 hs
  refine (hsrc.comp (hc.contDiffOn.of_le (by norm_num)) ?_).congr ?_
  · intro q hq
    exact hm q.1 hq.1 q.2
  · intro q hq
    rfl
theorem regular1_contDiffOn_one_closed {side : Side}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (Function.uncurry (regular1 P φm φp E side)) (sideDomain P side) := by
  cases side with
  | minus =>
    have hA : ContDiffOn ℝ 1 (Function.uncurry (corrA P φm E)) strip :=
      (corrA_contDiffOn_two (P := P) (E := E) i).of_le (by norm_num)
    have hW : ContDiffOn ℝ 1 (Function.uncurry (corrW P φm E)) strip :=
      (corrW_contDiffOn_two (P := P) (E := E) i).of_le (by norm_num)
    have hH : ContDiffOn ℝ 1 (Function.uncurry (corrH P φm E)) strip :=
      corrH_contDiffOn_one (P := P) (side := .minus) i
    have hsol : ContDiffOn ℝ 1 (Function.uncurry (sol (corrA P φm E) (corrW P φm E) (corrH P φm E)
        (-1) P.x0)) strip :=
      sol_contDiffOn_one hA hW hH (u1A_ne i .minus) (i.toInputs.hx.of_le (by norm_num))
    have heq : Function.uncurry (regular1 P φm φp E .minus)
        = fun p : ℝ × ℝ => Function.uncurry (sol (corrA P φm E) (corrW P φm E) (corrH P φm E)
            (-1) P.x0) (chartInv (-1) P.x0 p) := by
      funext p
      obtain ⟨x, t⟩ := p
      show DiplomPhysical.Pullback.ProtoR23.regM P φm E x t = _
      rw [regM_eq_physical]
      rfl
    rw [heq]
    have hfin := chartComp_contDiffOn (P := P) (side := .minus) (n := 1) (by norm_num) i hsol
    simpa [outerEndpoint] using hfin
  | plus =>
    have hA : ContDiffOn ℝ 1 (Function.uncurry (corrAp P φp E)) strip :=
      (corrAp_contDiffOn_two (P := P) (E := E) i).of_le (by norm_num)
    have hW : ContDiffOn ℝ 1 (Function.uncurry (corrWp P φp E)) strip :=
      (corrWp_contDiffOn_two (P := P) (E := E) i).of_le (by norm_num)
    have hH : ContDiffOn ℝ 1 (Function.uncurry (fun s t => source (sideA P .plus) (sideF P .plus)
        (box P.stateLo P.stateHi E (sideDomain P .plus)) (sideDomain P .plus)
        (Function.uncurry (outer φm φp .plus)) (coordinate 1 P.x0 s t, t))) strip :=
      corrH_contDiffOn_one (P := P) (side := .plus) i
    have hH' : ContDiffOn ℝ 1 (Function.uncurry (corrHp P φp E)) strip := hH
    have hsol : ContDiffOn ℝ 1 (Function.uncurry (sol (corrAp P φp E) (corrWp P φp E) (corrHp P φp E)
        (1 : ℝ) P.x0)) strip :=
      sol_contDiffOn_one hA hW hH' (u1A_ne i .plus) (i.toInputs.hx.of_le (by norm_num))
    have heq : Function.uncurry (regular1 P φm φp E .plus)
        = fun p : ℝ × ℝ => Function.uncurry (sol (corrAp P φp E) (corrWp P φp E) (corrHp P φp E)
            (1 : ℝ) P.x0) (chartInv 1 P.x0 p) := by
      funext p
      obtain ⟨x, t⟩ := p
      show DiplomPhysical.Pullback.ProtoR23.regP P φp E x t = _
      rw [regP_eq_physical]
      rfl
    rw [heq]
    have hfin := chartComp_contDiffOn (P := P) (side := .plus) (n := 1) (by norm_num) i hsol
    simpa [outerEndpoint] using hfin
theorem regular1_xi_chain {side : Side} {K : Set ℝ} {s ξ t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hK : ∀ z ∈ K, (P.x0 t + s * z, t) ∈ sideDomain P side)
    (hξK : ξ ∈ K) (hKmem : K ∈ 𝓝[layerDomain side] ξ) :
    HasDerivWithinAt (fun z => regular1 P φm φp E side (P.x0 t + s * z) t)
      (s * derivWithin (fun y => regular1 P φm φp E side y t) (sideInterval P side t)
        (P.x0 t + s * ξ)) (layerDomain side) ξ :=
  param_xi_chain (P := P) (side := side) (F := regular1 P φm φp E side)
    (regular1_contDiffOn_one_closed i) hK hξK hKmem
end Rev128SecondOrderBarrier
