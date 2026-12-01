import SingularPerturbation.SecondOrder.Rev128SecQ1BarPathExpansion

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem q1FixedBase_box_ready
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let e := outer φm φp side (P.x0 t) t
    let h := sideDx P side (outer φm φp side) t (P.x0 t)
    let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    let j3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
    let w := regular1 P φm φp E side (P.x0 t) t
    let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    let z2 := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
    let v := D.outer2 side (P.x0 t) t
    let m := D.mu side (P.x0 t) t
    let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
    let Z2 := D.Q2 side ξ t p + σ * D.q0 side ξ t p
    let B1 := ξ * h + w + D.Q1 side ξ t p
    let B2 := (2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + Z2
    let B3 := ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * z2 + (1 / 6 : ℝ) * ξ ^ 3 * j3
    boxPath (polyV (e + D.Q0 side ξ t p) B1 B2 B3) (polyX (P.x0 t) ξ) 0 ∈ boxT P E side t ∧
    (∀ᶠ s in 𝓝[>] (0 : ℝ), boxPath (polyV (e + D.Q0 side ξ t p) B1 B2 B3)
      (polyX (P.x0 t) ξ) s ∈ boxT P E side t) ∧
    (∀ᶠ s in 𝓝[>] (0 : ℝ), boxPath (fun s => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t p)
      (polyX (P.x0 t) ξ) s ∈ boxT P E side t) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side) := by
    exact outer2Frozen_contDiffOn_one_closed i4.toSimple
  have hμ : ContDiffOn ℝ 1 (Function.uncurry (D.mu side)) (sideDomain P side) :=
    muSide_contDiffOn_one_closed i4.toSimple side
  have ht := (instLaws i4 fixed remaining).tube_inside t p hp
  have hu : outer φm φp side (P.x0 t) t + D.Q0 side ξ t p ∈ Ioo P.stateLo P.stateHi := by
    change outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p ∈ Ioo P.stateLo P.stateHi
    exact Q0cand_amp_mem i4.toSimple ht.1 ht.2 hξ
  have hX0 : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (P := P) (side := side) (t := t) (i4.toInputs.h.geometry.interface_inside t)
  have hE : 0 < E := i4.toInputs.hE
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have heps : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc 0 E := by
    filter_upwards [self_mem_nhdsWithin, hid.eventually (Iio_mem_nhds hE)] with s hs hE'
    exact ⟨(show 0 < s from hs).le, hE'.le⟩
  have hray : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.x0 t + s * ξ ∈ sideInterval P side t :=
    eventually_ray_mem_sideInterval i4.toSimple hξ
  let e := outer φm φp side (P.x0 t) t
  let h := sideDx P side (outer φm φp side) t (P.x0 t)
  let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
  let j3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
  let w := regular1 P φm φp E side (P.x0 t) t
  let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
  let z2 := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
  let v := D.outer2 side (P.x0 t) t
  let m := D.mu side (P.x0 t) t
  let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
  let Z2 := D.Q2 side ξ t p + σ * D.q0 side ξ t p
  let B1 := ξ * h + w + D.Q1 side ξ t p
  let B2 := (2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + Z2
  let B3 := ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * z2 + (1 / 6 : ℝ) * ξ ^ 3 * j3
  have hcenter := tendsto_centerBase_zero (D := D) (side := side) (ξ := ξ) (t := t) (p := p)
    i4.toSimple hO hξ
  have hμray : Tendsto (fun s => D.mu side (P.x0 t + s * ξ) t) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
    have hc := (slice_contDiffOn hμ).continuousOn.continuousWithinAt hX0
    exact Filter.Tendsto.comp hc (tendsto_ray_sideInterval (P := P) (side := side) (t := t) (ξ := ξ)
      i4.toSimple hξ)
  have hV : Tendsto (fun s => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t p) (𝓝[>] (0 : ℝ))
      (𝓝 (e + D.Q0 side ξ t p)) := by
    have hadd : Tendsto (fun s => s ^ 2 * Z2 + σ * s ^ 2 * D.mu side (P.x0 t + s * ξ) t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s ^ 2 * Z2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (hid.pow 2).mul_const Z2
      have h2 : Tendsto (fun s : ℝ => σ * s ^ 2 * D.mu side (P.x0 t + s * ξ) t)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((hid.pow 2).const_mul σ).mul hμray
      simpa using h1.add h2
    have H := hcenter.add hadd
    have H0 := H
    simp only [add_zero] at H0
    convert H0 using 1
    funext s
    simp only [q1FixedBase, centerBase, outerBarrierBase, regPoly, Z2]
    ring
  have hpV : Tendsto (fun s => polyV (e + D.Q0 side ξ t p) B1 B2 B3 s)
      (𝓝[>] (0 : ℝ)) (𝓝 (e + D.Q0 side ξ t p)) := by
    have hcont : ContinuousAt (polyV (e + D.Q0 side ξ t p) B1 B2 B3) 0 := by
      unfold polyV
      fun_prop
    have H := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert H using 1
    simp [polyV]
  have hstateV := hV.eventually (Ioo_mem_nhds hu.1 hu.2)
  have hstateP := hpV.eventually (Ioo_mem_nhds hu.1 hu.2)
  have h0 : boxPath (polyV (e + D.Q0 side ξ t p) B1 B2 B3) (polyX (P.x0 t) ξ) 0 ∈
      boxT P E side t := by
    have h0' : ((e + D.Q0 side ξ t p, P.x0 t), 0) ∈ boxT P E side t :=
      ⟨⟨Ioo_subset_Icc_self hu, hX0⟩, ⟨le_rfl, hE.le⟩⟩
    simpa [boxPath, polyV, polyX] using h0'
  refine ⟨h0, ?_, ?_⟩
  · filter_upwards [hstateP, hray, heps] with s hs hx he
    exact ⟨⟨Ioo_subset_Icc_self hs, hx⟩, he⟩
  · filter_upwards [hstateV, hray, heps] with s hs hx he
    exact ⟨⟨Ioo_subset_Icc_self hs, hx⟩, he⟩
theorem q1FixedBase_pathThird
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    {F : ((ℝ × ℝ) × ℝ) → ℝ} (hF : ContDiffOn ℝ 4 F (boxT P E side t))
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    let D := c4StagePiecesQ2P2 i4 fixed remaining
    let e := outer φm φp side (P.x0 t) t
    let h := sideDx P side (outer φm φp side) t (P.x0 t)
    let j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    let j3 := derivWithin (sideDx2 P side (outer φm φp side) t) (sideInterval P side t) (P.x0 t)
    let w := regular1 P φm φp E side (P.x0 t) t
    let z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    let z2 := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
    let v := D.outer2 side (P.x0 t) t
    let m := D.mu side (P.x0 t) t
    let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
    let Z2 := D.Q2 side ξ t p + σ * D.q0 side ξ t p
    let B1 := ξ * h + w + D.Q1 side ξ t p
    let B2 := (2 : ℝ)⁻¹ * ξ ^ 2 * j + ξ * z + v + σ * m + Z2
    let B3 := ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * z2 + (1 / 6 : ℝ) * ξ ^ 3 * j3
    Tendsto (fun s => (F (boxPath (fun s => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
      D side σ s ξ t p) (polyX (P.x0 t) ξ) s) -
      pathTaylor (boxT P E side t) F ((e + D.Q0 side ξ t p, P.x0 t), 0) ξ B1 B2 B3 s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side) :=
    outer2Frozen_contDiffOn_one_closed i4.toSimple
  have hμ : ContDiffOn ℝ 1 (Function.uncurry (D.mu side)) (sideDomain P side) :=
    muSide_contDiffOn_one_closed i4.toSimple side
  have hV := q1FixedBase_peano3_of (D := D) (side := side) (σ := σ) (ξ := ξ) (t := t) (p := p)
    i4.toSimple hO hμ hξ
  have ready := q1FixedBase_box_ready i4 fixed remaining side σ hξ hp
  have hK : UniqueDiffOn ℝ (boxT P E side t) := boxT_uniqueDiff i4.toSimple side t
  have hKc : IsCompact (boxT P E side t) := by
    exact (isCompact_Icc.prod (by cases side <;> exact isCompact_Icc)).prod isCompact_Icc
  have hKconv : Convex ℝ (boxT P E side t) := by
    exact (convex_Icc _ _).prod (sideInterval_convex (P := P) side t) |>.prod (convex_Icc _ _)
  have H := boxPath_peano_transfer (F := F) (V := fun s => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t p)
    (u₀ := outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (x₀ := P.x0 t)
    (B := ξ * sideDx P side (outer φm φp side) t (P.x0 t) +
      regular1 P φm φp E side (P.x0 t) t + D.Q1 side ξ t p)
    (M := (2 : ℝ)⁻¹ * ξ ^ 2 * sideDx2 P side (outer φm φp side) t (P.x0 t) +
      ξ * sideDx P side (regular1 P φm φp E side) t (P.x0 t) + D.outer2 side (P.x0 t) t +
      σ * D.mu side (P.x0 t) t + (D.Q2 side ξ t p + σ * D.q0 side ξ t p))
    (N := ξ * (sideDx P side (D.outer2 side) t (P.x0 t) +
      σ * sideDx P side (D.mu side) t (P.x0 t)) +
      (1 / 2 : ℝ) * ξ ^ 2 * sideDx2 P side (regular1 P φm φp E side) t (P.x0 t) +
      (1 / 6 : ℝ) * ξ ^ 3 * derivWithin (sideDx2 P side (outer φm φp side) t)
        (sideInterval P side t) (P.x0 t))
    (ξ := ξ) hF hK hKconv hKc ready.1 ready.2.1 ready.2.2 hV
  convert H using 1
  · funext s
    simp only [pathTaylor, pathSecond, pathThird]
    simp [boxPath, polyV, polyX]
    ring
end Rev128SecondOrderBarrier
