import SingularPerturbation.SecondOrder.Rev128SecSpaceGain

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
theorem direction_u_slice {F : BoxPoint → ℝ} {l r E : ℝ} {D : Set (ℝ × ℝ)} {u x t e : ℝ}
    (hl : l < r) (_hE : 0 < E) (hx : (x, t) ∈ D) (hu : u ∈ Icc l r) (he : e ∈ Icc 0 E)
    (hF : ContDiffOn ℝ 1 F (box l r E D)) :
    direction (box l r E D) F ((1, 0, 0), 0) ((u, x, t), e)
      = derivWithin (fun z => F ((z, x, t), e)) (Icc l r) u := by
  have hmem : ((u, x, t), e) ∈ box l r E D := ⟨⟨hu, hx⟩, he⟩
  have hL : HasFDerivWithinAt F (fderivWithin ℝ F (box l r E D) ((u, x, t), e))
      (box l r E D) ((u, x, t), e) :=
    (hF.differentiableOn (by norm_num) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := u) (f := fun z : ℝ => ((z, x, t), e))
    (((hasDerivAt_id u).prodMk (hasDerivAt_const u (x, t))).prodMk
      (hasDerivAt_const u e)).hasDerivWithinAt
    (fun z hz => ⟨⟨hz, hx⟩, he⟩)
  exact (hc.derivWithin (uniqueDiffOn_Icc hl u hu)).symm
theorem direction_e_slice {F : BoxPoint → ℝ} {l r E : ℝ} {D : Set (ℝ × ℝ)} {u x t e : ℝ}
    (_hl : l < r) (hE : 0 < E) (hx : (x, t) ∈ D) (hu : u ∈ Icc l r) (he : e ∈ Icc 0 E)
    (hF : ContDiffOn ℝ 1 F (box l r E D)) :
    direction (box l r E D) F ((0, 0), 1) ((u, x, t), e)
      = derivWithin (fun z => F ((u, x, t), z)) (Icc 0 E) e := by
  have hmem : ((u, x, t), e) ∈ box l r E D := ⟨⟨hu, hx⟩, he⟩
  have hL : HasFDerivWithinAt F (fderivWithin ℝ F (box l r E D) ((u, x, t), e))
      (box l r E D) ((u, x, t), e) :=
    (hF.differentiableOn (by norm_num) _ hmem).hasFDerivWithinAt
  have hc := hL.comp_hasDerivWithinAt (x := e) (f := fun z : ℝ => ((u, x, t), z))
    ((hasDerivAt_const e (u, x, t)).prodMk (hasDerivAt_id e)).hasDerivWithinAt
    (fun z hz => ⟨⟨hu, hx⟩, hz⟩)
  exact (hc.derivWithin (uniqueDiffOn_Icc hE e he)).symm
theorem direction_uu_slice {F : BoxPoint → ℝ} {l r E : ℝ} {D : Set (ℝ × ℝ)} {u x t e : ℝ}
    (hl : l < r) (hE : 0 < E) (huD : UniqueDiffOn ℝ D) (hx : (x, t) ∈ D)
    (hu : u ∈ Icc l r) (he : e ∈ Icc 0 E) (hF : ContDiffOn ℝ 2 F (box l r E D)) :
    direction (box l r E D) (direction (box l r E D) F ((1, 0, 0), 0)) ((1, 0, 0), 0) ((u, x, t), e)
      = derivWithin (fun z => derivWithin (fun z' => F ((z', x, t), e)) (Icc l r) z)
          (Icc l r) u := by
  have hK : UniqueDiffOn ℝ (box l r E D) :=
    ((uniqueDiffOn_Icc hl).prod huD).prod (uniqueDiffOn_Icc hE)
  have hF1 : ContDiffOn ℝ 1 (direction (box l r E D) F ((1, 0, 0), 0)) (box l r E D) :=
    direction_smooth (n := 1) hK hF ((1, 0, 0), 0)
  rw [direction_u_slice hl hE hx hu he hF1]
  exact derivWithin_congr (fun z hz => direction_u_slice hl hE hx hz he (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
    (direction_u_slice hl hE hx hu he (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
theorem direction_ee_slice {F : BoxPoint → ℝ} {l r E : ℝ} {D : Set (ℝ × ℝ)} {u x t e : ℝ}
    (hl : l < r) (hE : 0 < E) (huD : UniqueDiffOn ℝ D) (hx : (x, t) ∈ D)
    (hu : u ∈ Icc l r) (he : e ∈ Icc 0 E) (hF : ContDiffOn ℝ 2 F (box l r E D)) :
    direction (box l r E D) (direction (box l r E D) F ((0, 0), 1)) ((0, 0), 1) ((u, x, t), e)
      = derivWithin (fun z => derivWithin (fun z' => F ((u, x, t), z')) (Icc 0 E) z)
          (Icc 0 E) e := by
  have hK : UniqueDiffOn ℝ (box l r E D) :=
    ((uniqueDiffOn_Icc hl).prod huD).prod (uniqueDiffOn_Icc hE)
  have hF1 : ContDiffOn ℝ 1 (direction (box l r E D) F ((0, 0), 1)) (box l r E D) :=
    direction_smooth (n := 1) hK hF ((0, 0), 1)
  rw [direction_e_slice hl hE hx hu he hF1]
  exact derivWithin_congr (fun z hz => direction_e_slice hl hE hx hu hz (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
    (direction_e_slice hl hE hx hu he (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
theorem direction_ue_slice {F : BoxPoint → ℝ} {l r E : ℝ} {D : Set (ℝ × ℝ)} {u x t e : ℝ}
    (hl : l < r) (hE : 0 < E) (huD : UniqueDiffOn ℝ D) (hx : (x, t) ∈ D)
    (hu : u ∈ Icc l r) (he : e ∈ Icc 0 E) (hF : ContDiffOn ℝ 2 F (box l r E D)) :
    direction (box l r E D) (direction (box l r E D) F ((0, 0), 1)) ((1, 0, 0), 0) ((u, x, t), e)
      = derivWithin (fun z => derivWithin (fun z' => F ((z, x, t), z')) (Icc 0 E) e)
          (Icc l r) u := by
  have hK : UniqueDiffOn ℝ (box l r E D) :=
    ((uniqueDiffOn_Icc hl).prod huD).prod (uniqueDiffOn_Icc hE)
  have hF1 : ContDiffOn ℝ 1 (direction (box l r E D) F ((0, 0), 1)) (box l r E D) :=
    direction_smooth (n := 1) hK hF ((0, 0), 1)
  rw [direction_u_slice hl hE hx hu he hF1]
  exact derivWithin_congr (fun z hz => direction_e_slice hl hE hx hz he (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
    (direction_e_slice hl hE hx hu he (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
theorem direction_eu_slice {F : BoxPoint → ℝ} {l r E : ℝ} {D : Set (ℝ × ℝ)} {u x t e : ℝ}
    (hl : l < r) (hE : 0 < E) (huD : UniqueDiffOn ℝ D) (hx : (x, t) ∈ D)
    (hu : u ∈ Icc l r) (he : e ∈ Icc 0 E) (hF : ContDiffOn ℝ 2 F (box l r E D)) :
    direction (box l r E D) (direction (box l r E D) F ((1, 0, 0), 0)) ((0, 0), 1) ((u, x, t), e)
      = derivWithin (fun z => derivWithin (fun z' => F ((z', x, t), z)) (Icc l r) u)
          (Icc 0 E) e := by
  have hK : UniqueDiffOn ℝ (box l r E D) :=
    ((uniqueDiffOn_Icc hl).prod huD).prod (uniqueDiffOn_Icc hE)
  have hF1 : ContDiffOn ℝ 1 (direction (box l r E D) F ((1, 0, 0), 0)) (box l r E D) :=
    direction_smooth (n := 1) hK hF ((1, 0, 0), 0)
  rw [direction_e_slice hl hE hx hu he hF1]
  exact derivWithin_congr (fun z hz => direction_u_slice hl hE hx hu hz (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
    (direction_u_slice hl hE hx hu he (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
theorem box_bridge_u {B : Coeff} {l r E : ℝ} {D : Set (ℝ × ℝ)} {x t a : ℝ}
    (hl : l < r) (hE : 0 < E) (hx : (x, t) ∈ D) (ha : a ∈ Icc l r)
    (hB : ContDiffOn ℝ 1 (full B) (box l r E D)) :
    direction (box l r E D) (full B) ((1, 0, 0), 0) ((a, x, t), 0)
      = derivWithin (fun u => B u x t 0) (Icc l r) a := by
  rw [direction_u_slice hl hE hx ha ⟨le_rfl, hE.le⟩ hB]
  rfl
theorem box_bridge_e {B : Coeff} {l r E : ℝ} {D : Set (ℝ × ℝ)} {x t a : ℝ}
    (hl : l < r) (hE : 0 < E) (hx : (x, t) ∈ D) (ha : a ∈ Icc l r)
    (hB : ContDiffOn ℝ 1 (full B) (box l r E D)) :
    direction (box l r E D) (full B) ((0, 0), 1) ((a, x, t), 0)
      = derivWithin (fun e => B a x t e) (Icc 0 E) 0 := by
  rw [direction_e_slice hl hE hx ha ⟨le_rfl, hE.le⟩ hB]
  rfl
theorem box_bridge_uu {B : Coeff} {l r E : ℝ} {D : Set (ℝ × ℝ)} {x t a : ℝ}
    (hl : l < r) (hE : 0 < E) (huD : UniqueDiffOn ℝ D) (hx : (x, t) ∈ D) (ha : a ∈ Icc l r)
    (hB : ContDiffOn ℝ 2 (full B) (box l r E D)) :
    direction (box l r E D) (direction (box l r E D) (full B) ((1, 0, 0), 0)) ((1, 0, 0), 0)
        ((a, x, t), 0)
      = iteratedDerivWithin 2 (fun u => B u x t 0) (Icc l r) a := by
  rw [direction_uu_slice hl hE huD hx ha ⟨le_rfl, hE.le⟩ hB,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ' (n := 1) (f := fun u => B u x t 0),
    iteratedDerivWithin_one]
  rfl
theorem box_bridge_ue {B : Coeff} {l r E : ℝ} {D : Set (ℝ × ℝ)} {x t a : ℝ}
    (hl : l < r) (hE : 0 < E) (huD : UniqueDiffOn ℝ D) (hx : (x, t) ∈ D) (ha : a ∈ Icc l r)
    (hB : ContDiffOn ℝ 2 (full B) (box l r E D)) :
    direction (box l r E D) (direction (box l r E D) (full B) ((0, 0), 1)) ((1, 0, 0), 0)
        ((a, x, t), 0)
      = derivWithin (fun u => derivWithin (fun e => B u x t e) (Icc 0 E) 0) (Icc l r) a := by
  rw [direction_ue_slice hl hE huD hx ha ⟨le_rfl, hE.le⟩ hB]
  rfl
theorem box_bridge_eu {B : Coeff} {l r E : ℝ} {D : Set (ℝ × ℝ)} {x t a : ℝ}
    (hl : l < r) (hE : 0 < E) (huD : UniqueDiffOn ℝ D) (hx : (x, t) ∈ D) (ha : a ∈ Icc l r)
    (hB : ContDiffOn ℝ 2 (full B) (box l r E D)) :
    direction (box l r E D) (direction (box l r E D) (full B) ((1, 0, 0), 0)) ((0, 0), 1)
        ((a, x, t), 0)
      = derivWithin (fun e => derivWithin (fun u => B u x t e) (Icc l r) a) (Icc 0 E) 0 := by
  rw [direction_eu_slice hl hE huD hx ha ⟨le_rfl, hE.le⟩ hB]
  rfl
theorem box_bridge_ee {B : Coeff} {l r E : ℝ} {D : Set (ℝ × ℝ)} {x t a : ℝ}
    (hl : l < r) (hE : 0 < E) (huD : UniqueDiffOn ℝ D) (hx : (x, t) ∈ D) (ha : a ∈ Icc l r)
    (hB : ContDiffOn ℝ 2 (full B) (box l r E D)) :
    direction (box l r E D) (direction (box l r E D) (full B) ((0, 0), 1)) ((0, 0), 1)
        ((a, x, t), 0)
      = iteratedDerivWithin 2 (fun e => B a x t e) (Icc 0 E) 0 := by
  rw [direction_ee_slice hl hE huD hx ha ⟨le_rfl, hE.le⟩ hB,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ' (n := 1) (f := fun e => B a x t e),
    iteratedDerivWithin_one]
  rfl
theorem direction_eq_dx {D : Set (ℝ × ℝ)} {g : Field} {p : ℝ × ℝ}
    (hp : D ∈ 𝓝 p) (hg : DifferentiableOn ℝ (Function.uncurry g) D) :
    direction D (Function.uncurry g) (1, 0) p = dx g p.1 p.2 := by
  have h := (interior_partials (g := g) hp hg).1
  simp only [dx]
  exact h.deriv.symm
theorem outerA_eq_weightA (P : EquationData) (φm φp : Field) (side : Side) (x t : ℝ) :
    outerA P (outer φm φp side) side x t
      = weightA (sideA P side) (Function.uncurry (outer φm φp side)) (x, t) :=
  rfl
theorem outerW_eq_weightW {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    outerW P (outer φm φp side) side x t
      = weightW (sideA P side) (sideF P side) (box P.stateLo P.stateHi E (sideDomain P side))
          (sideDomain P side) (Function.uncurry (outer φm φp side)) (x, t) := by
  have hgeo := i.toInputs.h.geometry
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  have hxD : (x, t) ∈ sideDomain P side := sideOpen_subset_sideDomain P side hx
  have huD : UniqueDiffOn ℝ (sideDomain P side) := uniqueDiff_sideDomain i side
  have hmem : (outer φm φp side x t, x, t) ∈
      Icc P.stateLo P.stateHi ×ˢ sideDomain P side := ⟨range_of_side i side hxD, hxD⟩

  have hA1 : ContDiffOn ℝ 1 (full (sideA P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (full (sideF P side))
      (box P.stateLo P.stateHi E (sideDomain P side)) := by
    cases side with
    | minus => exact i.hfm3.of_le (by norm_num)
    | plus => exact i.hfp3.of_le (by norm_num)
  have e1 := box_bridge_u (B := sideA P side) hlr i.toInputs.hE hxD hmem.1 hA1
  have e2 := box_bridge_u (B := sideF P side) hlr i.toInputs.hE hxD hmem.1 hf1

  have hD : sideDomain P side ∈ 𝓝 (x, t) := by
    cases side with
    | minus => exact left_nhds hgeo.interface_continuous hx
    | plus => exact right_nhds hgeo.interface_continuous hx
  have hg : DifferentiableOn ℝ (Function.uncurry (outer φm φp side)) (sideDomain P side) :=
    (outer_contDiffOn_three i side).differentiableOn (by norm_num)
  have e3 := direction_eq_dx hD hg
  simp only [outerW, weightW, graph, Function.uncurry_apply_pair, e1, e2, e3]
end Rev128SecondOrderBarrier
