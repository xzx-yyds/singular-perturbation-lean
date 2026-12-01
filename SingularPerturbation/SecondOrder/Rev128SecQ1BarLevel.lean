import SingularPerturbation.SecondOrder.Rev128SecQ1BarQ0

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
noncomputable def q1FixedBase (D : Pieces) (side : Side) (σ : ℝ) : ScaledFamily :=
  fun s ξ t q => outerBarrierBase P φm φp E D side σ s ξ t q + D.Q0 side ξ t q +
    s * D.Q1 side ξ t q + s ^ 2 * (D.Q2 side ξ t q + σ * D.q0 side ξ t q)
theorem barrierBase_eq_q1FixedBase (D : Pieces) (side : Side) (σ : ℝ) (s ξ t p : ℝ) :
    barrierBase P φm φp Qm Qp E D side σ s ξ t p =
      q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E) D side σ s ξ t
        (level P φm φp Qm Qp E D σ s t p) := by
  simp only [barrierBase, q1FixedBase, outerBarrierBase]
  ring
theorem muSide_contDiffOn_one_closed (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry (muSide P φm φp E side)) (sideDomain P side) := by
  have hs := muSol_contDiffOn_one i side
  have hu : ContDiffOn ℝ 1 (Function.uncurry (muU P φm φp E side)) (sideDomain P side) := by
    have heq : Function.uncurry (muU P φm φp E side) =
        fun z : ℝ × ℝ => Function.uncurry (muSol P φm φp E side)
          (chartInv (outerEndpoint side) P.x0 z) := by
      funext z
      rfl
    rw [heq]
    exact chartComp_contDiffOn (P := P) (side := side) (n := 1) (by norm_num) i hs
  exact hu.add contDiffOn_const
private theorem section_comp_hasDeriv {V : ℝ × ℝ → ℝ} {l : ℝ → ℝ} {t dl : ℝ}
    (hV : ContDiffAt ℝ 1 V (t, l t)) (hl : HasDerivAt l dl t) :
    HasDerivAt (fun τ => V (τ, l τ))
      (deriv (fun τ => V (τ, l t)) t + dl * deriv (fun q => V (t, q)) (l t)) t := by
  have hd := (hV.differentiableAt (by norm_num)).hasFDerivAt
  let g : ℝ → ℝ × ℝ := fun τ => (τ, l τ)
  have hg : HasDerivAt g ((1 : ℝ), dl) t := (hasDerivAt_id t).prodMk hl
  have hc := hd.comp_hasDerivAt (f := g) t hg
  obtain ⟨h1, h2⟩ := hasFDerivAt_coord hd
  have hv : ((1 : ℝ), dl) = ((1 : ℝ), (0 : ℝ)) + dl • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, h1, h2] at hc
  simpa only [g, Function.comp_def, smul_eq_mul, zero_add, add_zero] using hc
theorem q1FixedBase_contDiffAt_interior
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {s ξ t q : ℝ}
    (hξ : ξ ∈ layerDomain side) (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hx : (P.x0 t + s * ξ, t) ∈ sideOpen P side) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ =>
      q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ s ξ w.1 w.2) (t, q) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have hnhds : sideDomain P side ∈ 𝓝 (P.x0 t + s * ξ, t) :=
    mem_of_superset ((isOpen_sideOpen i4.toSimple.toInputs.hx.continuous side).mem_nhds hx)
      (sideOpen_subset_sideDomain P side)
  have hc : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => (P.x0 w.1 + s * ξ, w.1)) (t, q) := by
    have hx0 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => P.x0 w.1) (t, q) :=
      ((i4.toInputs.hx.of_le (by norm_num)).comp contDiff_fst).contDiffAt
    exact (hx0.add contDiffAt_const).prodMk contDiffAt_fst
  have hφ := ((outer_contDiffOn_three i4.toSimple side).of_le (by norm_num)).contDiffAt hnhds |>.comp (t, q) hc
  have h1 := (regular1_contDiffOn_one_closed i4.toSimple).contDiffAt hnhds |>.comp (t, q) hc
  have h2 := (outer2Frozen_contDiffOn_one_closed i4.toSimple).contDiffAt hnhds |>.comp (t, q) hc
  have hμ := (muSide_contDiffOn_one_closed i4.toSimple side).contDiffAt hnhds |>.comp (t, q) hc
  have hout : ContDiffAt ℝ 1 (fun w : ℝ × ℝ =>
      outerBarrierBase P φm φp E D side σ s ξ w.1 w.2) (t, q) := by
    have H := ((hφ.add ((contDiffAt_const (c := s)).mul h1)).add
      ((contDiffAt_const (c := s ^ 2)).mul h2)).add
      ((contDiffAt_const (c := σ)).mul ((contDiffAt_const (c := s ^ 2)).mul hμ))
    simpa only [outerBarrierBase, regPoly, Function.comp_def, Function.uncurry_apply_pair, D,
      c4StagePiecesQ2P2, piecesWithQ2, instPieces, c4StagePieces, StageScales.install,
      mul_assoc] using H
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous (c4StagePack i4 fixed).r_com
  have hsec (Q : Family) (hcQ : FamilyClass (layerDomain side) p₀
      (c4StagePack i4 fixed).r_com Q) :
      ContDiffAt ℝ 1 (fun w : ℝ × ℝ => Q ξ w.1 w.2) (t, q) :=
    contDiffAt_section_of_contDiffWithinAt (hcQ.joint_c1 (ξ, (t, q)) ⟨hξ, hq⟩) hξ (hU.mem_nhds hq)
  have hQ0 := hsec (D.Q0 side) ((instLaws i4 fixed remaining).Q0_family_class side)
  have hQ1 := hsec (D.Q1 side) ((instLaws i4 fixed remaining).Q1_family_class side)
  have hQ2 := hsec (D.Q2 side) (c4StagePack_q2cand_familyClass_piecesWithQ2 i4 fixed remaining
    (p2cand i4 fixed remaining) remaining.q1 remaining.delta side)
  have hq0 := hsec (D.q0 side) ((instLaws i4 fixed remaining).q0_family_class side)
  have H := (hout.add hQ0).add ((contDiffAt_const (c := s)).mul hQ1) |>.add
    ((contDiffAt_const (c := s ^ 2)).mul (hQ2.add ((contDiffAt_const (c := σ)).mul hq0)))
  simpa only [q1FixedBase, Function.comp_def, Function.uncurry_apply_pair, D, mul_assoc] using H
theorem q1FixedBase_contDiffAt_zero
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {s t q : ℝ}
    (hq : |q - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ =>
      q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ s 0 w.1 w.2) (t, q) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have hφ : ContDiff ℝ 1 (fun τ => outer φm φp side (P.x0 τ) τ) :=
    (outer_trace_contDiff i4.toSimple side).of_le (by norm_num)
  have h1 : ContDiff ℝ 1 (fun τ => regular1 P φm φp E side (P.x0 τ) τ) := contDiff_wTrace i4.toSimple
  have h2 : ContDiff ℝ 1 (fun τ => D.outer2 side (P.x0 τ) τ) := by
    exact outer2Frozen_trace_contDiff i4.toSimple
  have hμ : ContDiff ℝ 1 (fun τ => D.mu side (P.x0 τ) τ) := muTrace_contDiff i4.toSimple side
  have hout : ContDiffAt ℝ 1 (fun w : ℝ × ℝ =>
      outerBarrierBase P φm φp E D side σ s 0 w.1 w.2) (t, q) := by
    have hhφ : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => outer φm φp side (P.x0 w.1) w.1) (t, q) :=
      (hφ.comp contDiff_fst).contDiffAt
    have hh1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => regular1 P φm φp E side (P.x0 w.1) w.1) (t, q) :=
      (h1.comp contDiff_fst).contDiffAt
    have hh2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => D.outer2 side (P.x0 w.1) w.1) (t, q) :=
      (h2.comp contDiff_fst).contDiffAt
    have hhμ : ContDiffAt ℝ 1 (fun w : ℝ × ℝ => D.mu side (P.x0 w.1) w.1) (t, q) :=
      (hμ.comp contDiff_fst).contDiffAt
    have H := ((hhφ.add ((contDiffAt_const (c := s)).mul hh1)).add
      ((contDiffAt_const (c := s ^ 2)).mul hh2)).add
      ((contDiffAt_const (c := σ)).mul ((contDiffAt_const (c := s ^ 2)).mul hhμ))
    simpa only [outerBarrierBase, regPoly, Function.comp_def, Function.uncurry_apply_pair,
      mul_zero, add_zero, mul_assoc] using H
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous (c4StagePack i4 fixed).r_com
  have h0 : (0 : ℝ) ∈ layerDomain side := by cases side <;> simp [layerDomain]
  have hsec (Q : Family) (hcQ : FamilyClass (layerDomain side) p₀
      (c4StagePack i4 fixed).r_com Q) :
      ContDiffAt ℝ 1 (fun w : ℝ × ℝ => Q 0 w.1 w.2) (t, q) :=
    contDiffAt_section_of_contDiffWithinAt (hcQ.joint_c1 (0, (t, q)) ⟨h0, hq⟩) h0 (hU.mem_nhds hq)
  have hQ0 := hsec (D.Q0 side) ((instLaws i4 fixed remaining).Q0_family_class side)
  have hQ1 := hsec (D.Q1 side) ((instLaws i4 fixed remaining).Q1_family_class side)
  have hQ2 := hsec (D.Q2 side) (c4StagePack_q2cand_familyClass_piecesWithQ2 i4 fixed remaining
    (p2cand i4 fixed remaining) remaining.q1 remaining.delta side)
  have hq0 := hsec (D.q0 side) ((instLaws i4 fixed remaining).q0_family_class side)
  have H := (hout.add hQ0).add ((contDiffAt_const (c := s)).mul hQ1) |>.add
    ((contDiffAt_const (c := s ^ 2)).mul (hQ2.add ((contDiffAt_const (c := σ)).mul hq0)))
  simpa only [q1FixedBase, Function.comp_def, Function.uncurry_apply_pair, D, mul_assoc] using H
theorem c4StagePack_scaledOp_barrierBase_fixed
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {s ξ t p : ℝ}
    (_hξ : ξ ∈ layerDomain side)
    (_hl : |level P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) σ s t p - p₀ t| <
      (c4StagePack i4 fixed).r_com)
    (hsec : ContDiffAt ℝ 1 (fun w : ℝ × ℝ =>
      q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ s ξ w.1 w.2)
      (t, level P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) σ s t p)) :
    scaledOp P side p₀ (barrierBase P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) side σ)
        s ξ t p =
      scaledOp P side p₀ (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
        (c4StagePiecesQ2P2 i4 fixed remaining) side σ) s ξ t
        (level P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) σ s t p) -
      s ^ 2 * (s * deriv (p1 P φm φp Qm Qp E) t + s ^ 2 * deriv (p2cand i4 fixed remaining) t) *
        deriv (fun q => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
          (c4StagePiecesQ2P2 i4 fixed remaining) side σ s ξ t q)
        (level P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) σ s t p) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  let L : ℝ → ℝ := fun τ => level P φm φp Qm Qp E D σ s τ p
  have hp1 : HasDerivAt (p1 P φm φp Qm Qp E) (deriv (p1 P φm φp Qm Qp E) t) t :=
    ((p1_c2 i4.toSimple fixed).differentiable (by norm_num) t).hasDerivAt
  have hp2 : HasDerivAt (p2cand i4 fixed remaining) (deriv (p2cand i4 fixed remaining) t) t :=
    ((p2cand_c1 i4 fixed remaining).differentiable (by norm_num) t).hasDerivAt
  have hL : HasDerivAt L (s * deriv (p1 P φm φp Qm Qp E) t +
      s ^ 2 * deriv (p2cand i4 fixed remaining) t) t := by
    simpa only [L, Rev127ReviewPlanSecondOrder.level, Function.comp_def, Pi.add_apply, D,
      c4StagePiecesQ2P2, piecesWithQ2, add_assoc] using
      (hp1.const_mul s).add ((hp2.add_const (σ * D.delta)).const_mul (s ^ 2)) |>.const_add p
  have ht := section_comp_hasDeriv hsec hL
  have hqv : ContDiffAt ℝ 1 (fun q => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
      D side σ s ξ t q) (L t) := by
    exact hsec.comp (L t) (by fun_prop : ContDiffAt ℝ 1 (fun q : ℝ => (t, q)) (L t))
  have hLq : HasDerivAt (fun q => level P φm φp Qm Qp E D σ s t q) 1 p := by
    have h := (hasDerivAt_id p).add_const (s * p1 P φm φp Qm Qp E t +
      s ^ 2 * (p2cand i4 fixed remaining t + σ * D.delta))
    simpa only [Rev127ReviewPlanSecondOrder.level, id_eq, D, c4StagePiecesQ2P2, piecesWithQ2,
      add_assoc] using h
  have hpd := hqv.differentiableAt (by norm_num) |>.hasDerivAt
  have hpcomp := hpd.comp p hLq
  simp only [Function.comp_def, mul_one] at hpcomp
  simp only [scaledOp, barrierBase_eq_q1FixedBase]
  rw [ht.deriv, hpcomp.deriv]
  simp only [L]
  ring
theorem c4StagePack_scaledOp_barrierBase_fixed_eventually
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) (σ : ℝ) {ξ t p : ℝ}
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      scaledOp P side p₀ (barrierBase P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) side σ)
          s ξ t p =
        scaledOp P side p₀ (q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
          (c4StagePiecesQ2P2 i4 fixed remaining) side σ) s ξ t
          (level P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) σ s t p) -
        s ^ 2 * (s * deriv (p1 P φm φp Qm Qp E) t + s ^ 2 * deriv (p2cand i4 fixed remaining) t) *
          deriv (fun q => q1FixedBase (P := P) (φm := φm) (φp := φp) (E := E)
            (c4StagePiecesQ2P2 i4 fixed remaining) side σ s ξ t q)
          (level P φm φp Qm Qp E (c4StagePiecesQ2P2 i4 fixed remaining) σ s t p) := by
  let D := c4StagePiecesQ2P2 i4 fixed remaining
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hL : ContinuousAt (fun s => level P φm φp Qm Qp E D σ s t p) 0 := by
    simp only [Rev127ReviewPlanSecondOrder.level]
    fun_prop
  have hpU : (t, p) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com := hp
  have hLe : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |level P φm φp Qm Qp E D σ s t p - p₀ t| < (c4StagePack i4 fixed).r_com := by
    have hh : Tendsto (fun s => level P φm φp Qm Qp E D σ s t p) (𝓝[>] (0 : ℝ))
        (𝓝 (level P φm φp Qm Qp E D σ 0 t p)) := hL.tendsto.mono_left nhdsWithin_le_nhds
    have hUp : ∀ᶠ q in 𝓝 p, (t, q) ∈ parameterDomain p₀ (c4StagePack i4 fixed).r_com :=
      (by fun_prop : ContinuousAt (fun q : ℝ => (t, q)) p).eventually (hU.mem_nhds hpU)
    have hh0 : Tendsto (fun s => level P φm φp Qm Qp E D σ s t p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      simpa [Rev127ReviewPlanSecondOrder.level] using hh
    have he := hh0.eventually hUp
    simpa [Rev127ReviewPlanSecondOrder.level, parameterDomain] using he
  by_cases hzero : ξ = 0
  · subst ξ
    filter_upwards [hLe] with s hl
    exact c4StagePack_scaledOp_barrierBase_fixed i4 fixed remaining side σ (by cases side <;> simp [layerDomain]) hl
      (q1FixedBase_contDiffAt_zero i4 fixed remaining side σ hl)
  · have hx := eventually_mem_sideOpen (P := P) (side := side) (ξ := ξ) (t := t) i4.toSimple hξ hzero
    filter_upwards [hLe, hx] with s hl hs
    exact c4StagePack_scaledOp_barrierBase_fixed i4 fixed remaining side σ hξ hl
      (q1FixedBase_contDiffAt_interior i4 fixed remaining side σ hξ hl hs)
end Rev128SecondOrderBarrier
