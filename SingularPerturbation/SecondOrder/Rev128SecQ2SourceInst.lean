import SingularPerturbation.SecondOrder.Rev128SecC4Contract
import SingularPerturbation.SecondOrder.Rev128SecQ2SourceBound

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter
open scoped Topology ContDiff Pointwise
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side} {D : Pieces}
variable {r Ctail κ d q q' : ℝ}
theorem sideDx_contDiffOn_one_outer2Frozen {side : Side} {t : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (sideDx P side (outer2Frozen P φm φp E side) t) (sideInterval P side t) := by
  have hins := i.toInputs.h.geometry.interface_inside t
  have key : ∀ (α β : ℝ), α < β → sideInterval P side t = Icc α β →
      (∀ x, x ∈ Ioo α β → (x, t) ∈ sideOpen P side) →
      ContDiffOn ℝ 1 (sideDx P side (outer2Frozen P φm φp E side) t) (sideInterval P side t) := by
    intro α β hαβ hset hmem
    have hf : ContinuousOn (chartSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 t) (Icc α β) := by
      rw [← hset]
      exact chartSlope_continuousOn_outer2Frozen (P := P) (side := side) (t := t) i
    have hg : ContinuousOn (chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (u1AS P φm φp E side) (u1WS P φm φp E side)
        (h2ChartS P φm φp E side) (outerEndpoint side) P.x0 t) (Icc α β) := by
      rw [← hset]
      exact chartSlope2_continuousOn_outer2Frozen (P := P) (side := side) (t := t) i
    have hfg : ∀ x ∈ Ioo α β,
        HasDerivAt (chartSlope (u1A P φm φp E side) (u1W P φm φp E side)
          (h2Chart P φm φp E side) (outerEndpoint side) P.x0 t)
        (chartSlope2 (u1A P φm φp E side) (u1W P φm φp E side) (h2Chart P φm φp E side)
          (u1AS P φm φp E side) (u1WS P φm φp E side) (h2ChartS P φm φp E side)
          (outerEndpoint side) P.x0 t x) x :=
      fun x hx => chartSlope_hasDerivAt_chartSlope2_outer2Frozen (P := P) (side := side)
        (t := t) (x := x) i (hmem x hx)
    have hhas := hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hαβ hf hfg hg
    have hdiff : DifferentiableOn ℝ (chartSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 t) (Icc α β) :=
      fun x hx => (hhas x hx).differentiableWithinAt
    have hcd : ContDiffOn ℝ 1 (chartSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (h2Chart P φm φp E side) (outerEndpoint side) P.x0 t) (Icc α β) :=
      (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hαβ)).mpr
        ⟨hdiff, hg.congr (fun x hx => derivWithin_Icc_eq_field hαβ hf hfg hg hx)⟩
    rw [hset]
    refine hcd.congr (fun x hx => ?_)
    have hx' : x ∈ sideInterval P side t := by rw [hset]; exact hx
    exact sideDx_eq_chartSlope_outer2Frozen (P := P) (side := side) (t := t) i hx'
  cases side with
  | minus => exact key (-1) (P.x0 t) hins.1 rfl (fun x hx => ⟨hx.1, hx.2⟩)
  | plus => exact key (P.x0 t) 1 hins.2 rfl (fun x hx => ⟨hx.1, hx.2⟩)
theorem q0_t_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    {side : Side}
    (hreg : ContDiffOn ℝ 3 (fun z : ℝ × (ℝ × ℝ) => D.Q0 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r))
    (hp0c : Continuous p₀) :
    ∀ x t p : ℝ, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q0 side x σ p) (familyT (D.Q0 side) x t p) t := by
  intro x t p hx hp
  have hz : (x, (t, p)) ∈ layerDomain side ×ˢ parameterDomain p₀ r := ⟨hx, hp⟩
  exact family_c_hasDerivAt_t (J := layerDomain side) (Q := D.Q0 side) (r := r) hp0c hz
    ((hreg (x, (t, p)) hz).of_le (by norm_num))
theorem q0_p_hasDerivAt {D : Pieces} {r : ℝ} {side : Side}
    (hreg : ContDiffOn ℝ 3 (fun z : ℝ × (ℝ × ℝ) => D.Q0 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r)) :
    ∀ x t p : ℝ, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q0 side x t σ) (familyP (D.Q0 side) x t p) p := by
  intro x t p hx hp
  have hz : (x, (t, p)) ∈ layerDomain side ×ˢ parameterDomain p₀ r := ⟨hx, hp⟩
  exact family_c_hasDerivAt_p (J := layerDomain side) (Q := D.Q0 side) (r := r) hz
    ((hreg (x, (t, p)) hz).of_le (by norm_num))
theorem q1_t_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces} {r : ℝ}
    {side : Side}
    (hreg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r))
    (hp0c : Continuous p₀) :
    ∀ x t p : ℝ, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q1 side x σ p) (familyT (D.Q1 side) x t p) t := by
  intro x t p hx hp
  have hz : (x, (t, p)) ∈ layerDomain side ×ˢ parameterDomain p₀ r := ⟨hx, hp⟩
  exact family_c_hasDerivAt_t (J := layerDomain side) (Q := D.Q1 side) (r := r) hp0c hz
    ((hreg (x, (t, p)) hz).of_le (by norm_num))
theorem q1_p_hasDerivAt {D : Pieces} {r : ℝ} {side : Side}
    (hreg : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r)) :
    ∀ x t p : ℝ, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q1 side x t σ) (familyP (D.Q1 side) x t p) p := by
  intro x t p hx hp
  have hz : (x, (t, p)) ∈ layerDomain side ×ˢ parameterDomain p₀ r := ⟨hx, hp⟩
  exact family_c_hasDerivAt_p (J := layerDomain side) (Q := D.Q1 side) (r := r) hz
    ((hreg (x, (t, p)) hz).of_le (by norm_num))
theorem FullJets_pack_eq (F : Family) :
    FullJets.pack F = fun z : ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2 := rfl
noncomputable def srcPackOfLaws (i : SecondBarrierInputsSimple P φm φp p₀ E) {D : Pieces}
    {side : Side} {r Ctail κ d q q' : ℝ}
    (L : StageLaws P φm φp Qm Qp p₀ E D r Ctail κ d q q')
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t)
    (hp0 : ContDiff ℝ 3 p₀) (hp0per : Function.Periodic p₀ P.T)
    (hκpos : 0 < κ) (hCnn : 0 ≤ Ctail) (hd : 0 < d)
    (B X : ℝ) (hB : ∀ t, |deriv (fun σ => outer φm φp side (P.x0 σ) σ) t| ≤ B)
    (hX : ∀ t, |deriv P.x0 t| ≤ X) (hBnn : 0 ≤ B) (hXnn : 0 ≤ X) :
    SrcPack P φm φp p₀ E D side r where
  i := i
  hQ0 := hQ0
  hQ0t := q0_t_hasDerivAt i (side := side) (L.Q0_parameter_regular side) hp0.continuous
  hQ0p := q0_p_hasDerivAt (side := side) (L.Q0_parameter_regular side)
  hQ1t := q1_t_hasDerivAt i (side := side) (L.Q1_parameter_regular side) hp0.continuous
  hQ1p := q1_p_hasDerivAt (side := side) (L.Q1_parameter_regular side)
  htube := L.tube_inside
  hp0c := hp0.continuous
  hO := hO
  hO2per := hO2per
  hp0 := hp0
  hp0per := hp0per
  B := B
  X := X
  Ct := Ctail
  Cp := Ctail
  κ := κ
  hB := hB
  hX := hX
  hCQ := fun ξ t p hξ hp => by
    have h := L.Q0_tail side ξ t p hξ hp 0 0 0 (by norm_num)
    rwa [familyJet_zero] at h
  hCQt := fun ξ t p hξ hp => by
    have h := L.Q0_tail side ξ t p hξ hp 0 1 0 (by norm_num)
    rwa [familyT_jet_eq_at] at h
  hCQp := fun ξ t p hξ hp => by
    have h := L.Q0_tail side ξ t p hξ hp 0 0 1 (by norm_num)
    have h2 : familyJet (layerDomain side) (D.Q0 side) 0 0 1 ξ t p
        = familyP (D.Q0 side) ξ t p :=
      familyP_jet_eq (z := (ξ, (t, p)))
    rwa [h2] at h
  hBnn := hBnn
  hXnn := hXnn
  hCtnn := hCnn
  hCpnn := hCnn
  hκpos := hκpos
  hQ0reg := L.Q0_parameter_regular side
  hQ1reg := L.Q1_parameter_regular side
  C0 := Ctail
  κ0 := κ
  C1 := Ctail
  κ1 := κ
  d := d
  hC0nn := hCnn
  hC1nn := hCnn
  hκ0 := hκpos
  hκ1 := hκpos
  hκ0κ := le_rfl
  hκ1κ := le_rfl
  hQ0tail := fun ξ t p hξ hp => L.Q0_tail side ξ t p hξ hp
  hQ1tail := fun ξ t p hξ hp => L.Q1_tail side ξ t p hξ hp
  hd := hd
  hPhi0 := fun t p hp => L.Phi0_lower side t p hp
section Facts
variable (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
variable (remaining : Pieces)
noncomputable def instPieces : Pieces := c4StagePieces i4 fixed remaining
theorem instLaws :
    StageLaws P φm φp Qm Qp p₀ E (instPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com (c4StagePack i4 fixed).C_com
      (c4StagePack i4 fixed).κ_com (c4StagePack i4 fixed).d_com
      (c4StagePack i4 fixed).q (c4StagePack i4 fixed).q' :=
  (c4StagePack i4 fixed).laws remaining
theorem inst_outer2_periodic :
    ∀ (side : Side) (t : ℝ),
      (instPieces i4 fixed remaining).outer2 side (P.x0 (t + P.T)) (t + P.T)
        = (instPieces i4 fixed remaining).outer2 side (P.x0 t) t := by
  intro side t
  have i := SecondBarrierInputsC4.toSimple i4
  have hx : P.x0 (t + P.T) = P.x0 t := i.h.geometry.interface_periodic t
  rw [hx]
  cases side with
  | minus =>
    exact (instLaws i4 fixed remaining).outer_periodic .minus (P.x0 t) t (interface_mem_left i t) |>.1
  | plus =>
    exact (instLaws i4 fixed remaining).outer_periodic .plus (P.x0 t) t (interface_mem_right i t) |>.1
theorem inst_exists_B (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |deriv (fun σ => outer φm φp side (P.x0 σ) σ) t| ≤ B := by
  obtain ⟨B, hB, hB'⟩ := outerT_deriv_bound i side 1 (by norm_num)
  have hEq : outerT P φm φp side = fun σ => outer φm φp side (P.x0 σ) σ := rfl
  refine ⟨B, hB, fun t => ?_⟩
  rw [hEq] at hB'
  simpa only [iteratedDeriv_one] using hB' t
theorem inst_exists_X (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ t, |deriv P.x0 t| ≤ X :=
  exists_deriv_bound i
theorem c4StagePack_Q2_source_limit (side : Side) (ξ t p : ℝ)
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    Tendsto (fun s : ℝ => scaledOp P side p₀ (centerBase P φm φp E (instPieces i4 fixed remaining) side)
        s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ t p)) := by
  have i := SecondBarrierInputsC4.toSimple i4
  have hp0 : ContDiff ℝ 3 p₀ := contDiff_p0 i
  have hp0c : Continuous p₀ := hp0.continuous
  have L := instLaws i4 fixed remaining
  exact Q2_source_limit (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := instPieces i4 fixed remaining) (q := (c4StagePack i4 fixed).q)
    (q' := (c4StagePack i4 fixed).q') (r := (c4StagePack i4 fixed).r_com)
    (ξ := ξ) (t := t) (p := p) i
    (outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i)
    (fun _ => rfl) rfl
    (L.Q0_family_class side) (L.Q1_family_class side)
    (sideDx_contDiffOn_one_outer2Frozen i)
    (fun x hx => q0_t_hasDerivAt i (side := side)
      (L.Q0_parameter_regular side) hp0c x t p hx hp)
    (fun x hx => q1_t_hasDerivAt i (side := side)
      (L.Q1_parameter_regular side) hp0c x t p hx hp)
    (fun x hx => q0_p_hasDerivAt (side := side)
      (L.Q0_parameter_regular side) x t p hx hp)
    (fun x hx => q1_p_hasDerivAt (side := side)
      (L.Q1_parameter_regular side) x t p hx hp)
    hp0c
    (fun τ hτ => L.Q0_boundary side τ p hτ)
    (fun τ hτ => L.Q1_boundary side τ p hτ)
    rfl
    (c4StagePack i4 fixed).pos.1 (c4StagePack i4 fixed).pos.2.1
    (c4StagePack i4 fixed).gap L.tube_inside (c4StagePack i4 fixed).radius_le hξ hp
theorem c4StagePack_q2Source_eq_S4fun (side : Side) (ξ t p : ℝ)
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com) :
    q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ t p
      = S4fun P φm φp p₀ (instPieces i4 fixed remaining) side E (ξ, (t, p)) := by
  have i := SecondBarrierInputsC4.toSimple i4
  have hp0 : ContDiff ℝ 3 p₀ := contDiff_p0 i
  have hp0c : Continuous p₀ := hp0.continuous
  have L := instLaws i4 fixed remaining
  rw [q2Source_eq_S (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := instPieces i4 fixed remaining) (q := (c4StagePack i4 fixed).q)
    (q' := (c4StagePack i4 fixed).q') (r := (c4StagePack i4 fixed).r_com)
    (ξ := ξ) (t := t) (p := p) i
    (outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i)
    (fun _ => rfl) rfl
    (L.Q0_family_class side) (L.Q1_family_class side)
    (sideDx_contDiffOn_one_outer2Frozen (side := side) (t := t) i)
    (fun x hx => q0_t_hasDerivAt i (side := side)
      (L.Q0_parameter_regular side) hp0c x t p hx hp)
    (fun x hx => q1_t_hasDerivAt i (side := side)
      (L.Q1_parameter_regular side) hp0c x t p hx hp)
    (fun x hx => q0_p_hasDerivAt (side := side)
      (L.Q0_parameter_regular side) x t p hx hp)
    (fun x hx => q1_p_hasDerivAt (side := side)
      (L.Q1_parameter_regular side) x t p hx hp)
    hp0c
    (fun τ hτ => L.Q0_boundary side τ p hτ)
    (fun τ hτ => L.Q1_boundary side τ p hτ)
    rfl
    (c4StagePack i4 fixed).pos.1 (c4StagePack i4 fixed).pos.2.1
    (c4StagePack i4 fixed).gap L.tube_inside (c4StagePack i4 fixed).radius_le hξ hp]
  exact q2Scalars_S_eq (p₀ := p₀) i (instPieces i4 fixed remaining) ξ t p
theorem c4StagePack_q2Source_contDiffOn_one (side : Side) :
    ContDiffOn ℝ 1
      (fun z : ℝ × (ℝ × ℝ) =>
        q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
  have i := SecondBarrierInputsC4.toSimple i4
  have hp0 : ContDiff ℝ 3 p₀ := contDiff_p0 i
  have hp0c : Continuous p₀ := hp0.continuous
  have L := instLaws i4 fixed remaining
  exact q2Source_contDiffOn_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := instPieces i4 fixed remaining) (q := (c4StagePack i4 fixed).q)
    (q' := (c4StagePack i4 fixed).q') (r := (c4StagePack i4 fixed).r_com) i
    (outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i)
    (fun _ => rfl) rfl
    (L.Q0_family_class side) (L.Q1_family_class side)
    (fun t' => sideDx_contDiffOn_one_outer2Frozen (side := side) (t := t') i)
    (fun x t' p hx hp => q0_t_hasDerivAt i (side := side)
      (L.Q0_parameter_regular side) hp0c x t' p hx hp)
    (fun x t' p hx hp => q1_t_hasDerivAt i (side := side)
      (L.Q1_parameter_regular side) hp0c x t' p hx hp)
    (fun x t' p hx hp => q0_p_hasDerivAt (side := side)
      (L.Q0_parameter_regular side) x t' p hx hp)
    (fun x t' p hx hp => q1_p_hasDerivAt (side := side)
      (L.Q1_parameter_regular side) x t' p hx hp)
    (fun τ p hτ => L.Q0_boundary side τ p hτ)
    (fun τ p hτ => L.Q1_boundary side τ p hτ)
    rfl
    (c4StagePack i4 fixed).pos.1 (c4StagePack i4 fixed).pos.2.1
    (c4StagePack i4 fixed).gap L.tube_inside (c4StagePack i4 fixed).radius_le
    hp0
theorem c4StagePack_q2Source_periodic (side : Side) (ξ t p : ℝ)
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < (c4StagePack i4 fixed).r_com)
    (hpT : |p - p₀ (t + P.T)| < (c4StagePack i4 fixed).r_com) :
    q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ (t + P.T) p
      = q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ t p := by
  have i := SecondBarrierInputsC4.toSimple i4
  have hp0 : ContDiff ℝ 3 p₀ := contDiff_p0 i
  have hp0c : Continuous p₀ := hp0.continuous
  have L := instLaws i4 fixed remaining
  exact q2Source_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := instPieces i4 fixed remaining) (q := (c4StagePack i4 fixed).q)
    (q' := (c4StagePack i4 fixed).q') (r := (c4StagePack i4 fixed).r_com) i
    (outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i)
    (fun _ => rfl) rfl
    (L.Q0_family_class side) (L.Q1_family_class side)
    (fun t' => sideDx_contDiffOn_one_outer2Frozen (side := side) (t := t') i)
    hp0c
    (fun x t' p' hx hp' => q0_t_hasDerivAt i (side := side)
      (L.Q0_parameter_regular side) hp0c x t' p' hx hp')
    (fun x t' p' hx hp' => q1_t_hasDerivAt i (side := side)
      (L.Q1_parameter_regular side) hp0c x t' p' hx hp')
    (fun x t' p' hx hp' => q0_p_hasDerivAt (side := side)
      (L.Q0_parameter_regular side) x t' p' hx hp')
    (fun x t' p' hx hp' => q1_p_hasDerivAt (side := side)
      (L.Q1_parameter_regular side) x t' p' hx hp')
    (fun τ p' hτ => L.Q0_boundary side τ p' hτ)
    (fun τ p' hτ => L.Q1_boundary side τ p' hτ)
    rfl
    (c4StagePack i4 fixed).pos.1 (c4StagePack i4 fixed).pos.2.1
    (c4StagePack i4 fixed).gap L.tube_inside (c4StagePack i4 fixed).radius_le
    i.tr.periodic
    (L.Q0_periodic side) (L.Q1_periodic side)
    (inst_outer2_periodic i4 fixed remaining side)
    hξ hp hpT
theorem tail_transfer {B k B' k' : ℝ} {f ξ : ℝ} (hB : B ≤ B') (hk : k' ≤ k) (hB' : 0 ≤ B')
    (h : |f| ≤ B * Real.exp (-k * |ξ|)) : |f| ≤ B' * Real.exp (-k' * |ξ|) := by
  refine h.trans ?_
  have hexp : Real.exp (-k * |ξ|) ≤ Real.exp (-k' * |ξ|) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [abs_nonneg ξ]
  exact mul_le_mul hB hexp (Real.exp_pos _).le hB'
theorem c4StagePack_exists_q2Source_tail3 :
    ∃ B₂ k₂ : ℝ, 0 < B₂ ∧ 0 < k₂ ∧ ∀ (side : Side) (ξ t p : ℝ),
      ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      |q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ t p|
          ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
      |familyT (q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side) ξ t p|
          ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
      |familyP (q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side) ξ t p|
          ≤ B₂ * Real.exp (-k₂ * |ξ|) := by
  have i := SecondBarrierInputsC4.toSimple i4
  have hp0 : ContDiff ℝ 3 p₀ := contDiff_p0 i
  have hp0per : Function.Periodic p₀ P.T := i.tr.periodic
  have key : ∀ side : Side, ∃ B₂ k₂ : ℝ, 0 < B₂ ∧ 0 < k₂ ∧ ∀ ξ t p : ℝ,
      ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      |q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ t p|
          ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
      |familyT (q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side) ξ t p|
          ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
      |familyP (q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side) ξ t p|
          ≤ B₂ * Real.exp (-k₂ * |ξ|) := by
    intro side
    have L := instLaws i4 fixed remaining
    obtain ⟨B, hBnn, hB⟩ := inst_exists_B i side
    obtain ⟨X, hXnn, hX⟩ := inst_exists_X i
    have hSrc : ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
        |p - p₀ t| < (c4StagePack i4 fixed).r_com →
        q2Source P φm φp p₀ E (instPieces i4 fixed remaining) side ξ t p
          = S4fun P φm φp p₀ (instPieces i4 fixed remaining) side E (ξ, (t, p)) :=
      fun ξ t p hξ hp => c4StagePack_q2Source_eq_S4fun i4 fixed remaining side ξ t p hξ hp
    have S : SrcPack P φm φp p₀ E (instPieces i4 fixed remaining) side
        (c4StagePack i4 fixed).r_com :=
      srcPackOfLaws i (side := side) L (fun _ => rfl)
        (outer2Frozen_contDiffOn_one_closed (P := P) (side := side) i)
        (inst_outer2_periodic i4 fixed remaining side) hp0 hp0per
        (c4StagePack i4 fixed).pos.2.2.2.2.2.1
        (le_of_lt (c4StagePack i4 fixed).pos.2.2.2.2.1)
        (c4StagePack i4 fixed).pos.2.2.2.1
        B X hB hX hBnn hXnn
    exact exists_q2Source_tail3 S hSrc
  obtain ⟨Bm, km, hBm, hkm, hm⟩ := key .minus
  obtain ⟨Bp, kp, hBp, hkp, hp'⟩ := key .plus
  have hBnn' : (0 : ℝ) ≤ max Bm Bp := le_trans hBm.le (le_max_left _ _)
  refine ⟨max Bm Bp, min km kp, lt_of_lt_of_le hBm (le_max_left _ _), lt_min hkm hkp, ?_⟩
  intro side ξ t p hξ hp
  cases side with
  | minus =>
    obtain ⟨h1, h2, h3⟩ := hm ξ t p hξ hp
    exact ⟨tail_transfer (le_max_left _ _) (min_le_left _ _) hBnn' h1,
      tail_transfer (le_max_left _ _) (min_le_left _ _) hBnn' h2,
      tail_transfer (le_max_left _ _) (min_le_left _ _) hBnn' h3⟩
  | plus =>
    obtain ⟨h1, h2, h3⟩ := hp' ξ t p hξ hp
    exact ⟨tail_transfer (le_max_right _ _) (min_le_right _ _) hBnn' h1,
      tail_transfer (le_max_right _ _) (min_le_right _ _) hBnn' h2,
      tail_transfer (le_max_right _ _) (min_le_right _ _) hBnn' h3⟩
end Facts
end Rev128SecondOrderBarrier
