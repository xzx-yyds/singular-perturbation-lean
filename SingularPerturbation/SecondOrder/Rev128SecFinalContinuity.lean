import SingularPerturbation.SecondOrder.Rev128SecFinalAssembly

set_option autoImplicit false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem chiCore_contDiff_one {d k : ℝ} (hk : 0 < k) : ContDiff ℝ 1 (chiCore d k) := by
  rw [contDiff_one_iff_deriv]
  constructor
  · intro x
    exact (chiCore_hasDerivAt hk d x).differentiableAt
  · have hfun : deriv (chiCore d k) = chiCoreD d k := by
      funext x
      exact (chiCore_hasDerivAt hk d x).deriv
    rw [hfun]
    exact chiCoreD_continuous d
theorem finalChi_contDiffOn_one
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (side : Side) :
    ContDiffOn ℝ 1 (Function.uncurry ((finalPieces i4 fixed remaining).chi side))
      (sideDomain P side) := by
  let S := c4StagePack i4 fixed
  change ContDiffOn ℝ 1 (Function.uncurry (chiCand P S.d_com S.cutoffK side))
    (sideDomain P side)
  have hx : ContDiff ℝ 1 P.x0 := i4.toInputs.hx.of_le (by norm_num)
  have hc : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 - P.x0 z.2) :=
    contDiff_fst.sub (hx.comp contDiff_snd)
  exact ((chiCore_contDiff_one S.pos.2.2.2.2.2.2).comp hc).contDiffOn
theorem finalAssembledSide_contDiffOn_one_aux
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    {D : Pieces} {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E D
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (σ s : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hlevel : ∀ z ∈ sideDomain P side,
      |level P φm φp Qm Qp E D σ s z.2 (p₀ z.2) - p₀ z.2| <
        (c4StagePack i4 fixed).r_com)
    (hχ : ContDiffOn ℝ 1 (Function.uncurry (D.chi side)) (sideDomain P side))
    (hout2 : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hmu : ContDiffOn ℝ 1 (Function.uncurry (D.mu side)) (sideDomain P side)) :
    ContDiffOn ℝ 1 (Function.uncurry
      (assembledSide P φm φp Qm Qp p₀ E D side σ s)) (sideDomain P side) := by
  let g : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun z =>
    (xi P s z.1 z.2, (z.2, level P φm φp Qm Qp E D σ s z.2 (p₀ z.2)))
  have hg : ContDiffOn ℝ 1 g (sideDomain P side) := by
    have hx : ContDiff ℝ 1 P.x0 := i4.toInputs.hx.of_le (by norm_num)
    have hp0 : ContDiff ℝ 1 p₀ := (contDiff_p0 i4.toSimple).of_le (by norm_num)
    have hp1 : ContDiff ℝ 1 (p1 P φm φp Qm Qp E) := L.p1_c2.of_le (by norm_num)
    have hp2 : ContDiff ℝ 1 D.p2 := L.p2_c1
    have hxi : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => xi P s z.1 z.2) (sideDomain P side) := by
      exact (contDiffOn_fst.sub (hx.comp_contDiffOn contDiffOn_snd)).div_const s
    have hlev : ContDiffOn ℝ 1 (fun z : ℝ × ℝ =>
        level P φm φp Qm Qp E D σ s z.2 (p₀ z.2)) (sideDomain P side) := by
      have h0 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => p₀ z.2) (sideDomain P side) :=
        hp0.comp_contDiffOn contDiffOn_snd
      have h1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => p1 P φm φp Qm Qp E z.2)
          (sideDomain P side) := hp1.comp_contDiffOn contDiffOn_snd
      have h2 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => D.p2 z.2) (sideDomain P side) :=
        hp2.comp_contDiffOn contDiffOn_snd
      change ContDiffOn ℝ 1 (fun z : ℝ × ℝ => p₀ z.2 + s * p1 P φm φp Qm Qp E z.2 +
        s ^ 2 * (D.p2 z.2 + σ * D.delta)) (sideDomain P side)
      exact (h0.add ((contDiffOn_const (c := s)).mul h1)).add
        ((contDiffOn_const (c := s ^ 2)).mul
          (h2.add (contDiffOn_const (c := σ * D.delta))))
    have ht : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => z.2) (sideDomain P side) := contDiffOn_snd
    exact hxi.prodMk (ht.prodMk hlev)
  have hmaps : MapsTo g (sideDomain P side)
      (layerDomain side ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    intro z hz
    refine ⟨?_, hlevel z hz⟩
    cases side with
    | minus => exact xi_mem_layerDomain_minus hs hz.2
    | plus => exact xi_mem_layerDomain_plus hs hz.1
  have hQ0 : ContDiffOn ℝ 1 (fun z => D.Q0 side (xi P s z.1 z.2) z.2
      (level P φm φp Qm Qp E D σ s z.2 (p₀ z.2))) (sideDomain P side) :=
    ((L.parameter_regular side).1.of_le (by norm_num)).comp hg hmaps
  have hQ1 : ContDiffOn ℝ 1 (fun z => D.Q1 side (xi P s z.1 z.2) z.2
      (level P φm φp Qm Qp E D σ s z.2 (p₀ z.2))) (sideDomain P side) :=
    ((L.parameter_regular side).2.1.of_le (by norm_num)).comp hg hmaps
  have hQ2 : ContDiffOn ℝ 1 (fun z => D.Q2 side (xi P s z.1 z.2) z.2
      (level P φm φp Qm Qp E D σ s z.2 (p₀ z.2))) (sideDomain P side) :=
    (L.parameter_regular side).2.2.comp hg hmaps
  have hq0 : ContDiffOn ℝ 1 (fun z => D.q0 side (xi P s z.1 z.2) z.2
      (level P φm φp Qm Qp E D σ s z.2 (p₀ z.2))) (sideDomain P side) :=
    (L.q0_regular side).comp hg hmaps
  have hq1 : ContDiffOn ℝ 1 (fun z => D.q1 side σ (xi P s z.1 z.2) z.2
      (level P φm φp Qm Qp E D σ s z.2 (p₀ z.2))) (sideDomain P side) :=
    ((L.family_class side).2.2.2.2 σ hσ).joint_c1.comp hg hmaps
  have hout : ContDiffOn ℝ 1 (Function.uncurry (outer φm φp side)) (sideDomain P side) :=
    (outer_contDiffOn_three i4.toSimple side).of_le (by norm_num)
  have hreg : ContDiffOn ℝ 1 (Function.uncurry (regular1 P φm φp E side)) (sideDomain P side) :=
    regular1_contDiffOn_one_closed i4.toSimple
  change ContDiffOn ℝ 1 (fun z : ℝ × ℝ =>
    assembledSide P φm φp Qm Qp p₀ E D side σ s z.1 z.2) (sideDomain P side)
  simp only [assembledSide, regPoly]
  have hregPoly := (hout.add ((contDiffOn_const (c := s)).mul hreg)).add
    ((contDiffOn_const (c := s ^ 2)).mul hout2)
  have hQ := (hQ0.add ((contDiffOn_const (c := s)).mul hQ1)).add
    ((contDiffOn_const (c := s ^ 2)).mul hQ2)
  have hcorr := hχ.mul hQ
  have hmuTerm := (contDiffOn_const (c := σ * s ^ 2)).mul
    (hmu.add (hχ.mul (hq0.add ((contDiffOn_const (c := s)).mul hq1))))
  exact (hregPoly.add hcorr).add hmuTerm
theorem finalAssembledSide_contDiffOn_one
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (σ s : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hlevel : ∀ z ∈ sideDomain P side,
      |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s z.2 (p₀ z.2) - p₀ z.2| <
        (c4StagePack i4 fixed).r_com) :
    ContDiffOn ℝ 1 (Function.uncurry
      (assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s))
      (sideDomain P side) := by
  exact finalAssembledSide_contDiffOn_one_aux i4 fixed L side σ s hσ hs hlevel
    (finalChi_contDiffOn_one i4 fixed remaining side)
    (outer2Frozen_contDiffOn_one_closed i4.toSimple)
    ((muSide_contDiffOn_two_closed i4.toSimple side).of_le (by norm_num))
theorem finalAssembledSide_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) {Ctail κ : ℝ}
    (L : FamilyLaws P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining)
      (c4StagePack i4 fixed).r_com Ctail κ (c4StagePack i4 fixed).d_com)
    (side : Side) (σ s x t : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hs : 0 < s)
    (hx : (x, t) ∈ sideDomain P side)
    (hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com) :
    assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s x (t + P.T) =
      assembledSide P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) side σ s x t := by
  let D := finalPieces i4 fixed remaining
  have hξ : xi P s x t ∈ layerDomain side := by
    cases side with
    | minus => exact xi_mem_layerDomain_minus hs hx.2
    | plus => exact xi_mem_layerDomain_plus hs hx.1
  have hxp : P.x0 (t + P.T) = P.x0 t := i4.toInputs.h.geometry.interface_periodic t
  have hp1 : p1 P φm φp Qm Qp E (t + P.T) = p1 P φm φp Qm Qp E t :=
    (physical_first_order_of_fixed i4.toInputs fixed).periodic_level t
  have hp2 : D.p2 (t + P.T) = D.p2 t := L.p2_periodic t
  have hlevel : level P φm φp Qm Qp E D σ s (t + P.T) (p₀ (t + P.T)) =
      level P φm φp Qm Qp E D σ s t (p₀ t) := by
    simp only [Rev127ReviewPlanSecondOrder.level, hp1, hp2, i4.toSimple.tr.periodic t]
  dsimp [D] at hlevel
  have hxi : xi P s x (t + P.T) = xi P s x t := by simp only [xi, hxp]
  have hQ := L.layer_periodic side (xi P s x t) t
    (level P φm φp Qm Qp E D σ s t (p₀ t)) hξ hp
  have hout := outer_periodicT i4.toSimple side (x, t) hx
  have hreg := finalRegular1_periodic i4.toSimple side (x, t) hx
  have hout2 := (L.outer_periodic side x t hx).1
  have hmu := (L.outer_periodic side x t hx).2
  have hχ := L.cutoff_periodic side x t hx
  simp only [assembledSide, regPoly]
  rw [hlevel, hxi, hout, hreg, hout2, hmu, hχ, hQ.1, hQ.2.1, hQ.2.2.1,
    hQ.2.2.2.1, hQ.2.2.2.2 σ hσ]
theorem finalPieces_barrier_continuous
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∀ σ,
      σ ∈ ({-1, 1} : Set ℝ) →
      ContinuousOn (fun z => barrier P φm φp Qm Qp p₀ E
        (finalPieces i4 fixed remaining) σ s z.1 z.2) closedStrip := by
  obtain ⟨s₀, hs₀, hs₀E, hlevel⟩ := finalPieces_levels_half_tube i4 fixed remaining
  obtain ⟨Ctail, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed remaining hm
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs hs₀s σ hσ
  have hlevel' : ∀ side z, z ∈ sideDomain P side →
      |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s z.2 (p₀ z.2) - p₀ z.2| <
        (c4StagePack i4 fixed).r_com := by
    intro side z hz
    exact (hlevel s hs hs₀s z.2 σ hσ).trans_lt
      (half_lt_self (c4StagePack i4 fixed).pos.2.2.1)
  have hcont (side : Side) := (finalAssembledSide_contDiffOn_one i4 fixed remaining L side σ s
    hσ hs (hlevel' side)).continuousOn
  apply ContinuousOn.if (p := fun z : ℝ × ℝ => z.1 ≤ P.x0 z.2)
  · intro z hz
    have hle : z.1 ≤ P.x0 z.2 := by
      have hcl : IsClosed {z : ℝ × ℝ | z.1 ≤ P.x0 z.2} :=
        isClosed_le continuous_fst (i4.toInputs.hx.continuous.comp continuous_snd)
      have hmem : z ∈ closure {z : ℝ × ℝ | z.1 ≤ P.x0 z.2} := hz.2.1
      rwa [hcl.closure_eq] at hmem
    have heq : z.1 = P.x0 z.2 := by
      apply le_antisymm hle
      by_contra hnot
      have hlt : z.1 < P.x0 z.2 := lt_of_not_ge hnot
      have hopen : {w : ℝ × ℝ | w.1 < P.x0 w.2} ∈ 𝓝 z :=
        (isOpen_lt continuous_fst (i4.toInputs.hx.continuous.comp continuous_snd)).mem_nhds hlt
      have hi : z ∈ interior {w : ℝ × ℝ | w.1 ≤ P.x0 w.2} :=
        mem_interior_iff_mem_nhds.mpr (mem_of_superset hopen
          (fun w hw => show w.1 ≤ P.x0 w.2 from hw.le))
      exact hz.2.2 hi
    rw [heq]
    · have hm := finalAssembledSide_interface i4 fixed remaining L .minus σ s z.2 hσ
        (hlevel' .minus (P.x0 z.2, z.2) (interface_mem_left i4.toSimple z.2))
      have hp := finalAssembledSide_interface i4 fixed remaining L .plus σ s z.2 hσ
        (hlevel' .plus (P.x0 z.2, z.2) (interface_mem_right i4.toSimple z.2))
      exact hm.trans hp.symm
  · apply (hcont .minus).mono
    intro z hz
    have hcl : IsClosed {z : ℝ × ℝ | z.1 ≤ P.x0 z.2} :=
      isClosed_le continuous_fst (i4.toInputs.hx.continuous.comp continuous_snd)
    have hmem : z ∈ closure {z : ℝ × ℝ | z.1 ≤ P.x0 z.2} := hz.2
    rw [hcl.closure_eq] at hmem
    exact ⟨hz.1.1.1, hmem⟩
  · apply (hcont .plus).mono
    intro z hz
    have hcl : IsClosed {z : ℝ × ℝ | P.x0 z.2 ≤ z.1} :=
      isClosed_le (i4.toInputs.hx.continuous.comp continuous_snd) continuous_fst
    have hsub : {z : ℝ × ℝ | ¬z.1 ≤ P.x0 z.2} ⊆ {z : ℝ × ℝ | P.x0 z.2 ≤ z.1} := by
      intro w hw
      exact le_of_not_ge hw
    have hmem : z ∈ {z : ℝ × ℝ | P.x0 z.2 ≤ z.1} := by
      rw [← hcl.closure_eq]
      exact closure_mono hsub hz.2
    exact ⟨hmem, hz.1.1.2⟩
theorem finalPieces_barrier_periodic
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (hm : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∀ σ,
      σ ∈ ({-1, 1} : Set ℝ) → ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t,
      barrier P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) σ s x (t + P.T) =
        barrier P φm φp Qm Qp p₀ E (finalPieces i4 fixed remaining) σ s x t := by
  obtain ⟨s₀, hs₀, hs₀E, hlevel⟩ := finalPieces_levels_half_tube i4 fixed remaining
  obtain ⟨Ctail, κ, hC, hκ, L⟩ := finalPieces_exists_familyLaws i4 fixed remaining hm
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs hs₀s σ hσ x hx t
  have hp : |level P φm φp Qm Qp E (finalPieces i4 fixed remaining) σ s t (p₀ t) - p₀ t| <
      (c4StagePack i4 fixed).r_com :=
    (hlevel s hs hs₀s t σ hσ).trans_lt (half_lt_self (c4StagePack i4 fixed).pos.2.2.1)
  have hxp : P.x0 (t + P.T) = P.x0 t := i4.toInputs.h.geometry.interface_periodic t
  by_cases hside : x ≤ P.x0 t
  · have hxD : (x, t) ∈ sideDomain P .minus := ⟨hx.1, hside⟩
    have h := finalAssembledSide_periodic i4 fixed remaining L .minus σ s x t hσ hs hxD hp
    have hshift : x ≤ P.x0 (t + P.T) := by simpa only [hxp] using hside
    simpa only [barrier, hside, hshift, ite_true] using h
  · have hle : P.x0 t ≤ x := le_of_not_ge hside
    have hxD : (x, t) ∈ sideDomain P .plus := ⟨hle, hx.2⟩
    have h := finalAssembledSide_periodic i4 fixed remaining L .plus σ s x t hσ hs hxD hp
    have hshift : ¬x ≤ P.x0 (t + P.T) := by simpa only [hxp] using hside
    simpa only [barrier, hside, hshift, ite_false] using h
end Rev128SecondOrderBarrier
