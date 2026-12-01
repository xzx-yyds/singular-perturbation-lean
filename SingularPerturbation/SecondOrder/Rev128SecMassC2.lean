import SingularPerturbation.SecondOrder.Rev128SecHalfLineOpen
import SingularPerturbation.SecondOrder.Rev128SecMassAE
import SingularPerturbation.SecondOrder.Rev128SecP1C2Den
import SingularPerturbation.SecondOrder.Rev128SecQcandT7

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def boxSet (P : EquationData) (E : ℝ) (side : Side) : Set BoxPoint :=
  box P.stateLo P.stateHi E (sideDomain P side)
theorem boxSet_def (P : EquationData) (E : ℝ) (side : Side) :
    boxSet P E side = (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) ×ˢ Icc (0:ℝ) E := rfl
theorem mem_boxSet {l r E : ℝ} {D : Set (ℝ × ℝ)} {z : BoxPoint} :
    z ∈ box l r E D ↔ z.1.1 ∈ Icc l r ∧ z.1.2 ∈ D ∧ z.2 ∈ Icc (0:ℝ) E := by
  simp only [box, Set.mem_prod, Set.mem_Icc, and_assoc]
theorem hasFDerivWithinAt_prodInl {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y : Y} {x : X} {s : Set X} :
    HasFDerivWithinAt (fun z : X => (z, y)) (ContinuousLinearMap.inl ℝ X Y) s x := by
  have h1 : HasFDerivAt (fun z : X => (z, (0:Y))) (ContinuousLinearMap.inl ℝ X Y) x :=
    (ContinuousLinearMap.inl ℝ X Y).hasFDerivAt
  have h2 : HasFDerivAt (fun _ : X => ((0:X), y)) (0 : X →L[ℝ] X × Y) x :=
    hasFDerivAt_const (x := x) ((0:X), y)
  have h := (h1.add h2).hasFDerivWithinAt (s := s)
  have hfun : ((fun z : X => (z, (0:Y))) + fun _ : X => ((0:X), y)) = fun z : X => (z, y) := by
    funext z
    simp
  rw [hfun, add_zero] at h
  exact h
theorem hasFDerivWithinAt_prodInr {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {y : Y} {S : Set Y} :
    HasFDerivWithinAt (fun z : Y => (x, z)) (ContinuousLinearMap.inr ℝ X Y) S y := by
  have h1 : HasFDerivAt (fun z : Y => ((0:X), z)) (ContinuousLinearMap.inr ℝ X Y) y :=
    (ContinuousLinearMap.inr ℝ X Y).hasFDerivAt
  have h2 : HasFDerivAt (fun _ : Y => (x, (0:Y))) (0 : Y →L[ℝ] X × Y) y :=
    hasFDerivAt_const (x := y) (x, (0:Y))
  have h := (h2.add h1).hasFDerivWithinAt (s := S)
  have hfun : ((fun _ : Y => (x, (0:Y))) + fun z : Y => ((0:X), z)) = fun z : Y => (x, z) := by
    funext z
    simp
  rw [hfun, zero_add] at h
  exact h
theorem fderivWithin_prod_apply_fst {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {s : Set X} {S : Set Y}
    {x : X} {y : Y} (hU : UniqueDiffWithinAt ℝ s x) (hy : y ∈ S)
    (hd : DifferentiableWithinAt ℝ F (s ×ˢ S) (x, y)) (v : X) :
    (fderivWithin ℝ F (s ×ˢ S) (x, y)) (v, 0)
      = (fderivWithin ℝ (fun z : X => F (z, y)) s x) v := by
  have hL : HasFDerivWithinAt F (fderivWithin ℝ F (s ×ˢ S) (x, y)) (s ×ˢ S) (x, y) :=
    hd.hasFDerivWithinAt
  have hi : HasFDerivWithinAt (fun z : X => (z, y)) (ContinuousLinearMap.inl ℝ X Y) s x :=
    hasFDerivWithinAt_prodInl
  have hc := hL.comp (x := x) hi (fun z hz => (⟨hz, hy⟩ : (z, y) ∈ s ×ˢ S))
  have h1 : fderivWithin ℝ (fun z : X => F (z, y)) s x
      = fderivWithin ℝ F (s ×ˢ S) (x, y) ∘L ContinuousLinearMap.inl ℝ X Y := hc.fderivWithin hU
  have := congrArg (fun L : X →L[ℝ] ℝ => L v) h1
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Function.comp_def]
    using this.symm
theorem fderivWithin_prod_apply_snd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {s : Set X} {S : Set Y}
    {x : X} {y : Y} (hU : UniqueDiffWithinAt ℝ S y) (hx : x ∈ s)
    (hd : DifferentiableWithinAt ℝ F (s ×ˢ S) (x, y)) (w : Y) :
    (fderivWithin ℝ F (s ×ˢ S) (x, y)) (0, w)
      = (fderivWithin ℝ (fun z : Y => F (x, z)) S y) w := by
  have hL : HasFDerivWithinAt F (fderivWithin ℝ F (s ×ˢ S) (x, y)) (s ×ˢ S) (x, y) :=
    hd.hasFDerivWithinAt
  have hi : HasFDerivWithinAt (fun z : Y => (x, z)) (ContinuousLinearMap.inr ℝ X Y) S y :=
    hasFDerivWithinAt_prodInr
  have hc := hL.comp (x := y) hi (fun z hz => (⟨hx, hz⟩ : (x, z) ∈ s ×ˢ S))
  have h1 : fderivWithin ℝ (fun z : Y => F (x, z)) S y
      = fderivWithin ℝ F (s ×ˢ S) (x, y) ∘L ContinuousLinearMap.inr ℝ X Y := hc.fderivWithin hU
  have := congrArg (fun L : Y →L[ℝ] ℝ => L w) h1
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Function.comp_def]
    using this.symm
theorem fderivWithin_pair_apply_fst {F : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x t : ℝ}
    (hU : UniqueDiffWithinAt ℝ {z : ℝ | (z, t) ∈ D} x)
    (hd : DifferentiableWithinAt ℝ F D (x, t)) :
    (fderivWithin ℝ F D (x, t)) (1, 0)
      = derivWithin (fun z => F (z, t)) {z : ℝ | (z, t) ∈ D} x := by
  have hL : HasFDerivWithinAt F (fderivWithin ℝ F D (x, t)) D (x, t) :=
    hd.hasFDerivWithinAt
  have hi : HasFDerivWithinAt (fun z : ℝ => (z, t))
      (ContinuousLinearMap.inl ℝ ℝ ℝ) {z : ℝ | (z, t) ∈ D} x := by
    have h1 : HasFDerivAt (fun z : ℝ => (z, (0:ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt (x := x)
    have h2 : HasFDerivAt (fun _ : ℝ => ((0:ℝ), t)) (0 : ℝ →L[ℝ] ℝ × ℝ) x :=
      hasFDerivAt_const (x := x) ((0:ℝ), t)
    have h := (h1.add h2).hasFDerivWithinAt (s := {z : ℝ | (z, t) ∈ D})
    have hfun : ((fun z : ℝ => (z, (0:ℝ))) + fun _ : ℝ => ((0:ℝ), t)) = fun z : ℝ => (z, t) := by
      funext z
      simp
    rw [hfun, add_zero] at h
    exact h
  have hc := hL.comp (x := x) hi (fun z hz => hz)
  have h1 : fderivWithin ℝ (fun z : ℝ => F (z, t)) {z : ℝ | (z, t) ∈ D} x
      = (fderivWithin ℝ F D (x, t)) ∘L (ContinuousLinearMap.inl ℝ ℝ ℝ) := hc.fderivWithin hU
  have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, one_mul,
    Function.comp_def, fderivWithin_derivWithin] using this.symm
theorem uniqueDiffOn_boxSet (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    UniqueDiffOn ℝ (boxSet P E side) := by
  have hlr : P.stateLo < P.stateHi := stateLo_lt_stateHi i
  exact ((uniqueDiffOn_Icc hlr).prod (uniqueDiff_sideDomain i side)).prod
    (uniqueDiffOn_Icc i.toInputs.hE)
noncomputable def boxJet (P : EquationData) (E : ℝ) (side : Side) :
    BoxPoint → (BoxPoint →L[ℝ] ℝ) :=
  fderivWithin ℝ (full (sideA P side)) (boxSet P E side)
theorem boxJet_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (boxJet P E side) (boxSet P E side) := by
  have h4 : ContDiffOn ℝ 4 (full (sideA P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hAm4
    | plus => exact i.hAp4
  exact h4.fderivWithin (uniqueDiffOn_boxSet i side) (m := 3) (by norm_num)
noncomputable def jetUBox (P : EquationData) (E : ℝ) (side : Side) : BoxPoint → ℝ :=
  fun p => (boxJet P E side p) (((1 : ℝ), (0:ℝ), (0:ℝ)), 0)
noncomputable def jetXBox (P : EquationData) (E : ℝ) (side : Side) : BoxPoint → ℝ :=
  fun p => (boxJet P E side p) (((0 : ℝ), (1:ℝ), (0:ℝ)), 0)
noncomputable def jetEBox (P : EquationData) (E : ℝ) (side : Side) : BoxPoint → ℝ :=
  fun p => (boxJet P E side p) ((((0 : ℝ), (0:ℝ), (0:ℝ))), (1:ℝ))
theorem jetUBox_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (jetUBox P E side) (boxSet P E side) :=
  (boxJet_contDiffOn i side).clm_apply contDiffOn_const
theorem jetXBox_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (jetXBox P E side) (boxSet P E side) :=
  (boxJet_contDiffOn i side).clm_apply contDiffOn_const
theorem jetEBox_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (jetEBox P E side) (boxSet P E side) :=
  (boxJet_contDiffOn i side).clm_apply contDiffOn_const
theorem boxJet_state (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u x t e : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (hx : (x, t) ∈ sideDomain P side)
    (he : e ∈ Icc (0:ℝ) E) :
    (fderivWithin ℝ (full (sideA P side)) (boxSet P E side) ((u,(x,t)),e))
        ((((1 : ℝ), (0:ℝ), (0:ℝ))), (0:ℝ))
      = derivWithin (fun z => sideA P side z x t e) (Icc P.stateLo P.stateHi) u := by
  simp only [boxSet, box] at *
  have h4 : ContDiffOn ℝ 4 (full (sideA P side)) ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side)
      ×ˢ Icc (0:ℝ) E) := by
    cases side with
    | minus => exact i.hAm4
    | plus => exact i.hAp4
  have hd : DifferentiableWithinAt ℝ (full (sideA P side))
      ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side) ×ˢ Icc (0:ℝ) E) ((u,(x,t)),e) :=
    h4.differentiableOn (by norm_num) _ ⟨⟨hu, hx⟩, he⟩
  have hU : UniqueDiffWithinAt ℝ (Icc P.stateLo P.stateHi) u :=
    (uniqueDiffOn_Icc (stateLo_lt_stateHi i)) u hu
  have hshift : ContDiffOn ℝ 4 (fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
      (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) :=
    h4.comp (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, he⟩)
  have hd2 : DifferentiableWithinAt ℝ (fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
      (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (u, (x,t)) :=
    hshift.differentiableOn (by norm_num) _ ⟨hu, hx⟩
  have h1 : (fderivWithin ℝ (full (sideA P side))
        ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side) ×ˢ Icc (0:ℝ) E) ((u,(x,t)),e))
        ((((1 : ℝ), (0:ℝ), (0:ℝ))), (0:ℝ))
      = (fderivWithin ℝ (fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
        (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (u, (x,t)))
        (((1 : ℝ), (0:ℝ), (0:ℝ))) :=
    fderivWithin_prod_apply_fst (F := full (sideA P side))
      (s := Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (S := Icc (0:ℝ) E)
      (x := (u,(x,t))) (y := e) (by
        exact (uniqueDiffOn_Icc (stateLo_lt_stateHi i)).prod (uniqueDiff_sideDomain i side)
          (u, (x,t)) ⟨hu, hx⟩) he hd (((1 : ℝ), (0:ℝ), (0:ℝ)))
  rw [h1]
  have h2 : (fderivWithin ℝ (fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
        (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (u, (x,t)))
        (((1 : ℝ), (0:ℝ), (0:ℝ)))
      = (fderivWithin ℝ (fun z : ℝ => full (sideA P side) ((z,(x,t)), e))
        (Icc P.stateLo P.stateHi) u) (1 : ℝ) :=
    fderivWithin_prod_apply_fst (F := fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
      (s := Icc P.stateLo P.stateHi) (S := sideDomain P side) (x := u) (y := (x,t))
      hU hx hd2 (1 : ℝ)
  rw [h2, fderivWithin_derivWithin]
  simp only [full]
theorem boxJet_space (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u x t e : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (hx : (x, t) ∈ sideDomain P side)
    (he : e ∈ Icc (0:ℝ) E)
    (hUs : UniqueDiffWithinAt ℝ {z : ℝ | (z, t) ∈ sideDomain P side} x) :
    (fderivWithin ℝ (full (sideA P side)) (boxSet P E side) ((u,(x,t)),e))
        ((((0 : ℝ), (1:ℝ), (0:ℝ))), (0:ℝ))
      = derivWithin (fun z => sideA P side u z t e) {z : ℝ | (z, t) ∈ sideDomain P side} x := by
  simp only [boxSet, box] at *
  have h4 : ContDiffOn ℝ 4 (full (sideA P side)) ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side)
      ×ˢ Icc (0:ℝ) E) := by
    cases side with
    | minus => exact i.hAm4
    | plus => exact i.hAp4
  have hd : DifferentiableWithinAt ℝ (full (sideA P side))
      ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side) ×ˢ Icc (0:ℝ) E) ((u,(x,t)),e) :=
    h4.differentiableOn (by norm_num) _ ⟨⟨hu, hx⟩, he⟩
  have hUu : UniqueDiffWithinAt ℝ (Icc P.stateLo P.stateHi) u :=
    (uniqueDiffOn_Icc (stateLo_lt_stateHi i)) u hu
  have hUx : UniqueDiffWithinAt ℝ (sideDomain P side) (x, t) :=
    (uniqueDiff_sideDomain i side) (x, t) hx
  have hshift : ContDiffOn ℝ 4 (fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
      (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) :=
    h4.comp (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, he⟩)
  have hd2 : DifferentiableWithinAt ℝ (fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
      (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (u, (x,t)) :=
    hshift.differentiableOn (by norm_num) _ ⟨hu, hx⟩
  have hcomp : ContDiffOn ℝ 4 (fun z : ℝ × ℝ => full (sideA P side) ((u, z), e))
      (sideDomain P side) :=
    h4.comp ((contDiffOn_const : ContDiffOn ℝ 4 (fun _ : ℝ × ℝ => (u : ℝ)) _).prodMk
      contDiffOn_id |>.prodMk contDiffOn_const) (fun z hz => ⟨⟨hu, hz⟩, he⟩)
  have hd3 : DifferentiableWithinAt ℝ (fun z : ℝ × ℝ => full (sideA P side) ((u, z), e))
      (sideDomain P side) (x, t) := hcomp.differentiableOn (by norm_num) _ hx
  have h1 : (fderivWithin ℝ (full (sideA P side))
        ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side) ×ˢ Icc (0:ℝ) E) ((u,(x,t)),e))
        ((((0 : ℝ), (1:ℝ), (0:ℝ))), (0:ℝ))
      = (fderivWithin ℝ (fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
        (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (u, (x,t)))
        (((0 : ℝ), (1:ℝ), (0:ℝ))) :=
    fderivWithin_prod_apply_fst (F := full (sideA P side))
      (s := Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (S := Icc (0:ℝ) E)
      (x := (u,(x,t))) (y := e) (by
        exact (uniqueDiffOn_Icc (stateLo_lt_stateHi i)).prod (uniqueDiff_sideDomain i side)
          (u, (x,t)) ⟨hu, hx⟩) he hd (((0 : ℝ), (1:ℝ), (0:ℝ)))
  rw [h1]
  have h2 : (fderivWithin ℝ (fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
        (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (u, (x,t)))
        (((0 : ℝ), (1:ℝ), (0:ℝ)))
      = (fderivWithin ℝ (fun z : ℝ × ℝ => full (sideA P side) ((u, z), e))
        (sideDomain P side) (x, t)) ((1:ℝ), (0:ℝ)) :=
    fderivWithin_prod_apply_snd (F := fun z : ℝ × (ℝ × ℝ) => full (sideA P side) (z, e))
      (s := Icc P.stateLo P.stateHi) (S := sideDomain P side) (x := u) (y := (x,t))
      hUx hu hd2 ((1:ℝ), (0:ℝ))
  rw [h2]
  have h3 : (fderivWithin ℝ (fun z : ℝ × ℝ => full (sideA P side) ((u, z), e))
        (sideDomain P side) (x, t)) ((1:ℝ), (0:ℝ))
      = derivWithin (fun z : ℝ => full (sideA P side) ((u, (z,t)), e))
        {z : ℝ | (z, t) ∈ sideDomain P side} x :=
    fderivWithin_pair_apply_fst (F := fun z : ℝ × ℝ => full (sideA P side) ((u, z), e))
      (D := sideDomain P side) (x := x) (t := t) hUs hd3
  rw [h3]
  simp only [full]
theorem boxJet_eps (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u x t e : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) (hx : (x, t) ∈ sideDomain P side)
    (he : e ∈ Icc (0:ℝ) E) :
    (fderivWithin ℝ (full (sideA P side)) (boxSet P E side) ((u,(x,t)),e))
        ((((0 : ℝ), (0:ℝ), (0:ℝ))), (1:ℝ))
      = derivWithin (fun z => sideA P side u x t z) (Icc (0:ℝ) E) e := by
  simp only [boxSet, box] at *
  have h4 : ContDiffOn ℝ 4 (full (sideA P side)) ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side)
      ×ˢ Icc (0:ℝ) E) := by
    cases side with
    | minus => exact i.hAm4
    | plus => exact i.hAp4
  have hd : DifferentiableWithinAt ℝ (full (sideA P side))
      ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side) ×ˢ Icc (0:ℝ) E) ((u,(x,t)),e) :=
    h4.differentiableOn (by norm_num) _ ⟨⟨hu, hx⟩, he⟩
  have hUe : UniqueDiffWithinAt ℝ (Icc (0:ℝ) E) e :=
    (uniqueDiffOn_Icc i.toInputs.hE) e he
  have hcomp : ContDiffOn ℝ 4 (fun z : ℝ => full (sideA P side) ((u, (x,t)), z))
      (Icc (0:ℝ) E) :=
    h4.comp (contDiffOn_const.prodMk
      (contDiffOn_const : ContDiffOn ℝ 4 (fun _ : ℝ => ((x, t) : ℝ × ℝ)) _) |>.prodMk
      contDiffOn_id) (fun z hz => ⟨⟨hu, hx⟩, hz⟩)
  have hd3 : DifferentiableWithinAt ℝ (fun z : ℝ => full (sideA P side) ((u, (x,t)), z))
      (Icc (0:ℝ) E) e := hcomp.differentiableOn (by norm_num) _ he
  have hs : ((u, (x,t)) : ℝ × (ℝ × ℝ)) ∈ (Icc P.stateLo P.stateHi ×ˢ sideDomain P side) :=
    ⟨hu, hx⟩
  have h1 : (fderivWithin ℝ (full (sideA P side))
        ((Icc P.stateLo P.stateHi ×ˢ sideDomain P side) ×ˢ Icc (0:ℝ) E) ((u,(x,t)),e))
        ((((0 : ℝ), (0:ℝ), (0:ℝ))), (1:ℝ))
      = (fderivWithin ℝ (fun z : ℝ => full (sideA P side) ((u, (x,t)), z))
        (Icc (0:ℝ) E) e) (1 : ℝ) :=
    fderivWithin_prod_apply_snd (F := full (sideA P side))
      (s := Icc P.stateLo P.stateHi ×ˢ sideDomain P side) (S := Icc (0:ℝ) E)
      (x := (u,(x,t))) (y := e) hUe hs hd (1 : ℝ)
  rw [h1, fderivWithin_derivWithin]
  simp only [full]
noncomputable def outerT (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) : ℝ :=
  outer φm φp side (P.x0 t) t
theorem outerT_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (outerT P φm φp side) := by
  have hc : ContDiff ℝ 3 (fun t : ℝ => (P.x0 t, t)) :=
    i.toInputs.hx.prodMk contDiff_id
  have hmap : MapsTo (fun t : ℝ => (P.x0 t, t)) univ (sideDomain P side) := by
    intro t _
    cases side with
    | minus => exact ⟨by linarith [(i.toInputs.h.geometry.interface_inside t).1], le_rfl⟩
    | plus => exact ⟨le_rfl, (i.toInputs.h.geometry.interface_inside t).2.le⟩
  have h := (outer_contDiffOn_three i side).comp hc.contDiffOn hmap
  refine contDiffOn_univ.mp ?_
  change ContDiffOn ℝ 3 (fun t : ℝ => outer φm φp side (P.x0 t) t) univ
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
noncomputable def qT (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) :
    Field :=
  QcandField P φm φp p₀ side
theorem qT_eq (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) (x t : ℝ) :
    qT P φm φp p₀ side x t = Q0cand P φm φp side x t (p₀ t) := rfl
theorem qT_contDiffAt_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) (t : ℝ) :
    ContDiffAt ℝ 2 (fun s => qT P φm φp p₀ side x s) t := by
  have h3 := contDiffAt_Q0cand_slice i side hx t
  have hp : ContDiffAt ℝ 3 (fun s : ℝ => (s, p₀ s)) t :=
    contDiffAt_id.prodMk ((contDiff_p0 i).contDiffAt)
  have h := h3.comp (x := t) (hp.of_le (by norm_num))
  simpa only [qT, QcandField, Function.comp_def] using h.of_le (by norm_num)
theorem qT_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => qT P φm φp p₀ side x s) :=
  contDiff_iff_contDiffAt.mpr fun t => qT_contDiffAt_two i side hx t
noncomputable def psiT (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) :
    Field :=
  fun x t => familyXi (layerDomain side) (Q0cand P φm φp side) x t (p₀ t)
theorem V1xi_contDiffAt_one (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x t : ℝ} (hx : x ∈ layerDomain side) :
    ContDiffAt ℝ 1 (V1xi P φm φp p₀ side) (x, t) :=
  ContDiffAt.clm_apply
    ((V1fun_contDiffAt_two i side hx).fderiv_right (m := 1) (n := 2) (by norm_num))
    contDiffAt_const
theorem psiT_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => psiT P φm φp p₀ side x s) := by
  obtain ⟨q, q', d, r, hq, hq', hgap, hd, hr, htube, hPhi⟩ := exists_layer_tail_data (p₀ := p₀) i
  have hfun : deriv (fun s => psiT P φm φp p₀ side x s)
      = fun s => V1xi P φm φp p₀ side (x, s) := by
    funext s
    exact (V1xi_eq_psi_t (p₀ := p₀) i side hr htube (t := s) hx).symm
  have hd1 : ContDiff ℝ 1 (deriv (fun s => psiT P φm φp p₀ side x s)) := by
    rw [hfun]
    exact contDiff_iff_contDiffAt.mpr fun t => (V1xi_contDiffAt_one i side hx).comp (x := t)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hdiff : Differentiable ℝ (fun s => psiT P φm φp p₀ side x s) := fun t =>
    (familyXi_Q0cand_hasDerivAt_t (p₀ := p₀) i side hr htube hx).differentiableAt
  have key := (contDiff_succ_iff_deriv (𝕜 := ℝ) (f := fun s => psiT P φm φp p₀ side x s)
    (n := (1 : ℕ∞ω))).mpr ⟨hdiff, (by intro h; exact absurd h (by simp)), hd1⟩
  exact key
theorem psiT_contDiffAt_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) (t : ℝ) :
    ContDiffAt ℝ 2 (fun s => psiT P φm φp p₀ side x s) t :=
  (psiT_contDiff_two i side hx).contDiffAt
noncomputable def uT (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) :
    Field :=
  fun x t => outerT P φm φp side t + qT P φm φp p₀ side x t
noncomputable def ptAT (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side)
    (x t : ℝ) : BoxPoint :=
  ((uT P φm φp p₀ side x t, (P.x0 t, t)), 0)
noncomputable def ptET (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) : BoxPoint :=
  ((outerT P φm φp side t, (P.x0 t, t)), 0)
theorem uT_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => uT P φm φp p₀ side x s) :=
  ((outerT_contDiff i side).of_le (by norm_num)).add (qT_contDiff_two i side hx)
theorem ptAT_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => ptAT P φm φp p₀ side x s) :=
  (uT_contDiff_two i side hx).prodMk ((i.toInputs.hx.of_le (by norm_num)).prodMk contDiff_id)
    |>.prodMk contDiff_const
theorem ptET_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 2 (fun s => ptET P φm φp side s) :=
  ((outerT_contDiff i side).of_le (by norm_num)).prodMk
    ((i.toInputs.hx.of_le (by norm_num)).prodMk contDiff_id) |>.prodMk contDiff_const
theorem ptAT_mapsTo (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) (t : ℝ) :
    ptAT P φm φp p₀ side x t ∈ boxSet P E side := by
  have ht := i.tr.in_interval t
  have hins := i.toInputs.h.geometry.interface_inside t
  have hamp : uT P φm φp p₀ side x t ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (Q0cand_amp_mem i ht.1 ht.2 hx)
  have hmem : (P.x0 t, t) ∈ sideDomain P side := by
    cases side with
    | minus => exact ⟨by linarith [hins.1], le_rfl⟩
    | plus => exact ⟨le_rfl, hins.2.le⟩
  refine ⟨⟨hamp, ?_⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
  simpa only [ptAT] using hmem
theorem ptET_mapsTo (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    ptET P φm φp side t ∈ boxSet P E side := by
  have hins := i.toInputs.h.geometry.interface_inside t
  have hmem : (P.x0 t, t) ∈ sideDomain P side := by
    cases side with
    | minus => exact ⟨by linarith [hins.1], le_rfl⟩
    | plus => exact ⟨le_rfl, hins.2.le⟩
  have hrange : outer φm φp side (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
    range_of_side (p₀ := p₀) i side hmem
  refine ⟨⟨hrange, hmem⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
variable {side : Side}
theorem boxComp_contDiff_two {g : BoxPoint → ℝ} {f : ℝ → BoxPoint}
    (hg : ContDiffOn ℝ 2 g (boxSet P E side)) (hf : ContDiff ℝ 2 f)
    (hmap : ∀ t, f t ∈ boxSet P E side) :
    ContDiff ℝ 2 (fun s => g (f s)) := by
  have h := hg.comp (hf.contDiffOn (s := univ)) (fun s _ => hmap s)
  exact contDiffOn_univ.mp (by simpa only [Function.comp_def] using h)
theorem valA_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => full (sideA P side) (ptAT P φm φp p₀ side x s)) := by
  have h4 : ContDiffOn ℝ 4 (full (sideA P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hAm4
    | plus => exact i.hAp4
  exact boxComp_contDiff_two (h4.of_le (show (2:ℕ∞ω) ≤ 4 from by norm_num)) (ptAT_contDiff_two i side hx)
    (fun s => ptAT_mapsTo i side hx s)
theorem valAe_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 2 (fun s => full (sideA P side) (ptET P φm φp side s)) := by
  have h4 : ContDiffOn ℝ 4 (full (sideA P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hAm4
    | plus => exact i.hAp4
  exact boxComp_contDiff_two (h4.of_le (show (2:ℕ∞ω) ≤ 4 from by norm_num)) (ptET_contDiff_two i side)
    (fun s => ptET_mapsTo i side s)
theorem valF_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => full (sideF P side) (ptAT P φm φp p₀ side x s)) := by
  have h3 : ContDiffOn ℝ 3 (full (sideF P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hfm3
    | plus => exact i.hfp3
  exact boxComp_contDiff_two (h3.of_le (show (2:ℕ∞ω) ≤ 3 from by norm_num)) (ptAT_contDiff_two i side hx)
    (fun s => ptAT_mapsTo i side hx s)
theorem valFe_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 2 (fun s => full (sideF P side) (ptET P φm φp side s)) := by
  have h3 : ContDiffOn ℝ 3 (full (sideF P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hfm3
    | plus => exact i.hfp3
  exact boxComp_contDiff_two (h3.of_le (show (2:ℕ∞ω) ≤ 3 from by norm_num)) (ptET_contDiff_two i side)
    (fun s => ptET_mapsTo i side s)
theorem jetU_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => jetUBox P E side (ptAT P φm φp p₀ side x s)) :=
  boxComp_contDiff_two ((jetUBox_contDiffOn i side).of_le (by norm_num))
    (ptAT_contDiff_two i side hx) (fun s => ptAT_mapsTo i side hx s)
theorem jetX_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => jetXBox P E side (ptAT P φm φp p₀ side x s)) :=
  boxComp_contDiff_two ((jetXBox_contDiffOn i side).of_le (by norm_num))
    (ptAT_contDiff_two i side hx) (fun s => ptAT_mapsTo i side hx s)
theorem jetE_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) :
    ContDiff ℝ 2 (fun s => jetEBox P E side (ptAT P φm φp p₀ side x s)) :=
  boxComp_contDiff_two ((jetEBox_contDiffOn i side).of_le (by norm_num))
    (ptAT_contDiff_two i side hx) (fun s => ptAT_mapsTo i side hx s)
theorem outerCoeff_ne_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    full (sideA P side) (ptET P φm φp side t) ≠ 0 := by
  have hins := i.toInputs.h.geometry.interface_inside t
  have hmem : (P.x0 t, t) ∈ sideDomain P side := by
    cases side with
    | minus => exact ⟨by linarith [hins.1], le_rfl⟩
    | plus => exact ⟨le_rfl, hins.2.le⟩
  have h := sideA_ne_zero (p₀ := p₀) i side hmem
  simpa only [full, ptET, outerT] using h
noncomputable def slopeT (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) : ℝ :=
  -full (sideF P side) (ptET P φm φp side t) / full (sideA P side) (ptET P φm φp side t)
theorem slopeT_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 2 (slopeT P φm φp side) :=
  (valFe_contDiff_two i side).neg.div (valAe_contDiff_two i side)
    (fun t => outerCoeff_ne_zero i side t)
noncomputable def speedT (P : EquationData) : ℝ → ℝ := deriv P.x0
theorem speedT_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 2 (speedT P) := by
  have h3' : ContDiff ℝ (((2 : ℕ) : ℕ∞ω) + 1) P.x0 := by
    rw [show (((2 : ℕ) : ℕ∞ω) + 1) = 3 from by norm_num]
    exact i.toInputs.hx
  exact ContDiff.deriv' h3'
noncomputable def HmReg (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (E : ℝ) (side : Side)
    (corr : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (jetUBox P E side (ptAT P φm φp p₀ side x t) * (x * slopeT P φm φp side t + corr t)
      + jetXBox P E side (ptAT P φm φp p₀ side x t) * x
      + jetEBox P E side (ptAT P φm φp p₀ side x t) - speedT P t)
    * psiT P φm φp p₀ side x t
  + (full (sideA P side) (ptAT P φm φp p₀ side x t) - full (sideA P side) (ptET P φm φp side t))
      * slopeT P φm φp side t
  + (full (sideF P side) (ptAT P φm φp p₀ side x t) - full (sideF P side) (ptET P φm φp side t))
theorem HmReg_contDiff_two (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {x : ℝ} (hx : x ∈ layerDomain side) {corr : ℝ → ℝ} (hcorr : ContDiff ℝ 2 corr) :
    ContDiff ℝ 2 (fun t => HmReg P φm φp p₀ E side corr x t) := by
  have hu := jetU_contDiff_two i side hx
  have hxx := jetX_contDiff_two i side hx
  have he := jetE_contDiff_two i side hx
  have hs := slopeT_contDiff_two i side
  have hsp := speedT_contDiff_two (p₀ := p₀) i
  have hpsi := psiT_contDiff_two i side hx
  have hA := valA_contDiff_two i side hx
  have hAe := valAe_contDiff_two (p₀ := p₀) i side
  have hF := valF_contDiff_two i side hx
  have hFe := valFe_contDiff_two (p₀ := p₀) i side
  have h1 : ContDiff ℝ 2 (fun t => jetUBox P E side (ptAT P φm φp p₀ side x t)
      * (x * slopeT P φm φp side t + corr t)) :=
    hu.mul ((contDiff_const.mul hs).add hcorr)
  have h2 : ContDiff ℝ 2 (fun t => jetXBox P E side (ptAT P φm φp p₀ side x t) * x) :=
    hxx.mul contDiff_const
  have h3 : ContDiff ℝ 2 (fun t => jetUBox P E side (ptAT P φm φp p₀ side x t)
      * (x * slopeT P φm φp side t + corr t)
      + jetXBox P E side (ptAT P φm φp p₀ side x t) * x
      + jetEBox P E side (ptAT P φm φp p₀ side x t) - speedT P t) :=
    ((h1.add h2).add he).sub hsp
  have h4 : ContDiff ℝ 2 (fun t =>
      (jetUBox P E side (ptAT P φm φp p₀ side x t) * (x * slopeT P φm φp side t + corr t)
        + jetXBox P E side (ptAT P φm φp p₀ side x t) * x
        + jetEBox P E side (ptAT P φm φp p₀ side x t) - speedT P t)
      * psiT P φm φp p₀ side x t) := h3.mul hpsi
  have h5 : ContDiff ℝ 2 (fun t =>
      (full (sideA P side) (ptAT P φm φp p₀ side x t)
        - full (sideA P side) (ptET P φm φp side t)) * slopeT P φm φp side t) :=
    (hA.sub hAe).mul hs
  have h6 : ContDiff ℝ 2 (fun t =>
      full (sideF P side) (ptAT P φm φp p₀ side x t)
        - full (sideF P side) (ptET P φm φp side t)) := hF.sub hFe
  exact (h4.add h5).add h6
theorem Hm_eq_HmReg (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) {x t : ℝ} (hx : x < 0) :
    Hm P E φm Qm x t = HmReg P φm φp p₀ E .minus (Vm P E φm) x t := by
  have hins := i.toInputs.h.geometry.interface_inside t
  have he : (0:ℝ) ∈ Icc (0:ℝ) E := ⟨le_rfl, i.toInputs.hE.le⟩
  have hxmem : (P.x0 t, t) ∈ sideDomain (P := P) .minus := ⟨by linarith [hins.1], le_rfl⟩
  have hu : uT P φm φp p₀ .minus x t ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (Q0cand_amp_mem i (i.tr.in_interval t).1 (i.tr.in_interval t).2
      (show x ∈ layerDomain .minus from le_of_lt hx))
  have hU : jetUBox P E .minus (ptAT P φm φp p₀ .minus x t)
      = derivWithin (fun z => P.Am z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φm (P.x0 t) t + Q0cand P φm φp .minus x t (p₀ t)) := by
    have hkey := boxJet_state (p₀ := p₀) i .minus (u := uT P φm φp p₀ .minus x t)
      (x := P.x0 t) (t := t) (e := (0:ℝ)) hu hxmem he
    have hjet : jetUBox P E .minus (ptAT P φm φp p₀ .minus x t)
        = (fderivWithin ℝ (full (sideA P .minus)) (boxSet P E .minus)
            ((uT P φm φp p₀ .minus x t, (P.x0 t, t)), 0)) ((((1:ℝ),(0:ℝ),(0:ℝ))), (0:ℝ)) := rfl
    rw [hjet, hkey]
    simp only [uT, outerT, outer, sideA, qT, QcandField]
  have hX : jetXBox P E .minus (ptAT P φm φp p₀ .minus x t)
      = derivWithin (fun z => P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus x t (p₀ t)) z t 0)
          (Icc (-1) (P.x0 t)) (P.x0 t) := by
    have hset : {z : ℝ | (z, t) ∈ sideDomain (P := P) .minus} = Icc (-1) (P.x0 t) := by
      ext z
      simp only [sideDomain, leftClosed, Set.mem_ofPred_eq, Set.mem_Icc]
    have hUs : UniqueDiffWithinAt ℝ {z : ℝ | (z, t) ∈ sideDomain (P := P) .minus} (P.x0 t) := by
      rw [hset]
      exact (uniqueDiffOn_Icc (by linarith [hins.1])) (P.x0 t) ⟨by linarith [hins.1], le_rfl⟩
    have hkey := boxJet_space (p₀ := p₀) i .minus (u := uT P φm φp p₀ .minus x t)
      (x := P.x0 t) (t := t) (e := (0:ℝ)) hu hxmem he hUs
    have hjet : jetXBox P E .minus (ptAT P φm φp p₀ .minus x t)
        = (fderivWithin ℝ (full (sideA P .minus)) (boxSet P E .minus)
            ((uT P φm φp p₀ .minus x t, (P.x0 t, t)), 0)) ((((0:ℝ),(1:ℝ),(0:ℝ))), (0:ℝ)) := rfl
    rw [hjet, hkey, hset]
    simp only [uT, outerT, outer, sideA, qT, QcandField]
  have hE' : jetEBox P E .minus (ptAT P φm φp p₀ .minus x t)
      = derivWithin (fun z => P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus x t (p₀ t))
          (P.x0 t) t z) (Icc (0:ℝ) E) 0 := by
    have hkey := boxJet_eps (p₀ := p₀) i .minus (u := uT P φm φp p₀ .minus x t)
      (x := P.x0 t) (t := t) (e := (0:ℝ)) hu hxmem he
    have hjet : jetEBox P E .minus (ptAT P φm φp p₀ .minus x t)
        = (fderivWithin ℝ (full (sideA P .minus)) (boxSet P E .minus)
            ((uT P φm φp p₀ .minus x t, (P.x0 t, t)), 0)) ((((0:ℝ),(0:ℝ),(0:ℝ))), (1:ℝ)) := rfl
    rw [hjet, hkey]
    simp only [uT, outerT, outer, sideA, qT, QcandField]
  rw [Hm_congr_minus i q hx]
  simp only [Hm, DiplomPhysical.Pullback.WeightedSource.profileSource,
    DiplomPhysical.Pullback.LayerSourceJet.sideSource,
    DiplomPhysical.Pullback.FirstLayerSource.splitSource,
    HmReg, qT, psiT, uT, outerT, ptAT, ptET, familyXi, speedT, slopeT, full, outer,
    QcandField,
    DiplomPhysical.Pullback.LayerSourceJet.slope, layerDomain, sideA, sideF,
    leftClosed]
  simp only [← hU, ← hX, ← hE']
  have hpsi : deriv (fun z => Q0cand P φm φp .minus z t (p₀ t)) x
      = derivWithin (fun z => Q0cand P φm φp .minus z t (p₀ t)) (Iic 0) x :=
    (derivWithin_of_mem_nhds (Iic_mem_nhds hx)).symm
  have hphi : Vm P E φm t
      = correction P.Am P.fm (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
          (Function.uncurry φm) (-1) P.x0 (P.x0 t) t := rfl
  rw [hpsi, hphi]
  simp only [ptAT, uT, outerT, outer, qT, QcandField, leftClosed]
theorem Hp_eq_HpReg (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) {x t : ℝ} (hx : 0 < x) :
    Hp P E φp Qp x t = HmReg P φm φp p₀ E .plus (Vp P E φp) x t := by
  have hins := i.toInputs.h.geometry.interface_inside t
  have he : (0:ℝ) ∈ Icc (0:ℝ) E := ⟨le_rfl, i.toInputs.hE.le⟩
  have hxmem : (P.x0 t, t) ∈ sideDomain (P := P) .plus := ⟨le_rfl, hins.2.le⟩
  have hu : uT P φm φp p₀ .plus x t ∈ Icc P.stateLo P.stateHi :=
    Ioo_subset_Icc_self (Q0cand_amp_mem i (i.tr.in_interval t).1 (i.tr.in_interval t).2
      (show x ∈ layerDomain .plus from le_of_lt hx))
  have hU : jetUBox P E .plus (ptAT P φm φp p₀ .plus x t)
      = derivWithin (fun z => P.Ap z (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
          (φp (P.x0 t) t + Q0cand P φm φp .plus x t (p₀ t)) := by
    have hkey := boxJet_state (p₀ := p₀) i .plus (u := uT P φm φp p₀ .plus x t)
      (x := P.x0 t) (t := t) (e := (0:ℝ)) hu hxmem he
    have hjet : jetUBox P E .plus (ptAT P φm φp p₀ .plus x t)
        = (fderivWithin ℝ (full (sideA P .plus)) (boxSet P E .plus)
            ((uT P φm φp p₀ .plus x t, (P.x0 t, t)), 0)) ((((1:ℝ),(0:ℝ),(0:ℝ))), (0:ℝ)) := rfl
    rw [hjet, hkey]
    simp only [uT, outerT, outer, sideA, qT, QcandField]
  have hX : jetXBox P E .plus (ptAT P φm φp p₀ .plus x t)
      = derivWithin (fun z => P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus x t (p₀ t)) z t 0)
          (Icc (P.x0 t) 1) (P.x0 t) := by
    have hset : {z : ℝ | (z, t) ∈ sideDomain (P := P) .plus} = Icc (P.x0 t) 1 := by
      ext z
      simp only [sideDomain, rightClosed, Set.mem_ofPred_eq, Set.mem_Icc]
    have hUs : UniqueDiffWithinAt ℝ {z : ℝ | (z, t) ∈ sideDomain (P := P) .plus} (P.x0 t) := by
      rw [hset]
      exact (uniqueDiffOn_Icc hins.2) (P.x0 t) ⟨le_rfl, hins.2.le⟩
    have hkey := boxJet_space (p₀ := p₀) i .plus (u := uT P φm φp p₀ .plus x t)
      (x := P.x0 t) (t := t) (e := (0:ℝ)) hu hxmem he hUs
    have hjet : jetXBox P E .plus (ptAT P φm φp p₀ .plus x t)
        = (fderivWithin ℝ (full (sideA P .plus)) (boxSet P E .plus)
            ((uT P φm φp p₀ .plus x t, (P.x0 t, t)), 0)) ((((0:ℝ),(1:ℝ),(0:ℝ))), (0:ℝ)) := rfl
    rw [hjet, hkey, hset]
    simp only [uT, outerT, outer, sideA, qT, QcandField]
  have hE' : jetEBox P E .plus (ptAT P φm φp p₀ .plus x t)
      = derivWithin (fun z => P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus x t (p₀ t))
          (P.x0 t) t z) (Icc (0:ℝ) E) 0 := by
    have hkey := boxJet_eps (p₀ := p₀) i .plus (u := uT P φm φp p₀ .plus x t)
      (x := P.x0 t) (t := t) (e := (0:ℝ)) hu hxmem he
    have hjet : jetEBox P E .plus (ptAT P φm φp p₀ .plus x t)
        = (fderivWithin ℝ (full (sideA P .plus)) (boxSet P E .plus)
            ((uT P φm φp p₀ .plus x t, (P.x0 t, t)), 0)) ((((0:ℝ),(0:ℝ),(0:ℝ))), (1:ℝ)) := rfl
    rw [hjet, hkey]
    simp only [uT, outerT, outer, sideA, qT, QcandField]
  rw [Hp_congr_plus i q hx]
  simp only [Hp, DiplomPhysical.Pullback.WeightedSource.profileSource,
    DiplomPhysical.Pullback.LayerSourceJet.sideSource,
    DiplomPhysical.Pullback.FirstLayerSource.splitSource,
    HmReg, qT, psiT, uT, outerT, ptAT, ptET, familyXi, speedT, slopeT, full, outer,
    QcandField,
    DiplomPhysical.Pullback.LayerSourceJet.slope, layerDomain, sideA, sideF,
    rightClosed]
  simp only [← hU, ← hX, ← hE']
  have hpsi : deriv (fun z => Q0cand P φm φp .plus z t (p₀ t)) x
      = derivWithin (fun z => Q0cand P φm φp .plus z t (p₀ t)) (Ici 0) x :=
    (derivWithin_of_mem_nhds (Ici_mem_nhds hx)).symm
  have hphi : Vp P E φp t
      = correction P.Ap P.fp (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
          (Function.uncurry φp) 1 P.x0 (P.x0 t) t := rfl
  rw [hpsi, hphi]
  simp only [ptAT, uT, outerT, outer, qT, QcandField, rightClosed]
theorem massM_c2_of_reg (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) {C : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hmeas0 : ∀ t, AEStronglyMeasurable
      (fun x => HmReg P φm φp p₀ E .minus (Vm P E φm) x t) (volume.restrict (Iio 0)))
    (hmeas1 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 1 (fun s => HmReg P φm φp p₀ E .minus (Vm P E φm) x s) t)
      (volume.restrict (Iio 0)))
    (hmeas2 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 2 (fun s => HmReg P φm φp p₀ E .minus (Vm P E φm) x s) t)
      (volume.restrict (Iio 0)))
    (hbd0 : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |HmReg P φm φp p₀ E .minus (Vm P E φm) x t| ≤ C 0 * Real.exp (-κ * |x|))
    (hcd : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      ContDiffAt ℝ 2 (fun t => HmReg P φm φp p₀ E .minus (Vm P E φm) x t) t)
    (hbd1 : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |deriv (fun s => HmReg P φm φp p₀ E .minus (Vm P E φm) x s) t|
        ≤ C 1 * Real.exp (-κ * |x|))
    (hbd2 : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |deriv (fun s => deriv (fun u => HmReg P φm φp p₀ E .minus (Vm P E φm) x u) s) t|
        ≤ C 2 * Real.exp (-κ * |x|)) :
    ContDiff ℝ 2 (fun t => massM (Hm P E φm Qm) t) := by
  have hfun : (fun t => massM (Hm P E φm Qm) t)
      = fun t => ∫ x in Iio (0 : ℝ), HmReg P φm φp p₀ E .minus (Vm P E φm) x t := by
    funext t
    rw [massM_eq_integral_Iio]
    exact setIntegral_congr_fun measurableSet_Iio (fun x hx => Hm_eq_HmReg i q hx)
  rw [hfun]
  exact contDiff_iff_contDiffAt.mpr fun t =>
    contDiffAt_two_integral_Iio (G := fun x s => HmReg P φm φp p₀ E .minus (Vm P E φm) x s)
      hκ hmeas0 hmeas1 hmeas2 hbd0 hcd hbd1 hbd2
theorem massP_c2_of_reg (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) {C : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hmeas0 : ∀ t, AEStronglyMeasurable
      (fun x => HmReg P φm φp p₀ E .plus (Vp P E φp) x t) (volume.restrict (Ioi 0)))
    (hmeas1 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 1 (fun s => HmReg P φm φp p₀ E .plus (Vp P E φp) x s) t)
      (volume.restrict (Ioi 0)))
    (hmeas2 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 2 (fun s => HmReg P φm φp p₀ E .plus (Vp P E φp) x s) t)
      (volume.restrict (Ioi 0)))
    (hbd0 : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |HmReg P φm φp p₀ E .plus (Vp P E φp) x t| ≤ C 0 * Real.exp (-κ * |x|))
    (hcd : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      ContDiffAt ℝ 2 (fun t => HmReg P φm φp p₀ E .plus (Vp P E φp) x t) t)
    (hbd1 : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |deriv (fun s => HmReg P φm φp p₀ E .plus (Vp P E φp) x s) t|
        ≤ C 1 * Real.exp (-κ * |x|))
    (hbd2 : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |deriv (fun s => deriv (fun u => HmReg P φm φp p₀ E .plus (Vp P E φp) x u) s) t|
        ≤ C 2 * Real.exp (-κ * |x|)) :
    ContDiff ℝ 2 (fun t => massP (Hp P E φp Qp) t) := by
  have hfun : (fun t => massP (Hp P E φp Qp) t)
      = fun t => ∫ x in Ioi (0 : ℝ), HmReg P φm φp p₀ E .plus (Vp P E φp) x t := by
    funext t
    rw [massP_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => Hp_eq_HpReg i q hx)
  rw [hfun]
  exact contDiff_iff_contDiffAt.mpr fun t =>
    contDiffAt_two_integral_Ioi (G := fun x s => HmReg P φm φp p₀ E .plus (Vp P E φp) x s)
      hκ hmeas0 hmeas1 hmeas2 hbd0 hcd hbd1 hbd2
theorem p1_c2_of_reg (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) {Cm Cp : ℕ → ℝ} {κm κp : ℝ} (hκm : 0 < κm) (hκp : 0 < κp)
    (hm0 : ∀ t, AEStronglyMeasurable
      (fun x => HmReg P φm φp p₀ E .minus (Vm P E φm) x t) (volume.restrict (Iio 0)))
    (hm1 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 1 (fun s => HmReg P φm φp p₀ E .minus (Vm P E φm) x s) t)
      (volume.restrict (Iio 0)))
    (hm2 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 2 (fun s => HmReg P φm φp p₀ E .minus (Vm P E φm) x s) t)
      (volume.restrict (Iio 0)))
    (hmb0 : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |HmReg P φm φp p₀ E .minus (Vm P E φm) x t| ≤ Cm 0 * Real.exp (-κm * |x|))
    (hmcd : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      ContDiffAt ℝ 2 (fun t => HmReg P φm φp p₀ E .minus (Vm P E φm) x t) t)
    (hmb1 : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |deriv (fun s => HmReg P φm φp p₀ E .minus (Vm P E φm) x s) t|
        ≤ Cm 1 * Real.exp (-κm * |x|))
    (hmb2 : ∀ x ∈ Iio (0 : ℝ), ∀ t,
      |deriv (fun s => deriv (fun u => HmReg P φm φp p₀ E .minus (Vm P E φm) x u) s) t|
        ≤ Cm 2 * Real.exp (-κm * |x|))
    (hp0 : ∀ t, AEStronglyMeasurable
      (fun x => HmReg P φm φp p₀ E .plus (Vp P E φp) x t) (volume.restrict (Ioi 0)))
    (hp1 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 1 (fun s => HmReg P φm φp p₀ E .plus (Vp P E φp) x s) t)
      (volume.restrict (Ioi 0)))
    (hp2 : ∀ t, AEStronglyMeasurable
      (fun x => iteratedFDeriv ℝ 2 (fun s => HmReg P φm φp p₀ E .plus (Vp P E φp) x s) t)
      (volume.restrict (Ioi 0)))
    (hpb0 : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |HmReg P φm φp p₀ E .plus (Vp P E φp) x t| ≤ Cp 0 * Real.exp (-κp * |x|))
    (hpcd : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      ContDiffAt ℝ 2 (fun t => HmReg P φm φp p₀ E .plus (Vp P E φp) x t) t)
    (hpb1 : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |deriv (fun s => HmReg P φm φp p₀ E .plus (Vp P E φp) x s) t|
        ≤ Cp 1 * Real.exp (-κp * |x|))
    (hpb2 : ∀ x ∈ Ioi (0 : ℝ), ∀ t,
      |deriv (fun s => deriv (fun u => HmReg P φm φp p₀ E .plus (Vp P E φp) x u) s) t|
        ≤ Cp 2 * Real.exp (-κp * |x|)) :
    ContDiff ℝ 2 (p1 P φm φp Qm Qp E) :=
  p1_c2_of_massC2 (p₀ := p₀) i q
    (massM_c2_of_reg i q hκm hm0 hm1 hm2 hmb0 hmcd hmb1 hmb2)
    (massP_c2_of_reg i q hκp hp0 hp1 hp2 hpb0 hpcd hpb1 hpb2)
end Rev128SecondOrderBarrier
