import SingularPerturbation.SecondOrder.Rev128SecQ1FreeFlux
import SingularPerturbation.SecondOrder.Rev128SecQ1FreeJets
import SingularPerturbation.SecondOrder.Rev128SecQ2Class

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.HalfLineResponse DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20 FreeQ1
noncomputable def q2Tube {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) : Tube P φm φp p₀ where
  q := (c4StagePack i4 fixed).q
  q' := (c4StagePack i4 fixed).q'
  d := (c4StagePack i4 fixed).d_com
  r := (c4StagePack i4 fixed).r_com
  hq := (c4StagePack i4 fixed).pos.1
  hq' := (c4StagePack i4 fixed).pos.2.1
  hd := (c4StagePack i4 fixed).pos.2.2.2.1
  gap := (c4StagePack i4 fixed).gap
  phase := (instLaws i4 fixed remaining).tube_inside
  phi0 := (instLaws i4 fixed remaining).Phi0_lower
theorem q2Tube_rad {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    (q2Tube i4 fixed remaining).rad = (c4StagePack i4 fixed).r_com := by
  exact min_eq_left (c4StagePack i4 fixed).radius_le
theorem familyT_hestenesExt {h : ℝ → (ℝ × ℝ) → ℝ}
    (side : Side) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) :
    familyT (fun x t v => hestenesExt side h (x, (t, v))) ξ t p =
      familyT (fun x t v => h x (t, v)) ξ t p := by
  unfold familyT
  congr 1
  funext s
  exact hestenesExt_eq_on side _ hξ
theorem familyP_hestenesExt {h : ℝ → (ℝ × ℝ) → ℝ}
    (side : Side) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) :
    familyP (fun x t v => hestenesExt side h (x, (t, v))) ξ t p =
      familyP (fun x t v => h x (t, v)) ξ t p := by
  unfold familyP
  congr 1
  funext s
  exact hestenesExt_eq_on side _ hξ
namespace FreeQ2
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
variable (remaining : Pieces) (s : Side)
local notation "T" => q2Tube i4 fixed remaining
local notation "D" => instPieces i4 fixed remaining
local notation "Fo" => (fun z : X => q2SourceExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
  (E := E) D s (reflX s z))
local notation "G" => (fun z : X => orient s 1 * q2AccExt (P := P) (φm := φm) (φp := φp)
  (p₀ := p₀) (E := E) D s (reflX s z))
local notation "Y" => (fun z : X => q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
  (E := E) D s (reflX s z))
local notation "d2" => (fun z : X => q2Bnd (P := P) (φm := φm) (φp := φp) (E := E)
  s (Prod.fst (Prod.snd z)))
local notation "bo" => (FreeQ1.b P φm φp s)
local notation "L" => (fun z : X => bo z * Y z + G z)
private theorem hp' {t p : ℝ} (hp : |p - p₀ t| < (q2Tube i4 fixed remaining).rad) :
    |p - p₀ t| < (c4StagePack i4 fixed).r_com := by
  rwa [q2Tube_rad] at hp
theorem Fo_eq (z : X) (hz : z ∈ ODom T) :
    Fo z = q2OutSrc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s z.1 z.2 := by
  exact q2SourceExt_eq D s (orient_mem s hz.1)
theorem Y_eq (z : X) (hz : z ∈ ODom T) :
    Y z = q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s
      (orient s z.1) z.2.1 z.2.2 := by
  exact q2candExt_eq D s (orient_mem s hz.1)
theorem G_eq (z : X) (hz : z ∈ ODom T) :
    G z = orient s 1 * q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      D s z.2.1 z.2.2 (orient s z.1) := by
  rw [show G z = orient s 1 * q2AccExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    D s (reflX s z) from rfl, q2AccExt_eq D s (orient_mem s hz.1)]
  rfl
include i4 in
theorem Fo_cd (z : X) (hz : z ∈ ODom T) : ContDiffAt ℝ 1 Fo z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have h : ContDiffAt ℝ 1 (q2SourceExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      D s) (reflX s z) :=
    (c4StagePack_q2SourceExt_contDiffOn i4 fixed remaining s).contDiffAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)
  exact h.comp z (refl_cd s 1).contDiffAt
include i4 in
theorem Y_cd (z : X) (hz : z ∈ ODom T) : ContDiffAt ℝ 1 Y z := by
  have h : ContDiffAt ℝ 1 (q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      D s) (reflX s z) :=
    c4StagePack_q2candExt_contDiffAt i4 fixed remaining s
      (orient_mem s hz.1) (hp' i4 fixed remaining hz.2)
  exact h.comp z (refl_cd s 1).contDiffAt
include i4 in
theorem G_cd (z : X) (hz : z ∈ ODom T) : ContDiffAt ℝ 1 G z := by
  have h : ContDiffAt ℝ 1 (fun y => orient s 1 * q2AccExt (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (E := E) D s y) (reflX s z) :=
    (contDiffAt_const (c := orient s 1)).mul
      (c4StagePack_q2AccExt_contDiffAt i4 fixed remaining s (hp' i4 fixed remaining hz.2))
  exact h.comp z (refl_cd s 1).contDiffAt
include i4 in
theorem dd_cd (z : X) : ContDiffAt ℝ 1 d2 z := by
  have h : ContDiff ℝ 1 (fun z : X => d2 z) :=
    (outer2Frozen_trace_contDiff (P := P) (side := s) i4.toSimple).neg.comp
      (contDiff_fst.comp contDiff_snd)
  exact h.contDiffAt
include i4 in
theorem L_cd (z : X) (hz : z ∈ ODom T) : ContDiffAt ℝ 1 L z := by
  exact (((FreeQ1.b_cd T i4.toSimple s hz.1 hz.2).of_le (by norm_num)).mul
    (Y_cd i4 fixed remaining s z hz)).add (G_cd i4 fixed remaining s z hz)
theorem src_decay : Decay T Fo := by
  obtain ⟨B, k, hB, hk, h⟩ := c4StagePack_exists_q2Source_tail3 i4 fixed remaining
  refine ⟨B, k, hB.le, hk, fun z hz => ?_⟩
  rw [Fo_eq i4 fixed remaining s z hz]
  have hb := (h s (orient s z.1) z.2.1 z.2.2 (orient_mem s hz.1)
    (hp' i4 fixed remaining hz.2)).1
  simpa only [q2OutSrc, q2Src, orient_abs, abs_of_nonneg (mem_Ici.mp hz.1)] using hb
theorem src_jet_eq (θ : Par) (z : X) (hz : z ∈ ODom T) :
    jpar θ Fo z = (match θ with
      | .time => familyT (q2Source P φm φp p₀ E D s) (orient s z.1) z.2.1 z.2.2
      | .level => familyP (q2Source P φm φp p₀ E D s) (orient s z.1) z.2.1 z.2.2) := by
  have hc : Germ T 1 Fo := fun w hw => Fo_cd i4 fixed remaining s w hw
  have hh := hc.along θ z hz |>.deriv
  cases θ with
  | time =>
      rw [← hh]
      simpa only [q2SourceExt, reflX, Par.line, Par.val, familyT, q2Src] using
        familyT_hestenesExt (h := fun x w => q2Src (P := P) (φm := φm) (φp := φp)
          (p₀ := p₀) (E := E) D s w.2 x w.1) s (orient_mem s hz.1)
  | level =>
      rw [← hh]
      simpa only [q2SourceExt, reflX, Par.line, Par.val, familyP, q2Src] using
        familyP_hestenesExt (h := fun x w => q2Src (P := P) (φm := φm) (φp := φp)
          (p₀ := p₀) (E := E) D s w.2 x w.1) s (orient_mem s hz.1)
theorem src_decay1 (θ : Par) : Decay T (jpar θ Fo) := by
  obtain ⟨B, k, hB, hk, h⟩ := c4StagePack_exists_q2Source_tail3 i4 fixed remaining
  refine ⟨B, k, hB.le, hk, fun z hz => ?_⟩
  rw [src_jet_eq i4 fixed remaining s θ z hz]
  have hb := (h s (orient s z.1) z.2.1 z.2.2 (orient_mem s hz.1)
    (hp' i4 fixed remaining hz.2)).2
  cases θ with
  | time => simpa only [orient_abs, abs_of_nonneg (mem_Ici.mp hz.1)] using hb.1
  | level => simpa only [orient_abs, abs_of_nonneg (mem_Ici.mp hz.1)] using hb.2
theorem acc_tail (z : X) (hz : z ∈ ODom T) : G z = tailX Fo z := by
  obtain ⟨B, k, hB, hk, hbd⟩ := src_decay i4 fixed remaining s
  have hc : ContinuousOn (fun y => Fo (y, z.2)) (Ici 0) := by
    intro y hy
    exact ((Fo_cd i4 fixed remaining s (y, z.2) ⟨hy, hz.2⟩).continuousAt.comp
      (f := fun y : ℝ => (y, z.2)) (by fun_prop)).continuousWithinAt
  have hb : ∀ y ≥ 0, |Fo (y, z.2)| ≤ B * Real.exp (-k * y) := by
    intro y hy
    exact hbd (y, z.2) ⟨hy, hz.2⟩
  have he := intervalIntegral.integral_interval_add_Ioi
    (tail_integrable hc hk hb (le_refl 0)) (tail_integrable hc hk hb hz.1)
  have hFo : ∀ y ≥ 0, Fo (y, z.2) = q2OutSrc (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) D s y z.2 := fun y hy => Fo_eq i4 fixed remaining s (y, z.2) ⟨hy, hz.2⟩
  have he0 : (∫ y in (0 : ℝ)..z.1, q2OutSrc (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) D s y z.2) +
      (∫ y in Ioi z.1, q2OutSrc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        D s y z.2) = ∫ y in Ioi (0 : ℝ), q2OutSrc (P := P) (φm := φm) (φp := φp)
        (p₀ := p₀) (E := E) D s y z.2 := by
    rw [← intervalIntegral.integral_congr (fun y hy => hFo y ((uIcc_of_le (mem_Ici.mp hz.1)) ▸ hy).1),
      ← setIntegral_congr_fun measurableSet_Ioi (fun y hy => hFo y (hz.1.trans hy.le)),
      ← setIntegral_congr_fun measurableSet_Ioi (fun y hy => hFo y hy.le)]
    exact he
  have htail : tailX Fo z = tailX (fun z : X => q2OutSrc (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) D s z.1 z.2) z := by
    exact congrArg (fun r : ℝ => -r)
      (setIntegral_congr_fun measurableSet_Ioi (fun y hy => hFo y (hz.1.trans hy.le)))
  rw [G_eq i4 fixed remaining s z hz, htail]
  cases s with
  | plus =>
      simp only [orient, one_mul, q2Acc, q2Mass, tailX, tailFlux, q2OutSrc] at he0 ⊢
      linarith
  | minus =>
      have er1 : (∫ y in (0 : ℝ)..z.1, q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
          (E := E) D .minus z.2.2 (-y) z.2.1) =
          ∫ y in -z.1..0, q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .minus z.2.2 y z.2.1 :=
        by
          have h : (∫ y in (0 : ℝ)..z.1, q2Src (P := P) (φm := φm) (φp := φp)
              (p₀ := p₀) (E := E) D .minus z.2.2 (-y) z.2.1) =
              ∫ y in -z.1..-0, q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
                D .minus z.2.2 y z.2.1 :=
            intervalIntegral.integral_comp_neg (a := 0) (b := z.1)
              (f := fun y => q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
                D .minus z.2.2 y z.2.1)
          rw [neg_zero] at h
          exact h
      have er2 : (∫ y in Ioi (0 : ℝ), q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
          (E := E) D .minus z.2.2 (-y) z.2.1) =
          ∫ y in Iic (0 : ℝ), q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .minus z.2.2 y z.2.1 := by
        have h := integral_comp_neg_Ioi (E := ℝ) 0
          (fun y => q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .minus z.2.2 y z.2.1)
        rw [neg_zero] at h
        exact h
      simp only [orient, q2Acc, q2Mass, tailX, tailFlux, q2OutSrc] at he0 ⊢
      rw [er1, er2] at he0
      rw [intervalIntegral.integral_symm]
      linarith
theorem flux_tails (θ : Par) : Decay T G ∧ Decay T (jpar θ G) := by
  have h0 : ∀ z ∈ ODom T, G z = tailX Fo z := acc_tail i4 fixed remaining s
  have e : ∀ z ∈ ODom T, jpar θ G z = tailX (jpar θ Fo) z := by
    intro z hz
    have hc : Germ T 1 G := fun w hw => G_cd i4 fixed remaining s w hw
    apply (hc.along θ z hz).deriv.symm.trans
    have ev : (fun u => G (θ.line z u)) =ᶠ[𝓝 (θ.val z)] fun u => tailX Fo (θ.line z u) :=
      (FreeQ1.near_out T i4.toSimple θ hz).mono (fun u hu => h0 _ hu)
    exact ev.deriv_eq.trans ((FreeQ1.tail_has T i4.toSimple θ
      (fun w hw => Fo_cd i4 fixed remaining s w hw) (src_decay i4 fixed remaining s)
      (src_decay1 i4 fixed remaining s θ) hz).deriv)
  exact ⟨(src_decay i4 fixed remaining s).flux.congr (fun z hz => (h0 z hz).symm),
    (src_decay1 i4 fixed remaining s θ).flux.congr (fun z hz => (e z hz).symm)⟩
theorem response_deriv {x : ℝ} {v : V2}
    (hx : 0 ≤ x) (hv : v ∈ parameterDomain p₀ (q2Tube i4 fixed remaining).rad) :
    HasDerivWithinAt (fun y => Y (y, v)) (L (x, v)) (Ici 0) x := by
  have h := c4StagePack_q2cand_hasDerivWithinAt_xi i4 fixed remaining s
    (ξ := orient s x) (t := v.1) (p := v.2) (orient_mem s hx) (hp' i4 fixed remaining hv)
  have hy : ∀ y ≥ 0, Y (y, v) = q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) D s (orient s y) v.1 v.2 := fun y hy => Y_eq i4 fixed remaining s (y, v) ⟨hy, hv⟩
  have hG := G_eq i4 fixed remaining s (x, v) ⟨hx, hv⟩
  cases s with
  | plus =>
      have h' := h.congr hy (hy x hx)
      have hval : q2Coef (P := P) (φm := φm) (φp := φp) .plus v.2 x v.1 *
          q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D .plus x v.1 v.2 +
          q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D .plus v.1 v.2 x =
          FreeQ1.b P φm φp .plus (x, v) * q2candExt (P := P) (φm := φm) (φp := φp)
            (p₀ := p₀) (E := E) D .plus (reflX .plus (x, v)) +
          1 * q2AccExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .plus (reflX .plus (x, v)) := by
        have hY : q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          D .plus (reflX .plus (x, v)) =
          q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .plus x v.1 v.2 := Y_eq i4 fixed remaining .plus (x, v) ⟨hx, hv⟩
        have hG' : 1 * q2AccExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .plus (reflX .plus (x, v)) =
            1 * q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
              D .plus v.1 v.2 x := hG
        rw [hY, hG']
        simp only [q2Coef, FreeQ1.b, layerA, pack, reflX, phiA, outerT, orient]
        ring
      apply h'.congr_deriv
      exact hval
  | minus =>
      have H := h.comp x ((hasDerivAt_id x).neg.hasDerivWithinAt)
        (fun y hy => neg_nonpos.mpr (mem_Ici.mp hy))
      have h' := H.congr hy (hy x hx)
      apply h'.congr_deriv
      have hY : q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          D .minus (reflX .minus (x, v)) =
          q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .minus (-x) v.1 v.2 :=
        Y_eq i4 fixed remaining .minus (x, v) ⟨hx, hv⟩
      have hG' : -1 * q2AccExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
          (E := E) D .minus (reflX .minus (x, v)) =
          orient .minus 1 * q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .minus v.1 v.2 (-x) := hG
      change (q2Coef (P := P) (φm := φm) (φp := φp) .minus v.2 (-x) v.1 *
          q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            D .minus (-x) v.1 v.2 + q2Acc (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
            (E := E) D .minus v.1 v.2 (-x)) * -1 =
        FreeQ1.b P φm φp .minus (x, v) * q2candExt (P := P) (φm := φm) (φp := φp)
          (p₀ := p₀) (E := E) D .minus (reflX .minus (x, v)) +
        -1 * q2AccExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          D .minus (reflX .minus (x, v))
      rw [hY, hG']
      simp only [q2Coef, FreeQ1.b, layerA, pack, reflX, phiA, outerT, orient, mul_comm]
      ring
theorem Y_volterra : Volterra T Y d2 L := by
  rintro ⟨x, v⟩ ⟨hx, hv⟩
  have cy : ContinuousOn (fun y => Y (y, v)) (Ici 0) := by
    intro y hy
    exact ((Y_cd i4 fixed remaining s (y, v) ⟨hy, hv⟩).continuousAt.comp
      (f := fun y : ℝ => (y, v)) (by fun_prop)).continuousWithinAt
  have cl : ContinuousOn (fun y => L (y, v)) (Ici 0) := by
    intro y hy
    exact ((L_cd i4 fixed remaining s (y, v) ⟨hy, hv⟩).continuousAt.comp
      (f := fun y : ℝ => (y, v)) (by fun_prop)).continuousWithinAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := x) hx
    (cy.mono fun _ h => h.1)
    (fun y hy => (response_deriv i4 fixed remaining s hy.1.le hv).hasDerivAt (Ici_mem_nhds hy.1))
    (cl.mono (fun y hy => (show 0 ≤ y from ((uIcc_of_le (mem_Ici.mp hx)) ▸ hy : y ∈ Icc 0 x).1))).intervalIntegrable
  change Y (x, v) = d2 (0, v) + ∫ y in (0 : ℝ)..x, L (y, v)
  rw [H]
  have h0 : Y (0, v) = d2 (0, v) := by
    rw [Y_eq i4 fixed remaining s (0, v) ⟨(show (0 : ℝ) ≤ 0 from le_rfl), hv⟩]
    have hb := c4StagePack_q2cand_boundary i4 fixed remaining s (hp' i4 fixed remaining hv)
    have hz : orient s (0 : ℝ) = 0 := by cases s <;> simp [orient]
    rw [hz]
    exact hb
  rw [h0]
  ring
theorem boundary_bounds (θ : Par) : OutBound T d2 ∧ OutBound T (jpar θ d2) := by
  have hper : Function.Periodic (q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) s) P.T := by
    intro t
    exact congrArg Neg.neg (inst_outer2_periodic i4 fixed remaining s t)
  have hc : ContDiff ℝ 1 (q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) s) :=
    (outer2Frozen_trace_contDiff (P := P) (side := s) i4.toSimple).neg
  obtain ⟨D0, hD0, b0⟩ := abs_bound_of_contDiff_periodic i4.toInputs.h.geometry.period_pos
    (by norm_num) hc hper
  have hper' : Function.Periodic (deriv (q2Bnd (P := P) (φm := φm) (φp := φp) (E := E) s)) P.T :=
    periodic_deriv hper
  obtain ⟨D1, hD1, b1⟩ := DiplomPhysical.Pullback.WeightedSource.bounded_phase
    i4.toInputs.h.geometry.period_pos (hc.deriv' (n := 0)).continuous hper'
  refine ⟨⟨D0, hD0, fun z _ => b0 z.2.1⟩, ?_⟩
  cases θ with
  | time =>
      refine ⟨D1, hD1, fun z hz => ?_⟩
      have hc : Germ T 1 d2 := fun w _ => dd_cd i4 s w
      have hh := hc.along .time z hz |>.deriv
      rw [← hh]
      exact b1 z.2.1
  | level =>
      refine ⟨0, le_rfl, fun z hz => ?_⟩
      have hc : Germ T 1 d2 := fun w _ => dd_cd i4 s w
      have hh := hc.along .level z hz |>.deriv
      rw [← hh]
      simp [Par.line, Par.val]
theorem decVol {V d h H : X → ℝ} (w : Volterra T V d h) (g : Germ T 0 h) (cH : Germ T 0 H)
    (e : ∀ z ∈ ODom T, h z = bo z * V z + H z) (bd : OutBound T d) (bH : Decay T H) : Decay T V := by
  apply FreeQ1.ivp_decay T i4.toSimple s (H := H) _ (fun _ hv => cH.slice T hv) _ bH
  · intro v hv x hx
    rw [← e (x, v) ⟨hx, hv⟩]
    exact w.dx T (fun _ hv => g.slice T hv) hx hv
  · obtain ⟨D0, hD0, b⟩ := bd
    refine ⟨D0, hD0, fun z hz => ?_⟩
    change |V (0, z.2)| ≤ D0
    rw [w.zero T hz.2]
    exact b _ ⟨show (0 : ℝ) ≤ 0 from le_rfl, hz.2⟩
theorem value_decay : Decay T Y := by
  exact decVol i4 fixed remaining s (Y_volterra i4 fixed remaining s)
    (fun z hz => (L_cd i4 fixed remaining s z hz).of_le (by norm_num))
    (fun z hz => (G_cd i4 fixed remaining s z hz).of_le (by norm_num))
    (fun _ _ => rfl) (boundary_bounds i4 fixed remaining s .time).1
    (flux_tails i4 fixed remaining s .time).1
theorem first_decay (θ : Par) : Decay T (jpar θ Y) := by
  let J1 := fun z : X => jpar θ bo z * Y z + jpar θ G z
  have w := (Y_volterra i4 fixed remaining s).par T i4.toSimple
    (fun z hz => Y_cd i4 fixed remaining s z hz)
    (fun z _ => dd_cd i4 s z)
    (fun z hz => L_cd i4 fixed remaining s z hz) θ
  have c1 : Germ T 0 J1 := by
    intro z hz
    have hb : Germ T 3 bo := fun w hw => FreeQ1.b_cd T i4.toSimple s hw.1 hw.2
    have hg : Germ T 1 G := fun w hw => G_cd i4 fixed remaining s w hw
    exact ((((hb.dir θ.vec z hz).of_le (m := 0) (by norm_num)).mul
      ((Y_cd i4 fixed remaining s z hz).of_le (m := 0) (by norm_num))).add
      (hg.dir θ.vec z hz))
  have e1 : ∀ z ∈ ODom T, jpar θ L z = bo z * jpar θ Y z + J1 z := by
    intro z hz
    rw [Germ.prodDir θ (fun w hw => (FreeQ1.b_cd T i4.toSimple s hw.1 hw.2).of_le (by norm_num))
      (fun w hw => Y_cd i4 fixed remaining s w hw) (fun w hw => G_cd i4 fixed remaining s w hw) hz]
    ring
  have hL : Germ T 1 L := fun z hz => L_cd i4 fixed remaining s z hz
  apply decVol i4 fixed remaining s w (fun z hz => (hL.dir θ.vec z hz).of_le
    (by norm_num)) (fun z hz => (c1 z hz).of_le (by norm_num)) e1
    (boundary_bounds i4 fixed remaining s θ).2
  exact ((value_decay i4 fixed remaining s).um (FreeQ1.coef_bounds T i4.toSimple s θ θ).2.1).add
    (flux_tails i4 fixed remaining s θ).2
end FreeQ2
end Rev128SecondOrderBarrier
