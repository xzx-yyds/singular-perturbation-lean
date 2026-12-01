import SingularPerturbation.SecondOrder.Rev128SecQ1BarClass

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
namespace FreeQ1Bar
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
variable (remaining : Pieces) (s : Side) (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ))
local notation "T" => q2Tube i4 fixed remaining
local notation "D" => c4StagePiecesQ2P2 i4 fixed remaining
local notation "qq" => (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
  (p₀ := p₀) (E := E) D s σ)
local notation "Fo" => (fun z : X => q1SourceExt (P := P) (φm := φm) (φp := φp)
  (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D s σ (reflX s z))
local notation "G" => (fun z : X => orient s 1 * q1AccExt (P := P) (φm := φm) (φp := φp)
  (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D s σ (reflX s z))
local notation "Y" => (fun z : X => q1candExt (P := P) (φm := φm) (φp := φp)
  (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D s σ (reflX s z))
local notation "bo" => (FreeQ1.b P φm φp s)
noncomputable def q1L (z : X) : ℝ :=
  FreeQ1.b P φm φp s z * Y z + G z
private theorem hp' {t p : ℝ} (hp : |p - p₀ t| < (q2Tube i4 fixed remaining).rad) :
    |p - p₀ t| < (c4StagePack i4 fixed).r_com := by
  rwa [q2Tube_rad] at hp
private theorem orient_apply_eq_mul (s : Side) (x : ℝ) : orient s x = orient s 1 * x := by
  cases s <;> simp [orient]
noncomputable def q1XXExt (D₂ : Pieces) (side : Side) (σ : ℝ) : ℝ × (ℝ × ℝ) → ℝ :=
  hestenesExt side (fun x w => familyXiXi (layerDomain side) (q1cand (P := P) (φm := φm)
    (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D₂ side σ) x w.1 w.2)
theorem q1XXExt_eq (D₂ : Pieces) (side : Side) (σ : ℝ) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
        D₂ side σ z =
      familyXiXi (layerDomain side) (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D₂ side σ) z.1 z.2.1 z.2.2 :=
  hestenesExt_eq_on side _ hz
theorem Fo_eq (z : X) (hz : z ∈ ODom T) :
    Fo z = q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ z.1 z.2 := by
  rw [show Fo z = q1SourceExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ (reflX s z) from rfl,
    q1SourceExt_eq D s σ (orient_mem s hz.1)]
  rfl
theorem Y_eq (z : X) (hz : z ∈ ODom T) :
    Y z = qq (orient s z.1) z.2.1 z.2.2 := by
  rw [show Y z = q1candExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ (reflX s z) from rfl,
    q1candExt_eq D s σ (orient_mem s hz.1)]
  rfl
theorem G_eq (z : X) (hz : z ∈ ODom T) :
    G z = orient s 1 * q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ z.2.1 z.2.2 (orient s z.1) := by
  rw [show G z = orient s 1 * q1AccExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ (reflX s z) from rfl,
    q1AccExt_eq D s σ (orient_mem s hz.1)]
  rfl
include i4 in
theorem Fo_cd (z : X) (hz : z ∈ ODom T) : ContDiffAt ℝ 1 Fo z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have h : ContDiffAt ℝ 1 (q1SourceExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ) (reflX s z) :=
    (c4StagePack_q1SourceExt_contDiffOn i4 fixed remaining s σ).contDiffAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)
  exact h.comp z (refl_cd s 1).contDiffAt
include i4 hσ in
theorem Y_cd (z : X) (hz : z ∈ ODom T) : ContDiffAt ℝ 1 Y z := by
  have h : ContDiffAt ℝ 1 (q1candExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ) (reflX s z) :=
    c4StagePack_q1candExt_contDiffAt i4 fixed remaining s hσ
      (orient_mem s hz.1) (hp' i4 fixed remaining hz.2)
  exact h.comp z (refl_cd s 1).contDiffAt
include i4 hσ in
theorem G_cd (z : X) (hz : z ∈ ODom T) : ContDiffAt ℝ 1 G z := by
  have h : ContDiffAt ℝ 1 (fun y => orient s 1 * q1AccExt (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D s σ y) (reflX s z) :=
    (contDiffAt_const (c := orient s 1)).mul
      (c4StagePack_q1AccExt_contDiffAt i4 fixed remaining s hσ (hp' i4 fixed remaining hz.2))
  exact h.comp z (refl_cd s 1).contDiffAt
include i4 hσ in
theorem L_cd (z : X) (hz : z ∈ ODom T) : ContDiffAt ℝ 1 (q1L i4 fixed remaining s σ) z :=
  (((FreeQ1.b_cd T i4.toSimple s hz.1 hz.2).of_le (by norm_num)).mul
    (Y_cd i4 fixed remaining s σ hσ z hz)).add (G_cd i4 fixed remaining s σ hσ z hz)
include hσ in
theorem src_decay : Decay T Fo := by
  obtain ⟨B, k, hB, hk, h⟩ := c4StagePack_exists_q1ExplicitSource_tail3 i4 fixed remaining
  refine ⟨B, k, hB.le, hk, fun z hz => ?_⟩
  rw [Fo_eq i4 fixed remaining s σ z hz]
  have hb := (h s σ hσ (orient s z.1) z.2.1 z.2.2 (orient_mem s hz.1)
    (hp' i4 fixed remaining hz.2)).1
  simpa only [q1OutSrc, q1Src, orient_abs, abs_of_nonneg (mem_Ici.mp hz.1)] using hb
theorem src_jet_eq (θ : Par) (z : X) (hz : z ∈ ODom T) :
    jpar θ Fo z = (match θ with
      | .time => familyT (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) D s σ) (orient s z.1) z.2.1 z.2.2
      | .level => familyP (q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) D s σ) (orient s z.1) z.2.1 z.2.2) := by
  have hc : Germ T 1 Fo := fun w hw => Fo_cd i4 fixed remaining s σ w hw
  have hh := hc.along θ z hz |>.deriv
  cases θ with
  | time =>
      rw [← hh]
      simpa only [q1SourceExt, reflX, Par.line, Par.val, familyT, q1Src] using
        familyT_hestenesExt (h := fun x w => q1Src (P := P) (φm := φm) (φp := φp)
          (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D s σ w.2 x w.1) s (orient_mem s hz.1)
  | level =>
      rw [← hh]
      simpa only [q1SourceExt, reflX, Par.line, Par.val, familyP, q1Src] using
        familyP_hestenesExt (h := fun x w => q1Src (P := P) (φm := φm) (φp := φp)
          (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D s σ w.2 x w.1) s (orient_mem s hz.1)
include hσ in
theorem src_decay1 (θ : Par) : Decay T (jpar θ Fo) := by
  obtain ⟨B, k, hB, hk, h⟩ := c4StagePack_exists_q1ExplicitSource_tail3 i4 fixed remaining
  refine ⟨B, k, hB.le, hk, fun z hz => ?_⟩
  rw [src_jet_eq i4 fixed remaining s σ θ z hz]
  have hb := (h s σ hσ (orient s z.1) z.2.1 z.2.2 (orient_mem s hz.1)
    (hp' i4 fixed remaining hz.2)).2
  cases θ with
  | time => simpa only [orient_abs, abs_of_nonneg (mem_Ici.mp hz.1)] using hb.1
  | level => simpa only [orient_abs, abs_of_nonneg (mem_Ici.mp hz.1)] using hb.2
include hσ in
theorem acc_tail (z : X) (hz : z ∈ ODom T) : G z = tailX Fo z := by
  obtain ⟨B, k, hB, hk, hbd⟩ := src_decay i4 fixed remaining s σ hσ
  have hc : ContinuousOn (fun y => Fo (y, z.2)) (Ici 0) := fun y hy =>
    ((Fo_cd i4 fixed remaining s σ (y, z.2) ⟨hy, hz.2⟩).continuousAt.comp
      (f := fun y : ℝ => (y, z.2)) (by fun_prop)).continuousWithinAt
  have hb : ∀ y ≥ 0, |Fo (y, z.2)| ≤ B * Real.exp (-k * y) := fun y hy =>
    hbd (y, z.2) ⟨hy, hz.2⟩
  have he := intervalIntegral.integral_interval_add_Ioi
    (tail_integrable hc hk hb (le_refl 0)) (tail_integrable hc hk hb hz.1)
  have hFo : ∀ y ≥ 0, Fo (y, z.2) = q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm)
      (Qp := Qp) (p₀ := p₀) (E := E) D s σ y z.2 :=
    fun y hy => Fo_eq i4 fixed remaining s σ (y, z.2) ⟨hy, hz.2⟩
  have he0 : (∫ y in (0 : ℝ)..z.1, q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm)
      (Qp := Qp) (p₀ := p₀) (E := E) D s σ y z.2) +
      (∫ y in Ioi z.1, q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D s σ y z.2) =
      ∫ y in Ioi (0 : ℝ), q1OutSrc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D s σ y z.2 := by
    rw [← intervalIntegral.integral_congr (fun y hy => hFo y ((uIcc_of_le (mem_Ici.mp hz.1)) ▸ hy).1),
      ← setIntegral_congr_fun measurableSet_Ioi (fun y hy => hFo y (hz.1.trans hy.le)),
      ← setIntegral_congr_fun measurableSet_Ioi (fun y hy => hFo y hy.le)]
    exact he
  have htail : tailX Fo z = tailX (fun z : X => q1OutSrc (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D s σ z.1 z.2) z :=
    congrArg (fun r : ℝ => -r)
      (setIntegral_congr_fun measurableSet_Ioi (fun y hy => hFo y (hz.1.trans hy.le)))
  rw [G_eq i4 fixed remaining s σ z hz, htail]
  cases s with
  | plus =>
      simp only [orient, one_mul, q1Acc, q1Mass, tailX, tailFlux, q1OutSrc] at he0 ⊢
      linarith
  | minus =>
      have er1 : (∫ y in (0 : ℝ)..z.1, q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm)
          (Qp := Qp) (p₀ := p₀) (E := E) D .minus σ z.2.2 (-y) z.2.1) =
          ∫ y in -z.1..0, q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .minus σ z.2.2 y z.2.1 := by
        have h := intervalIntegral.integral_comp_neg (a := 0) (b := z.1)
          (f := fun y => q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .minus σ z.2.2 y z.2.1)
        rw [neg_zero] at h
        exact h
      have er2 : (∫ y in Ioi (0 : ℝ), q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm)
          (Qp := Qp) (p₀ := p₀) (E := E) D .minus σ z.2.2 (-y) z.2.1) =
          ∫ y in Iic (0 : ℝ), q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .minus σ z.2.2 y z.2.1 := by
        have h := integral_comp_neg_Ioi (E := ℝ) 0
          (fun y => q1Src (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .minus σ z.2.2 y z.2.1)
        rw [neg_zero] at h
        exact h
      simp only [orient, q1Acc, q1Mass, tailX, tailFlux, q1OutSrc] at he0 ⊢
      rw [er1, er2, intervalIntegral.integral_symm] at he0
      linarith
include hσ in
theorem flux_tails (θ : Par) : Decay T G ∧ Decay T (jpar θ G) := by
  have h0 : ∀ z ∈ ODom T, G z = tailX Fo z := acc_tail i4 fixed remaining s σ hσ
  have e : ∀ z ∈ ODom T, jpar θ G z = tailX (jpar θ Fo) z := by
    intro z hz
    have hc : Germ T 1 G := fun w hw => G_cd i4 fixed remaining s σ hσ w hw
    apply (hc.along θ z hz).deriv.symm.trans
    have ev : (fun u => G (θ.line z u)) =ᶠ[𝓝 (θ.val z)] fun u => tailX Fo (θ.line z u) :=
      (FreeQ1.near_out T i4.toSimple θ hz).mono (fun u hu => h0 _ hu)
    exact ev.deriv_eq.trans ((FreeQ1.tail_has T i4.toSimple θ
      (fun w hw => Fo_cd i4 fixed remaining s σ w hw) (src_decay i4 fixed remaining s σ hσ)
      (src_decay1 i4 fixed remaining s σ hσ θ) hz).deriv)
  exact ⟨(src_decay i4 fixed remaining s σ hσ).flux.congr (fun z hz => (h0 z hz).symm),
    (src_decay1 i4 fixed remaining s σ hσ θ).flux.congr (fun z hz => (e z hz).symm)⟩
theorem response_deriv {x : ℝ} {v : V2}
    (hx : 0 ≤ x) (hv : v ∈ parameterDomain p₀ (q2Tube i4 fixed remaining).rad) :
    HasDerivWithinAt (fun y => Y (y, v)) (q1L i4 fixed remaining s σ (x, v)) (Ici 0) x := by
  have h := c4StagePack_q1cand_hasDerivWithinAt_xi i4 fixed remaining s σ
    (ξ := orient s x) (t := v.1) (p := v.2) (orient_mem s hx) (hp' i4 fixed remaining hv)
  have hy : ∀ y ≥ 0, Y (y, v) = qq (orient s y) v.1 v.2 := fun y hy =>
    Y_eq i4 fixed remaining s σ (y, v) ⟨hy, hv⟩
  have hG := G_eq i4 fixed remaining s σ (x, v) ⟨hx, hv⟩
  cases s with
  | plus =>
      have h' := h.congr hy (hy x hx)
      have hY : q1candExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) D .plus σ (reflX .plus (x, v)) =
          q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .plus σ x v.1 v.2 :=
        Y_eq i4 fixed remaining .plus σ (x, v) ⟨hx, hv⟩
      have hG' : 1 * q1AccExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) D .plus σ (reflX .plus (x, v)) =
          1 * q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .plus σ v.1 v.2 x := hG
      have hval : q2Coef (P := P) (φm := φm) (φp := φp) .plus v.2 x v.1 *
          q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .plus σ x v.1 v.2 +
          q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .plus σ v.1 v.2 x =
          FreeQ1.b P φm φp .plus (x, v) * q1candExt (P := P) (φm := φm) (φp := φp)
            (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D .plus σ (reflX .plus (x, v)) +
          1 * q1AccExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .plus σ (reflX .plus (x, v)) := by
        rw [hY, hG']
        simp only [q2Coef, FreeQ1.b, layerA, pack, reflX, phiA, outerT, orient]
        ring
      exact h'.congr_deriv hval
  | minus =>
      have H := h.comp x ((hasDerivAt_id x).neg.hasDerivWithinAt)
        (fun y hy => neg_nonpos.mpr (mem_Ici.mp hy))
      have h' := H.congr hy (hy x hx)
      apply h'.congr_deriv
      have hY : q1candExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) D .minus σ (reflX .minus (x, v)) =
          q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .minus σ (-x) v.1 v.2 :=
        Y_eq i4 fixed remaining .minus σ (x, v) ⟨hx, hv⟩
      have hG' : -1 * q1AccExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) D .minus σ (reflX .minus (x, v)) =
          -1 * q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .minus σ v.1 v.2 (-x) := hG
      change (q2Coef (P := P) (φm := φm) (φp := φp) .minus v.2 (-x) v.1 *
          q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .minus σ (-x) v.1 v.2 +
          q1Acc (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
            (p₀ := p₀) (E := E) D .minus σ v.1 v.2 (-x)) * -1 =
        FreeQ1.b P φm φp .minus (x, v) * q1candExt (P := P) (φm := φm) (φp := φp)
          (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) D .minus σ (reflX .minus (x, v)) +
        -1 * q1AccExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
          (p₀ := p₀) (E := E) D .minus σ (reflX .minus (x, v))
      rw [hY, hG']
      simp only [q2Coef, FreeQ1.b, layerA, pack, reflX, phiA, outerT, orient, mul_comm]
      ring
include hσ in
theorem Y_volterra : Volterra T Y (fun _ => 0) (q1L i4 fixed remaining s σ) := by
  rintro ⟨x, v⟩ ⟨hx, hv⟩
  have cy : ContinuousOn (fun y => Y (y, v)) (Ici 0) := fun y hy =>
    ((Y_cd i4 fixed remaining s σ hσ (y, v) ⟨hy, hv⟩).continuousAt.comp
      (f := fun y : ℝ => (y, v)) (by fun_prop)).continuousWithinAt
  have cl : ContinuousOn (fun y => q1L i4 fixed remaining s σ (y, v)) (Ici 0) := fun y hy =>
    ((L_cd i4 fixed remaining s σ hσ (y, v) ⟨hy, hv⟩).continuousAt.comp
      (f := fun y : ℝ => (y, v)) (by fun_prop)).continuousWithinAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := x) hx
    (cy.mono fun _ h => h.1)
    (fun y hy => (response_deriv i4 fixed remaining s σ hy.1.le hv).hasDerivAt (Ici_mem_nhds hy.1))
    (cl.mono (fun y hy => (show 0 ≤ y from ((uIcc_of_le (mem_Ici.mp hx)) ▸ hy : y ∈ Icc 0 x).1))).intervalIntegrable
  change Y (x, v) = (0 : ℝ) + ∫ y in (0 : ℝ)..x, q1L i4 fixed remaining s σ (y, v)
  rw [H]
  have h0 : Y (0, v) = 0 := by
    rw [Y_eq i4 fixed remaining s σ (0, v) ⟨show (0 : ℝ) ≤ 0 from le_rfl, hv⟩]
    have hz : orient s (0 : ℝ) = 0 := by cases s <;> simp [orient]
    rw [hz]
    exact q1cand_boundary D s σ v.1 v.2
  rw [h0]
  ring
private theorem zero_outBound (θ : Par) :
    OutBound T (fun _ : X => (0 : ℝ)) ∧ OutBound T (jpar θ (fun _ : X => (0 : ℝ))) := by
  refine ⟨⟨0, le_rfl, fun _ _ => by simp⟩, ⟨0, le_rfl, fun z _ => ?_⟩⟩
  cases θ <;> simp [jpar, dir, deriv_const]
private theorem decVol {V d h H : X → ℝ} (w : Volterra T V d h) (g : Germ T 0 h) (cH : Germ T 0 H)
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
include hσ in
theorem value_decay : Decay T Y :=
  decVol i4 fixed remaining s (Y_volterra i4 fixed remaining s σ hσ)
    (fun z hz => (L_cd i4 fixed remaining s σ hσ z hz).of_le (by norm_num))
    (fun z hz => (G_cd i4 fixed remaining s σ hσ z hz).of_le (by norm_num))
    (fun _ _ => rfl) (zero_outBound i4 fixed remaining .time).1
    (flux_tails i4 fixed remaining s σ hσ .time).1
include hσ in
theorem first_decay (θ : Par) : Decay T (jpar θ Y) := by
  let J1 := fun z : X => jpar θ bo z * Y z + jpar θ G z
  have w := (Y_volterra i4 fixed remaining s σ hσ).par T i4.toSimple
    (fun z hz => Y_cd i4 fixed remaining s σ hσ z hz)
    (fun _ _ => contDiffAt_const)
    (fun z hz => L_cd i4 fixed remaining s σ hσ z hz) θ
  have hb : Germ T 3 bo := fun w hw => FreeQ1.b_cd T i4.toSimple s hw.1 hw.2
  have hg : Germ T 1 G := fun w hw => G_cd i4 fixed remaining s σ hσ w hw
  have c1 : Germ T 0 J1 := fun z hz =>
    (((hb.dir θ.vec z hz).of_le (m := 0) (by norm_num)).mul
      ((Y_cd i4 fixed remaining s σ hσ z hz).of_le (m := 0) (by norm_num))).add
      (hg.dir θ.vec z hz)
  have e1 : ∀ z ∈ ODom T, jpar θ (q1L i4 fixed remaining s σ) z = bo z * jpar θ Y z + J1 z := by
    intro z hz
    rw [show q1L i4 fixed remaining s σ = fun w => bo w * Y w + G w from rfl,
      Germ.prodDir θ (fun w hw => (FreeQ1.b_cd T i4.toSimple s hw.1 hw.2).of_le (by norm_num))
      (fun w hw => Y_cd i4 fixed remaining s σ hσ w hw)
      (fun w hw => G_cd i4 fixed remaining s σ hσ w hw) hz]
    ring
  have hL : Germ T 1 (q1L i4 fixed remaining s σ) := fun z hz => L_cd i4 fixed remaining s σ hσ z hz
  apply decVol i4 fixed remaining s w (fun z hz => (hL.dir θ.vec z hz).of_le (by norm_num))
    (fun z hz => (c1 z hz).of_le (by norm_num)) e1
    (zero_outBound i4 fixed remaining θ).2
  exact ((value_decay i4 fixed remaining s σ hσ).um (FreeQ1.coef_bounds T i4.toSimple s θ θ).2.1).add
    (flux_tails i4 fixed remaining s σ hσ θ).2
private theorem coefExt_reg (z : X) (hz : z ∈ ODom T) :
    ContDiffAt ℝ 1 (fun y : X => FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s (reflX s y)) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have h : ContDiffOn ℝ 1 (FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    contDiffOn_hestenesExt hU (c4StagePack_q2Coef_contDiffOn i4 fixed remaining s)
  exact (h.contDiffAt ((isOpen_univ.prod hU).mem_nhds (x := reflX s z)
    ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)).comp z (refl_cd s 1).contDiffAt
private theorem axExt_reg (z : X) (hz : z ∈ ODom T) :
    ContDiffAt ℝ 1 (fun y : X => FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s (reflX s y)) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have h : ContDiffOn ℝ 1 (FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    contDiffOn_hestenesExt hU (c4StagePack_q2Ax_contDiffOn i4 fixed remaining s)
  exact (h.contDiffAt ((isOpen_univ.prod hU).mem_nhds (x := reflX s z)
    ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)).comp z (refl_cd s 1).contDiffAt
private theorem has_of_eq {θ : Par} {f g df : X → ℝ}
    (h : Has θ T s f df) (e : ∀ x t p, OK T s x t p → f (x, t, p) = g (x, t, p)) :
    Has θ T s g df := fun x t p hOK =>
  (h x t p hOK).congr_of_eventuallyEq
    ((near_line T i4.toSimple s θ hOK).mono fun _ hv => (e _ _ _ hv).symm)
private theorem outBound_of_UB {f : X → ℝ} (b : UB T s f) : OutBound T (reflF s f) := by
  obtain ⟨C, hC, h⟩ := b
  exact ⟨C, hC, fun z hz => by
    simpa only [reflF, reflX, orient_twice, Prod.mk.eta, mul_one] using
      h (orient s z.1) z.2.1 z.2.2 ⟨orient_mem s hz.1, hz.2⟩⟩
private theorem outBound_jpar_of_has {θ : Par} {f df : X → ℝ}
    (h : Has θ T s f df) (bd : UB T s df) (hr : Germ T 1 (reflF s f)) :
    OutBound T (jpar θ (reflF s f)) := by
  obtain ⟨C, hC, b⟩ := outBound_of_UB i4 fixed remaining s bd
  refine ⟨C, hC, fun z hz => ?_⟩
  have heq := (hr.along θ z hz).unique (by
    have hh := h (orient s z.1) z.2.1 z.2.2 ⟨orient_mem s hz.1, hz.2⟩
    cases θ <;> simpa only [reflF, reflX, Par.line, Par.val, Function.comp_def] using hh)
  rw [heq]
  exact b z hz
include hσ in
private theorem Ldec : Decay T (q1L i4 fixed remaining s σ) :=
  ((value_decay i4 fixed remaining s σ hσ).um
    (FreeQ1.coef_bounds T i4.toSimple s .time .time).1).add
    (flux_tails i4 fixed remaining s σ hσ .time).1
include hσ in
private theorem Lpdec (a : Par) : Decay T (jpar a (q1L i4 fixed remaining s σ)) := by
  have b0 : Germ T 1 bo := fun _ h => (FreeQ1.b_cd T i4.toSimple s h.1 h.2).of_le (by norm_num)
  have y0 : Germ T 1 Y := fun _ h => Y_cd i4 fixed remaining s σ hσ _ h
  have g0 : Germ T 1 G := fun _ h => G_cd i4 fixed remaining s σ hσ _ h
  exact ((((value_decay i4 fixed remaining s σ hσ).um
      (FreeQ1.coef_bounds T i4.toSimple s a a).2.1).add
    ((first_decay i4 fixed remaining s σ hσ a).um
      (FreeQ1.coef_bounds T i4.toSimple s a a).1)).add
    (flux_tails i4 fixed remaining s σ hσ a).2).congr
    (fun _ hz => (Germ.prodDir a b0 y0 g0 hz).symm)
private theorem sx0 (z : X) (hz : z ∈ ODom T) : reflF s (sx s qq 0) z = Y z := by
  simpa only [reflF, reflX, sx, iteratedDerivWithin_zero] using
    (Y_eq i4 fixed remaining s σ z hz).symm
include hσ in
private theorem sx1 (z : X) (hz : z ∈ ODom T) :
    reflF s (sx s qq 1) z = orient s 1 * q1L i4 fixed remaining s σ z := by
  have hL : Germ T 1 (q1L i4 fixed remaining s σ) := fun w hw => L_cd i4 fixed remaining s σ hσ w hw
  have dx := (Y_volterra i4 fixed remaining s σ hσ).dx T (fun _ hv => hL.slice T hv) hz.1 hz.2
  have eq (u : ℝ) (hu : u ∈ layerDomain s) : qq u z.2.1 z.2.2 = Y (orient s u, z.2) := by
    have h := (Y_eq i4 fixed remaining s σ (orient s u, z.2) ⟨orient_nn s hu, hz.2⟩).symm
    rwa [orient_twice] at h
  have hx := orient_mem s (x := z.1) hz.1
  simp only [reflF, reflX, sx, iteratedDerivWithin_one]
  cases s with
  | plus =>
    have H := (dx.congr eq (eq _ hx)).derivWithin (layerDomain_uniqueDiff .plus hx)
    simpa only [layerDomain, reflX, orient, one_mul, q1L] using H
  | minus =>
    have H := hasDerivWithinAt_neg_comp_neg (a := -z.1) (by rw [neg_neg]; exact dx)
    have HH := (H.congr eq (eq _ hx)).derivWithin (layerDomain_uniqueDiff .minus hx)
    simpa only [layerDomain, reflX, orient, neg_one_mul, Prod.mk.eta, q1L] using HH
private theorem lift_par {f h : X → ℝ} {c : ℝ} {n : ℕ} (a : Par) (hc : Germ T (n + 1) h)
    (e : ∀ z ∈ ODom T, reflF s f z = c * h z) (z : X) (hz : z ∈ ODom T) :
    reflF s (along a f) z = c * jpar a h z := by
  have ev : (fun u => reflF s f (a.line z u)) =ᶠ[𝓝 (a.val z)] fun u => c * h (a.line z u) :=
    (FreeQ1.near_out T i4.toSimple a hz).mono fun u hu => e _ hu
  have H := ev.deriv_eq.trans (((hc.along a z hz).const_mul c).deriv)
  cases a <;> exact H
private theorem jpar_mul {f g : X → ℝ} (θ : Par) (hf : Germ T 1 f) (hg : Germ T 1 g)
    {z : X} (hz : z ∈ ODom T) :
    jpar θ (fun w => f w * g w) z = jpar θ f z * g z + f z * jpar θ g z := by
  have hfg : Germ T 1 (fun w => f w * g w) := fun w hw => (hf w hw).mul (hg w hw)
  have hh := (hf.along θ z hz).mul (hg.along θ z hz)
  cases θ <;> exact (hfg.along _ z hz).unique hh
private theorem jpar_const_mul {f : X → ℝ} (θ : Par) (c : ℝ) (hf : Germ T 1 f)
    {z : X} (hz : z ∈ ODom T) : jpar θ (fun w => c * f w) z = c * jpar θ f z := by
  have hcf : Germ T 1 (fun w => c * f w) := fun w hw => contDiffAt_const.mul (hf w hw)
  exact (hcf.along θ z hz).unique ((hf.along θ z hz).const_mul c)
private theorem jpar_add {f g : X → ℝ} (θ : Par) (hf : Germ T 1 f) (hg : Germ T 1 g)
    {z : X} (hz : z ∈ ODom T) : jpar θ (fun w => f w + g w) z = jpar θ f z + jpar θ g z := by
  have hfg : Germ T 1 (fun w => f w + g w) := fun w hw => (hf w hw).add (hg w hw)
  exact (hfg.along θ z hz).unique ((hf.along θ z hz).add (hg.along θ z hz))
private theorem jpar_eq_of_eq {f g : X → ℝ} (θ : Par) (hf : Germ T 1 f) (hg : Germ T 1 g)
    (e : ∀ z ∈ ODom T, f z = g z) {z : X} (hz : z ∈ ODom T) : jpar θ f z = jpar θ g z := by
  have ev : (fun u => f (θ.line z u)) =ᶠ[𝓝 (θ.val z)] fun u => g (θ.line z u) :=
    (FreeQ1.near_out T i4.toSimple θ hz).mono fun u hu => e _ hu
  calc
    jpar θ f z = along θ f z := (hf.along θ z hz).deriv.symm
    _ = along θ g z := ev.deriv_eq
    _ = jpar θ g z := (hg.along θ z hz).deriv
private theorem Decay.factor {f h : X → ℝ} {c : ℝ} (d : Decay T h)
    (e : ∀ z ∈ ODom T, f z = c * h z) : Decay T f :=
  (d.um (show OutBound T (fun _ => c) from ⟨|c|, abs_nonneg _, fun _ _ => le_rfl⟩)).congr
    (fun z hz => (e z hz).symm)
include hσ in
private theorem second_repr (z : X) (hz : z ∈ ODom T) :
    reflF s (q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
        (p₀ := p₀) (E := E) D s σ) z =
      (orient s 1 • (reflF s (FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s) z *
        q1L i4 fixed remaining s σ z)) +
      reflF s (FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s) z * Y z + Fo z := by
  let A := reflF s (FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s)
  let AX := reflF s (FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s)
  have h := c4StagePack_q1cand_equation_explicit i4 fixed remaining s σ
    (ξ := orient s z.1) (t := z.2.1) (p := z.2.2)
    (orient_mem s hz.1) (hp' i4 fixed remaining hz.2)
  have hY : q1candExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
      (E := E) D s σ (orient s z.1, z.2) = qq (orient s z.1) z.2.1 z.2.2 :=
    Y_eq i4 fixed remaining s σ z hz
  have hA : FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s (orient s z.1, z.2) =
      q2Coef (P := P) (φm := φm) (φp := φp) s z.2.2 (orient s z.1) z.2.1 := by
    simpa only [reflX] using FreeQ2.q2CoefExt_eq s (z := reflX s z) (orient_mem s hz.1)
  have hAX : FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s (orient s z.1, z.2) =
      q2Ax (P := P) (φm := φm) (φp := φp) s z.2.2 (orient s z.1) z.2.1 := by
    simpa only [reflX] using FreeQ2.q2AxExt_eq s (z := reflX s z) (orient_mem s hz.1)
  have hXX : q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
      (E := E) D s σ (orient s z.1, z.2) =
      familyXiXi (layerDomain s) qq (orient s z.1) z.2.1 z.2.2 :=
    q1XXExt_eq D s σ (orient_mem s hz.1)
  have hX : familyXi (layerDomain s) qq (orient s z.1) z.2.1 z.2.2 =
      orient s 1 * q1L i4 fixed remaining s σ z := by
    simpa only [sx, iteratedDerivWithin_one, reflF, reflX, familyXi] using
      sx1 i4 fixed remaining s σ hσ z hz
  have hsrc : q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ (orient s z.1) z.2.1 z.2.2 = Fo z := by
    simpa only [q1OutSrc, q1Src, reflX] using (Fo_eq i4 fixed remaining s σ z hz).symm
  change familyXiXi (layerDomain s) qq (orient s z.1) z.2.1 z.2.2 -
    q2Coef (P := P) (φm := φm) (φp := φp) s z.2.2 (orient s z.1) z.2.1 *
      familyXi (layerDomain s) qq (orient s z.1) z.2.1 z.2.2 -
    q2Ax (P := P) (φm := φm) (φp := φp) s z.2.2 (orient s z.1) z.2.1 *
      qq (orient s z.1) z.2.1 z.2.2 =
    q1ExplicitSource (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ (orient s z.1) z.2.1 z.2.2 at h
  rw [hX, hsrc, ← hXX, ← hY, ← hA, ← hAX] at h
  change q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
      (E := E) D s σ (orient s z.1, z.2) -
      A z * (orient s 1 * q1L i4 fixed remaining s σ z) - AX z * Y z = Fo z at h
  change q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀)
      (E := E) D s σ (orient s z.1, z.2) =
    orient s 1 * (A z * q1L i4 fixed remaining s σ z) + AX z * Y z + Fo z
  cases s <;> simp only [orient, neg_one_mul, one_mul, smul_eq_mul] at * <;> linear_combination h
include hσ in
private theorem second_x : Decay T (reflF s (sx s qq 2)) := by
  let A := reflF s (FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s)
  let AX := reflF s (FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s)
  have aB : OutBound T A := by
    obtain ⟨B, hB, H⟩ := FreeQ1.coef_bounds T i4.toSimple s .time .time |>.1
    refine ⟨B, hB, fun z hz => ?_⟩
    have heq : A z = orient s 1 * FreeQ1.b P φm φp s z := by
      change FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s (reflX s z) =
        orient s 1 * FreeQ1.b P φm φp s z
      rw [FreeQ2.q2CoefExt_eq s (orient_mem s hz.1)]
      cases s <;> simp [FreeQ1.b, q2Coef, layerA, pack, reflX, phiA, outerT, orient]
    rw [heq, abs_mul]
    simpa only [show |orient s 1| = 1 by cases s <;> simp [orient], one_mul] using H z hz
  have axB : OutBound T AX := by
    obtain ⟨C, hC, H⟩ := exists_coef_deriv_bound i4.toSimple s
    obtain ⟨B, hB, φ⟩ := (phi_first T i4.toSimple s .time).1.ub i4.toSimple
    refine ⟨C * B, mul_nonneg hC hB, fun z hz => ?_⟩
    change |FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s (reflX s z)| ≤ C * B
    rw [FreeQ2.q2AxExt_eq s (orient_mem s hz.1)]
    have h : OK T s (orient s z.1) z.2.1 z.2.2 := ⟨orient_mem s hz.1, hz.2⟩
    exact (abs_mul _ _).le.trans (mul_le_mul
      (H _ _ (st_mem T i4.toSimple s (x := orient s z.1) (t := z.2.1) (p := z.2.2) h))
      ((φ _ _ _ h).trans_eq (mul_one _)) (abs_nonneg _) hC)
  have b0 := (value_decay i4 fixed remaining s σ hσ).um axB
  have b1 := Decay.factor i4 fixed remaining (c := orient s 1)
    ((Ldec i4 fixed remaining s σ hσ).um aB) (fun _ _ => rfl)
  exact ((b1.add b0).add (src_decay i4 fixed remaining s σ hσ)).congr
    (fun z hz => (second_repr i4 fixed remaining s σ hσ z hz).symm.trans
      (by simpa only [sx, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
        familyXi, familyXiXi, reflF, reflX] using
        q1XXExt_eq D s σ (z := (orient s z.1, z.2)) (orient_mem s hz.1)))
include hσ in
private theorem second_x_ext :
    Decay T (reflF s (q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ)) := by
  apply (second_x i4 fixed remaining s σ hσ).congr
  intro z hz
  simpa only [sx, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
    familyXi, familyXiXi, reflF, reflX] using
    (q1XXExt_eq D s σ (z := reflX s z) (orient_mem s hz.1)).symm
include hσ in
private theorem second_reg :
    Germ T 1 (reflF s (q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ)) := by
  intro z hz
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hSecond : ContDiffOn ℝ 1 (fun y : ℝ × (ℝ × ℝ) => familyXiXi (layerDomain s) qq y.1 y.2.1 y.2.2)
      (layerDomain s ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    intro y hy
    have hA := c4StagePack_q2Coef_contDiffOn i4 fixed remaining s y hy
    have hX := c4StagePack_q2Ax_contDiffOn i4 fixed remaining s y hy
    have hY := c4StagePack_q1cand_parameter_regular i4 fixed remaining s hσ y hy
    have hG := c4StagePack_q1Acc_contDiffOn i4 fixed remaining s hσ y hy
    have hL := (((contDiffWithinAt_const (c := orient s 1)).mul hA).mul hY).add
      ((contDiffWithinAt_const (c := orient s 1)).mul hG)
    have h := (hX.mul hY).add (((((contDiffWithinAt_const (c := orient s 1)).mul hA).mul hL)).add
      (c4StagePack_q1ExplicitSource_contDiffOn_one i4 fixed remaining s σ y hy))
    apply h.congr_of_eventuallyEq_of_mem
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw_rad : |w.2.2 - p₀ w.2.1| < (q2Tube i4 fixed remaining).rad := by
        have h' : |w.2.2 - p₀ w.2.1| < (c4StagePack i4 fixed).r_com := by
          simpa only [parameterDomain, Set.mem_ofPred_eq] using hw.2
        rwa [q2Tube_rad]
      have H := second_repr i4 fixed remaining s σ hσ (reflX s w) ⟨orient_nn s hw.1, hw_rad⟩
      simp only [reflF, reflX, orient_twice, q1L, q1XXExt_eq D s σ hw.1,
        FreeQ2.q2CoefExt_eq s hw.1, FreeQ2.q2AxExt_eq s hw.1, q1candExt_eq D s σ hw.1,
        q1AccExt_eq D s σ hw.1, q1SourceExt_eq D s σ hw.1, smul_eq_mul] at H
      refine H.trans ?_
      have hb : FreeQ1.b P φm φp s (orient s w.1, w.2) = orient s 1 *
          q2Coef (P := P) (φm := φm) (φp := φp) s w.2.2 w.1 w.2.1 := by
        simp only [FreeQ1.b, reflX, orient_twice, Prod.mk.eta, layerA, pack,
          phiA, outerT, q2Coef]
        exact orient_apply_eq_mul s _
      rw [hb]
      simp only [q1Src]
      ring
    · exact hy
  have h : ContDiffOn ℝ 1 (q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    contDiffOn_hestenesExt hU hSecond
  exact (h.contDiffAt ((isOpen_univ.prod hU).mem_nhds (x := reflX s z)
    ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)).comp z (refl_cd s 1).contDiffAt
include hσ in
private theorem second_par (θ : Par) :
    Decay T (jpar θ (fun z => orient s 1 *
      (reflF s (FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s) z * q1L i4 fixed remaining s σ z) +
      reflF s (FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s) z * Y z + Fo z)) := by
  let A := reflF s (FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s)
  let AX := reflF s (FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s)
  have aB : OutBound T A := by
    obtain ⟨B, hB, H⟩ := FreeQ1.coef_bounds T i4.toSimple s .time .time |>.1
    refine ⟨B, hB, fun z hz => ?_⟩
    have heq : A z = orient s 1 * FreeQ1.b P φm φp s z := by
      change FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s (reflX s z) =
        orient s 1 * FreeQ1.b P φm φp s z
      rw [FreeQ2.q2CoefExt_eq s (orient_mem s hz.1)]
      cases s <;> simp [FreeQ1.b, q2Coef, layerA, pack, reflX, phiA, outerT, orient]
    rw [heq, abs_mul]
    simpa only [show |orient s 1| = 1 by cases s <;> simp [orient], one_mul] using H z hz
  have axB : OutBound T AX := by
    obtain ⟨C, hC, H⟩ := exists_coef_deriv_bound i4.toSimple s
    obtain ⟨B, hB, φ⟩ := (phi_first T i4.toSimple s .time).1.ub i4.toSimple
    refine ⟨C * B, mul_nonneg hC hB, fun z hz => ?_⟩
    change |FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s (reflX s z)| ≤ C * B
    rw [FreeQ2.q2AxExt_eq s (orient_mem s hz.1)]
    have h : OK T s (orient s z.1) z.2.1 z.2.2 := ⟨orient_mem s hz.1, hz.2⟩
    exact (abs_mul _ _).le.trans (mul_le_mul
      (H _ _ (st_mem T i4.toSimple s (x := orient s z.1) (t := z.2.1) (p := z.2.2) h))
      ((φ _ _ _ h).trans_eq (mul_one _)) (abs_nonneg _) hC)
  have aD : OutBound T (jpar θ A) := by
    have hp := coeff_pair T i4.toSimple s (B_sp i4.toSimple s) θ
    have ha := has_of_eq i4 fixed remaining s
      (g := FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s) hp.2.choose_spec.1
      (fun x t p hOK => by
        have he := FreeQ2.q2CoefExt_eq (P := P) (φm := φm) (φp := φp) s (z := (x, t, p)) hOK.1
        simpa only [Nine.B, state, co, phiA, outerT, q2Coef, Function.uncurry,
          FullJets.pack, reflF, reflX] using he.symm)
    simpa only [A] using outBound_jpar_of_has i4 fixed remaining s ha
      hp.2.choose_spec.2 (fun z hz => coefExt_reg i4 fixed remaining s z hz)
  have axD : OutBound T (jpar θ AX) := by
    have up := coeff_pair T i4.toSimple s ((B_sp i4.toSimple s).dir i4.toSimple (1, 0)) θ
    have pp := phi_first T i4.toSimple s θ
    have hAx0 (x t p : ℝ) (hOK : OK T s x t p) :
        co (dirK P (Nine.B (P := P) s) (1, 0)) (state P φm φp s) (x, t, p) =
          FreeQ2.q2Ax0Ext (P := P) (φm := φm) (φp := φp) s (x, t, p) := by
      simp only [co, state]
      have hphase := (instLaws i4 fixed remaining).tube_inside t p (hp' i4 fixed remaining hOK.2)
      have hdir := dirK_fst_eq_deriv (j := Nine.B (P := P) s)
        ((B_sp i4.toSimple s).cd.of_le (by norm_num))
        (Q0cand_amp_mem i4.toSimple hphase.1 hphase.2 hOK.1) t
      have hd := (sideA_hasDerivAt_interior i4.toSimple s (t := t)
        (Q0cand_amp_mem i4.toSimple hphase.1 hphase.2 hOK.1)).deriv
      exact (hdir.trans hd).trans (FreeQ2.q2Ax0Ext_eq s (z := (x, t, p)) hOK.1).symm
    have hu := has_of_eq i4 fixed remaining s
      (g := FreeQ2.q2Ax0Ext (P := P) (φm := φm) (φp := φp) s) up.2.choose_spec.1 hAx0
    have hdu := up.2.choose_spec.2
    have hphi := has_of_eq i4 fixed remaining s
      (g := q2PhiExt (P := P) (φm := φm) (φp := φp) s) pp.2.choose_spec.1
      (fun x t p hOK => (q2PhiExt_eq s (z := (x, t, p)) hOK.1).symm)
    have hb := ((hdu.um pp.1).add (up.1.um pp.2.choose_spec.2)).ub i4.toSimple
    have hax := has_of_eq i4 fixed remaining s (g := FreeQ2.q2AxExt (P := P) (φm := φm)
      (φp := φp) s) (hu.mul hphi)
      (fun x t p hOK => (FreeQ2.q2AxExt_eq_mul s (z := (x, t, p)) hOK.1).symm)
    have hb' : UB T s (fun z => up.2.choose z * q2PhiExt (P := P) (φm := φm)
        (φp := φp) s z + FreeQ2.q2Ax0Ext (P := P) (φm := φm) (φp := φp) s z * pp.2.choose z) :=
      hb.congr (fun x t p hOK => by
        rw [FreeQ2.q2Ax0Ext_eq s (z := (x, t, p)) hOK.1, q2PhiExt_eq s (z := (x, t, p)) hOK.1]
        have h0 := (hAx0 x t p hOK).trans (FreeQ2.q2Ax0Ext_eq s (z := (x, t, p)) hOK.1)
        rw [← h0]
        rfl)
    simpa only [AX] using outBound_jpar_of_has i4 fixed remaining s hax hb'
      (fun z hz => axExt_reg i4 fixed remaining s z hz)
  have hAL : Decay T (jpar θ (fun z => orient s 1 * (A z * q1L i4 fixed remaining s σ z))) := by
    apply Decay.factor i4 fixed remaining (c := orient s 1)
      ((Rev128SecondOrderBarrier.FreeQ1.Decay.um aD (Ldec i4 fixed remaining s σ hσ)).add
        (Rev128SecondOrderBarrier.FreeQ1.Decay.um aB (Lpdec i4 fixed remaining s σ hσ θ)))
    intro z hz
    have hprod : Germ T 1 (fun w => A w * q1L i4 fixed remaining s σ w) :=
      fun w hw => (coefExt_reg i4 fixed remaining s w hw).mul
        (L_cd i4 fixed remaining s σ hσ w hw)
    have hm := jpar_mul i4 fixed remaining θ (f := A) (g := q1L i4 fixed remaining s σ)
      (fun w hw => coefExt_reg i4 fixed remaining s w hw)
      (fun w hw => L_cd i4 fixed remaining s σ hσ w hw) hz
    exact (jpar_const_mul i4 fixed remaining θ (orient s 1) hprod hz).trans
      (congrArg (fun r => orient s 1 * r) hm)
  have hAX : Decay T (jpar θ (fun z => AX z * Y z)) := by
    apply ((Rev128SecondOrderBarrier.FreeQ1.Decay.um axD
        (value_decay i4 fixed remaining s σ hσ)).add
      (Rev128SecondOrderBarrier.FreeQ1.Decay.um axB
        (first_decay i4 fixed remaining s σ hσ θ))).congr
    intro z hz
    exact (jpar_mul i4 fixed remaining θ (fun w hw => axExt_reg i4 fixed remaining s w hw)
      (fun w hw => Y_cd i4 fixed remaining s σ hσ w hw) hz).symm
  apply ((hAL.add hAX).add (src_decay1 i4 fixed remaining s σ hσ θ)).congr
  intro z hz
  symm
  have hc : Germ T 1 (fun w => orient s 1 * (A w * q1L i4 fixed remaining s σ w)) :=
    fun w hw => contDiffAt_const.mul ((coefExt_reg i4 fixed remaining s w hw).mul
      (L_cd i4 fixed remaining s σ hσ w hw))
  have hx : Germ T 1 (fun w => AX w * Y w) :=
    fun w hw => (axExt_reg i4 fixed remaining s w hw).mul (Y_cd i4 fixed remaining s σ hσ w hw)
  have h1 := jpar_add i4 fixed remaining θ
    (f := fun w => orient s 1 * (A w * q1L i4 fixed remaining s σ w) + AX w * Y w)
    (g := Fo) (fun w hw => (hc w hw).add (hx w hw))
    (fun w hw => Fo_cd i4 fixed remaining s σ w hw) hz
  have h2 := jpar_add i4 fixed remaining θ
    (f := fun w => orient s 1 * (A w * q1L i4 fixed remaining s σ w)) (g := fun w => AX w * Y w)
    hc hx hz
  exact h1.trans (congrArg (fun r => r + jpar θ Fo z) h2)
include hσ in
private theorem second_par_ext (θ : Par) :
    Decay T (jpar θ (reflF s (q1XXExt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (p₀ := p₀) (E := E) D s σ))) := by
  let R : X → ℝ := fun z => orient s 1 *
    (reflF s (FreeQ2.q2CoefExt (P := P) (φm := φm) (φp := φp) s) z *
      q1L i4 fixed remaining s σ z) +
    reflF s (FreeQ2.q2AxExt (P := P) (φm := φm) (φp := φp) s) z * Y z + Fo z
  have hR : Germ T 1 R := fun w hw =>
    ((contDiffAt_const.mul ((coefExt_reg i4 fixed remaining s w hw).mul
      (L_cd i4 fixed remaining s σ hσ w hw))).add ((axExt_reg i4 fixed remaining s w hw).mul
        (Y_cd i4 fixed remaining s σ hσ w hw))).add (Fo_cd i4 fixed remaining s σ w hw)
  apply (second_par i4 fixed remaining s σ hσ θ).congr
  intro z hz
  exact (jpar_eq_of_eq i4 fixed remaining θ (second_reg i4 fixed remaining s σ hσ) hR
    (second_repr i4 fixed remaining s σ hσ) hz).symm
include hσ in
private theorem per_jet {a b c : ℕ} (ha : a ≤ 2) (hbc : b + c ≤ 1) :
    Decay T (reflF s (Nine.jet s qq a b c)) := by
  have Yreg : Germ T 1 Y := fun z hz => Y_cd i4 fixed remaining s σ hσ z hz
  have reduce (a b c : ℕ) (hbc : b + c ≤ 1) (k : ℝ) (h : X → ℝ) (H : Germ T 1 h)
      (e : ∀ z ∈ ODom T, reflF s (sx s qq a) z = k * h z)
      (b0 : Decay T h) (bt : ∀ θ, Decay T (jpar θ h)) :
      Decay T (reflF s (Nine.jet s qq a b c)) := by
    have H1 (θ : Par) := lift_par i4 fixed remaining s θ H e
    have hb : b ≤ 1 := by omega
    have hc : c ≤ 1 := by omega
    interval_cases b <;> interval_cases c <;> try omega
    all_goals first
      | apply Decay.factor i4 fixed remaining (c := k) b0; intro z hz
        simpa only [Nine.jet, familyJet, iteratedDeriv_zero, sx, reflF, reflX] using e z hz
      | apply Decay.factor i4 fixed remaining (c := k) (bt .time); intro z hz
        simpa only [Nine.jet, familyJet, iteratedDeriv_zero, iteratedDeriv_one, sx, along,
          Par.line, Par.val, reflF, reflX] using H1 .time z hz
      | apply Decay.factor i4 fixed remaining (c := k) (bt .level); intro z hz
        simpa only [Nine.jet, familyJet, iteratedDeriv_zero, iteratedDeriv_one, sx, along,
          Par.line, Par.val, reflF, reflX] using H1 .level z hz
  interval_cases a
  · exact reduce 0 b c (by omega) 1 _ Yreg (fun z hz => (sx0 i4 fixed remaining s σ z hz).trans
      (one_mul _).symm) (value_decay i4 fixed remaining s σ hσ)
      (first_decay i4 fixed remaining s σ hσ)
  · exact reduce 1 b c (by omega) (orient s 1) _
      (fun z hz => L_cd i4 fixed remaining s σ hσ z hz)
      (sx1 i4 fixed remaining s σ hσ) (Ldec i4 fixed remaining s σ hσ)
      (Lpdec i4 fixed remaining s σ hσ)
  · exact reduce 2 b c (by omega) 1 _ (second_reg i4 fixed remaining s σ hσ)
      (fun z hz => by
        simpa only [sx, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
          familyXi, familyXiXi, reflF, reflX, one_mul] using
          (q1XXExt_eq D s σ (z := reflX s z) (orient_mem s hz.1)).symm)
      (second_x_ext i4 fixed remaining s σ hσ)
      (second_par_ext i4 fixed remaining s σ hσ)
include hσ in
private theorem common_side_sigma : ∃ C k, 0 ≤ C ∧ 0 < k ∧ ∀ x t p, x ∈ layerDomain s →
    |p - p₀ t| < (q2Tube i4 fixed remaining).rad → ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
    |familyJet (layerDomain s) qq a b c x t p| ≤ C * Real.exp (-k * |x|) := by
  classical
  let J := {j : Fin 3 × Fin 3 × Fin 3 // j.1.val ≤ 2 ∧ j.2.1.val + j.2.2.val ≤ 1}
  have H (j : J) := per_jet i4 fixed remaining s σ hσ j.property.1 j.property.2
  choose C k hC hk bd using H
  have nonempty : (univ : Set J).Nonempty := ⟨⟨(0, 0, 0), by decide⟩, mem_univ _⟩
  obtain ⟨j, _, low⟩ := Set.exists_min_image (univ : Set J) k Set.finite_univ nonempty
  refine ⟨∑ m : J, C m, k j, Finset.sum_nonneg (fun m _ => hC m), hk j, ?_⟩
  intro x t p hx hp a b c ha hbc
  let m : J := ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩), ⟨ha, hbc⟩⟩
  have hn : 0 ≤ orient s x := orient_nn s hx
  have hab : orient s x = |x| := by cases s <;> first
    | exact (abs_of_nonpos hx).symm
    | exact (abs_of_nonneg hx).symm
  have e := bd m (orient s x, t, p) ⟨hn, hp⟩
  simp only [reflF, reflX, orient_twice, Nine.jet] at e
  rw [hab] at e
  exact (exp_bound_rate (low m (mem_univ _)) (hC m) x e).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun m _ => hC m) (Finset.mem_univ m))
      (Real.exp_pos _).le)
end FreeQ1Bar
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem c4StagePack_exists_q1cand_tail_all
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ C₃ κ₃ : ℝ, 0 < C₃ ∧ 0 < κ₃ ∧ ∀ (side : Side) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) →
      ∀ (ξ t p : ℝ), ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side)
        (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
          (c4StagePiecesQ2P2 i4 fixed remaining) side σ) a b c ξ t p| ≤ C₃ * Real.exp (-κ₃ * |ξ|) := by
  let T := q2Tube i4 fixed remaining
  obtain ⟨Amm, lmm, hAmm, hlmm, hamm⟩ :=
    FreeQ1Bar.common_side_sigma i4 fixed remaining .minus (-1) (Or.inl rfl)
  obtain ⟨Amp, lmp, hAmp, hlmp, hamp⟩ :=
    FreeQ1Bar.common_side_sigma i4 fixed remaining .minus 1 (Or.inr rfl)
  obtain ⟨Bpm, mpm, hBpm, hmpm, hbpm⟩ :=
    FreeQ1Bar.common_side_sigma i4 fixed remaining .plus (-1) (Or.inl rfl)
  obtain ⟨Bpp, mpp, hBpp, hmpp, hbpp⟩ :=
    FreeQ1Bar.common_side_sigma i4 fixed remaining .plus 1 (Or.inr rfl)
  let C₃ := 1 + max (max Amm Amp) (max Bpm Bpp)
  let κ₃ := min (min lmm lmp) (min mpm mpp)
  have hC₃ : 0 < C₃ := by
    have h0 : 0 ≤ max (max Amm Amp) (max Bpm Bpp) :=
      le_trans hAmm (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have hκ₃ : 0 < κ₃ := lt_min (lt_min hlmm hlmp) (lt_min hmpm hmpp)
  refine ⟨C₃, κ₃, hC₃, hκ₃, fun side σ hσ x t p hx hp a b c ha2 hbc => ?_⟩
  have hp' : |p - p₀ t| < T.rad := by rwa [q2Tube_rad]
  have step : ∀ {C k : ℝ}, 0 ≤ C → C ≤ C₃ → κ₃ ≤ k →
      |familyJet (layerDomain side)
        (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
          (c4StagePiecesQ2P2 i4 fixed remaining) side σ) a b c x t p| ≤ C * Real.exp (-k * |x|) →
      |familyJet (layerDomain side)
        (q1cand (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E)
          (c4StagePiecesQ2P2 i4 fixed remaining) side σ) a b c x t p| ≤ C₃ * Real.exp (-κ₃ * |x|) :=
    fun {C k} hC hCC hkk hbd =>
      (exp_bound_rate hkk hC x hbd).trans (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)
  rcases hσ with rfl | rfl <;> cases side
  · exact step hAmm (by linarith [le_max_left Amm Amp, le_max_left (max Amm Amp) (max Bpm Bpp)])
      (le_trans (min_le_left _ _) (min_le_left _ _)) (hamm x t p hx hp' a b c ha2 hbc)
  · exact step hBpm (by linarith [le_max_left Bpm Bpp, le_max_right (max Amm Amp) (max Bpm Bpp)])
      (le_trans (min_le_right _ _) (min_le_left _ _)) (hbpm x t p hx hp' a b c ha2 hbc)
  · exact step hAmp (by linarith [le_max_right Amm Amp, le_max_left (max Amm Amp) (max Bpm Bpp)])
      (le_trans (min_le_left _ _) (min_le_right _ _)) (hamp x t p hx hp' a b c ha2 hbc)
  · exact step hBpp (by linarith [le_max_right Bpm Bpp, le_max_right (max Amm Amp) (max Bpm Bpp)])
      (le_trans (min_le_right _ _) (min_le_right _ _)) (hbpp x t p hx hp' a b c ha2 hbc)
end Rev128SecondOrderBarrier
