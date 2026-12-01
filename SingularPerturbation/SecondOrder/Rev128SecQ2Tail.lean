import SingularPerturbation.SecondOrder.Rev128SecQ2TailBase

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
namespace FreeQ2
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
variable (remaining : Pieces) (s : Side)
local notation "T" => q2Tube i4 fixed remaining
local notation "D" => instPieces i4 fixed remaining
local notation "qq" => (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s)
local notation "Fo" => (fun z : X => q2SourceExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
  (E := E) D s (reflX s z))
local notation "G" => (fun z : X => orient s 1 * q2AccExt (P := P) (φm := φm) (φp := φp)
  (p₀ := p₀) (E := E) D s (reflX s z))
local notation "Y" => (fun z : X => q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
  (E := E) D s (reflX s z))
local notation "bo" => (FreeQ1.b P φm φp s)
noncomputable def q2L (z : X) : ℝ :=
  FreeQ1.b P φm φp s z * q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) D s (reflX s z) + G z
private theorem hp' {t p : ℝ} (hp : |p - p₀ t| < (q2Tube i4 fixed remaining).rad) :
    |p - p₀ t| < (c4StagePack i4 fixed).r_com := by
  rwa [q2Tube_rad] at hp
private theorem orient_apply_eq_mul (s : Side) (x : ℝ) : orient s x = orient s 1 * x := by
  cases s <;> simp [orient]
noncomputable def q2Ax0 (side : Side) (p : ℝ) (ξ t : ℝ) : ℝ :=
  derivWithin (fun u => sideA P side u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
    (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
noncomputable def q2CoefExt (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  hestenesExt side (fun x w => q2Coef (P := P) (φm := φm) (φp := φp) side w.2 x w.1)
noncomputable def q2Ax0Ext (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  hestenesExt side (fun x w => q2Ax0 (P := P) (φm := φm) (φp := φp) side w.2 x w.1)
noncomputable def q2AxExt (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  hestenesExt side (fun x w => q2Ax (P := P) (φm := φm) (φp := φp) side w.2 x w.1)
noncomputable def q2XXExt (D₂ : Pieces) (side : Side) : ℝ × (ℝ × ℝ) → ℝ :=
  hestenesExt side (fun x w => familyXiXi (layerDomain side) (q2cand (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) D₂ side) x w.1 w.2)
theorem q2XXExt_eq (D₂ : Pieces) (side : Side) {z : ℝ × (ℝ × ℝ)}
    (hz : z.1 ∈ layerDomain side) :
    q2XXExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D₂ side z =
      familyXiXi (layerDomain side) (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) D₂ side) z.1 z.2.1 z.2.2 :=
  hestenesExt_eq_on side _ hz
theorem q2CoefExt_eq (side : Side) {z : ℝ × (ℝ × ℝ)} (hz : z.1 ∈ layerDomain side) :
    q2CoefExt (P := P) (φm := φm) (φp := φp) side z =
      q2Coef (P := P) (φm := φm) (φp := φp) side z.2.2 z.1 z.2.1 :=
  hestenesExt_eq_on side _ hz
theorem q2Ax0Ext_eq (side : Side) {z : ℝ × (ℝ × ℝ)} (hz : z.1 ∈ layerDomain side) :
    q2Ax0Ext (P := P) (φm := φm) (φp := φp) side z =
      q2Ax0 (P := P) (φm := φm) (φp := φp) side z.2.2 z.1 z.2.1 :=
  hestenesExt_eq_on side _ hz
theorem q2AxExt_eq (side : Side) {z : ℝ × (ℝ × ℝ)} (hz : z.1 ∈ layerDomain side) :
    q2AxExt (P := P) (φm := φm) (φp := φp) side z =
      q2Ax (P := P) (φm := φm) (φp := φp) side z.2.2 z.1 z.2.1 :=
  hestenesExt_eq_on side _ hz
theorem q2AxExt_eq_mul (side : Side) {z : ℝ × (ℝ × ℝ)} (hz : z.1 ∈ layerDomain side) :
    q2AxExt (P := P) (φm := φm) (φp := φp) side z =
      q2Ax0Ext (P := P) (φm := φm) (φp := φp) side z *
        q2PhiExt (P := P) (φm := φm) (φp := φp) side z := by
  rw [q2AxExt_eq side hz, q2Ax0Ext_eq side hz, q2PhiExt_eq side hz]
  rfl
private theorem coefExt_reg (z : X) (hz : z ∈ ODom T) :
    ContDiffAt ℝ 1 (fun y : X => q2CoefExt (P := P) (φm := φm) (φp := φp) s (reflX s y)) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have h : ContDiffOn ℝ 1 (q2CoefExt (P := P) (φm := φm) (φp := φp) s)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    contDiffOn_hestenesExt hU (c4StagePack_q2Coef_contDiffOn i4 fixed remaining s)
  have h' : ContDiffAt ℝ 1 (q2CoefExt (P := P) (φm := φm) (φp := φp) s) (reflX s z) :=
    h.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)
  exact h'.comp z (refl_cd s 1).contDiffAt
private theorem ax0Ext_reg (z : X) (hz : z ∈ ODom T) :
    ContDiffAt ℝ 1 (fun y : X => q2Ax0Ext (P := P) (φm := φm) (φp := φp) s (reflX s y)) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hA := @contDiffOn_A02f P φm φp p₀ E s (c4StagePieces i4 fixed remaining)
    (c4StagePack i4 fixed).r_com i4.toSimple (fun _ => rfl)
    ((instLaws i4 fixed remaining).Q0_family_class s) (instLaws i4 fixed remaining).tube_inside
  have h : ContDiffOn ℝ 1 (q2Ax0Ext (P := P) (φm := φm) (φp := φp) s)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    contDiffOn_hestenesExt hU (hA.congr (fun z hz => by
    simp only [q2Ax0, A02f]
    have hphase := (instLaws i4 fixed remaining).tube_inside z.2.1 z.2.2 hz.2
    have hu : outer φm φp s (P.x0 z.2.1) z.2.1 + Q0cand P φm φp s z.1 z.2.1 z.2.2 ∈
        Icc P.stateLo P.stateHi :=
      Ioo_subset_Icc_self (Q0cand_amp_mem i4.toSimple hphase.1 hphase.2 hz.1)
    have hx : P.x0 z.2.1 ∈ sideInterval P s z.2.1 :=
      x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside z.2.1)
    exact (dirc_u_eq (P := P) (E := E) (side := s) (t := z.2.1) i4.toSimple hu hx).symm))
  have h' : ContDiffAt ℝ 1 (q2Ax0Ext (P := P) (φm := φm) (φp := φp) s) (reflX s z) :=
    h.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)
  exact h'.comp z (refl_cd s 1).contDiffAt
private theorem axExt_reg (z : X) (hz : z ∈ ODom T) :
    ContDiffAt ℝ 1 (fun y : X => q2AxExt (P := P) (φm := φm) (φp := φp) s (reflX s y)) z := by
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have h : ContDiffOn ℝ 1 (q2AxExt (P := P) (φm := φm) (φp := φp) s)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    contDiffOn_hestenesExt hU (c4StagePack_q2Ax_contDiffOn i4 fixed remaining s)
  have h' : ContDiffAt ℝ 1 (q2AxExt (P := P) (φm := φm) (φp := φp) s) (reflX s z) :=
    h.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)
  exact h'.comp z (refl_cd s 1).contDiffAt
private theorem has_of_eq {θ : Par} {f g df : X → ℝ}
    (h : Has θ T s f df) (e : ∀ x t p, OK T s x t p → f (x, t, p) = g (x, t, p)) :
    Has θ T s g df := by
  intro x t p hOK
  apply (h x t p hOK).congr_of_eventuallyEq
  filter_upwards [near_line T i4.toSimple s θ hOK] with v hv
  exact (e _ _ _ hv).symm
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
    cases θ <;>
      simpa only [reflF, reflX, Par.line, Par.val, Function.comp_def] using hh)
  rw [heq]
  exact b z hz
private theorem Ldec : Decay T (q2L i4 fixed remaining s) :=
  ((value_decay i4 fixed remaining s).um (FreeQ1.coef_bounds T i4.toSimple s .time .time).1).add
    (flux_tails i4 fixed remaining s .time).1
private theorem Lpdec (a : Par) : Decay T (jpar a (q2L i4 fixed remaining s)) := by
  have b0 : Germ T 1 bo := fun _ h =>
    (FreeQ1.b_cd T i4.toSimple s h.1 h.2).of_le (by norm_num)
  have y0 : Germ T 1 Y := fun _ h => Y_cd i4 fixed remaining s _ h
  have g0 : Germ T 1 G := fun _ h => G_cd i4 fixed remaining s _ h
  exact ((((value_decay i4 fixed remaining s).um (FreeQ1.coef_bounds T i4.toSimple s a a).2.1).add
    ((first_decay i4 fixed remaining s a).um (FreeQ1.coef_bounds T i4.toSimple s a a).1)).add
    (flux_tails i4 fixed remaining s a).2).congr (fun _ hz =>
      (Germ.prodDir a b0 y0 g0 hz).symm)
private theorem sx0 (z : X) (hz : z ∈ ODom T) : reflF s (sx s qq 0) z = Y z := by
  simpa only [reflF, reflX, sx, iteratedDerivWithin_zero] using
    (Y_eq i4 fixed remaining s z hz).symm
private theorem sx1 (z : X) (hz : z ∈ ODom T) : reflF s (sx s qq 1) z = orient s 1 * q2L i4 fixed remaining s z := by
  have hL : Germ T 1 (q2L i4 fixed remaining s) := fun w hw => L_cd i4 fixed remaining s w hw
  have dx := (Y_volterra i4 fixed remaining s).dx T (fun _ hv => hL.slice T hv) hz.1 hz.2
  have eq (u : ℝ) (hu : u ∈ layerDomain s) : qq u z.2.1 z.2.2 = Y (orient s u, z.2) := by
    have h := (Y_eq i4 fixed remaining s (orient s u, z.2) ⟨orient_nn s hu, hz.2⟩).symm
    rwa [orient_twice] at h
  have hx := orient_mem s (x := z.1) hz.1
  simp only [reflF, reflX, sx, iteratedDerivWithin_one]
  cases s with
  | plus =>
    have H := (dx.congr eq (eq _ hx)).derivWithin (layerDomain_uniqueDiff .plus hx)
    simpa only [layerDomain, reflX, orient, one_mul, q2L] using H
  | minus =>
    have H := hasDerivWithinAt_neg_comp_neg (a := -z.1) (by rw [neg_neg]; exact dx)
    have HH := (H.congr eq (eq _ hx)).derivWithin (layerDomain_uniqueDiff .minus hx)
    simpa only [layerDomain, reflX, orient, neg_one_mul, Prod.mk.eta, q2L] using HH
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
    {z : X} (hz : z ∈ ODom T) :
    jpar θ (fun w => c * f w) z = c * jpar θ f z := by
  have hcf : Germ T 1 (fun w => c * f w) := fun w hw => contDiffAt_const.mul (hf w hw)
  exact (hcf.along θ z hz).unique ((hf.along θ z hz).const_mul c)
private theorem jpar_add {f g : X → ℝ} (θ : Par) (hf : Germ T 1 f) (hg : Germ T 1 g)
    {z : X} (hz : z ∈ ODom T) :
    jpar θ (fun w => f w + g w) z = jpar θ f z + jpar θ g z := by
  have hfg : Germ T 1 (fun w => f w + g w) := fun w hw => (hf w hw).add (hg w hw)
  exact (hfg.along θ z hz).unique ((hf.along θ z hz).add (hg.along θ z hz))
private theorem jpar_eq_of_eq {f g : X → ℝ} (θ : Par) (hf : Germ T 1 f) (hg : Germ T 1 g)
    (e : ∀ z ∈ ODom T, f z = g z) {z : X} (hz : z ∈ ODom T) :
    jpar θ f z = jpar θ g z := by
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
private theorem second_repr (z : X) (hz : z ∈ ODom T) :
    reflF s (q2XXExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s) z =
      (orient s 1 • (reflF s (q2CoefExt (P := P) (φm := φm) (φp := φp) s) z * q2L i4 fixed remaining s z)) +
      reflF s (q2AxExt (P := P) (φm := φm) (φp := φp) s) z * Y z + Fo z := by
  let A := reflF s (q2CoefExt (P := P) (φm := φm) (φp := φp) s)
  let AX := reflF s (q2AxExt (P := P) (φm := φm) (φp := φp) s)
  have h := c4StagePack_q2cand_equation i4 fixed remaining s
    (ξ := orient s z.1) (t := z.2.1) (p := z.2.2)
    (orient_mem s hz.1) (hp' i4 fixed remaining hz.2)
  have hY : q2candExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      D s (orient s z.1, z.2) = q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
        D s (orient s z.1) z.2.1 z.2.2 := Y_eq i4 fixed remaining s z hz
  have hA : q2CoefExt (P := P) (φm := φm) (φp := φp) s (orient s z.1, z.2) =
      q2Coef (P := P) (φm := φm) (φp := φp) s z.2.2 (orient s z.1) z.2.1 := by
    simpa only [reflX] using q2CoefExt_eq s (z := reflX s z) (orient_mem s hz.1)
  have hAX : q2AxExt (P := P) (φm := φm) (φp := φp) s (orient s z.1, z.2) =
      q2Ax (P := P) (φm := φm) (φp := φp) s z.2.2 (orient s z.1) z.2.1 := by
    simpa only [reflX] using q2AxExt_eq s (z := reflX s z) (orient_mem s hz.1)
  have hXX : q2XXExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s
      (orient s z.1, z.2) = familyXiXi (layerDomain s) (q2cand (P := P) (φm := φm)
        (φp := φp) (p₀ := p₀) (E := E) D s) (orient s z.1) z.2.1 z.2.2 :=
    q2XXExt_eq D s (orient_mem s hz.1)
  have hX : familyXi (layerDomain s) (q2cand (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) D s) (orient s z.1) z.2.1 z.2.2 =
      orient s 1 * q2L i4 fixed remaining s z := by
    simpa only [sx, iteratedDerivWithin_one, reflF, reflX, familyXi] using
      sx1 i4 fixed remaining s z hz
  have hsrc : q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      D s z.2.2 (orient s z.1) z.2.1 = Fo z := by
    simpa only [q2Src, q2OutSrc, reflX] using (Fo_eq i4 fixed remaining s z hz).symm
  change familyXiXi (layerDomain s) (q2cand (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) D s) (orient s z.1) z.2.1 z.2.2 -
    q2Coef (P := P) (φm := φm) (φp := φp) s z.2.2 (orient s z.1) z.2.1 *
      familyXi (layerDomain s) (q2cand (P := P) (φm := φm) (φp := φp)
        (p₀ := p₀) (E := E) D s) (orient s z.1) z.2.1 z.2.2 -
    q2Ax (P := P) (φm := φm) (φp := φp) s z.2.2 (orient s z.1) z.2.1 *
      q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s
        (orient s z.1) z.2.1 z.2.2 =
    q2Src (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      D s z.2.2 (orient s z.1) z.2.1 at h
  rw [hX, hsrc, ← hXX, ← hY, ← hA, ← hAX] at h
  change q2XXExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s
      (orient s z.1, z.2) - A z * (orient s 1 * q2L i4 fixed remaining s z) -
    AX z * Y z = Fo z at h
  change q2XXExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s
      (orient s z.1, z.2) = orient s 1 * (A z * q2L i4 fixed remaining s z) +
    AX z * Y z + Fo z
  cases s <;> simp only [orient, neg_one_mul, one_mul, smul_eq_mul] at * <;> linear_combination h
private theorem second_x : Decay T (reflF s (sx s qq 2)) := by
  let A := reflF s (q2CoefExt (P := P) (φm := φm) (φp := φp) s)
  let AX := reflF s (q2AxExt (P := P) (φm := φm) (φp := φp) s)
  have aB : OutBound T A := by
    obtain ⟨B, hB, H⟩ := FreeQ1.coef_bounds T i4.toSimple s .time .time |>.1
    refine ⟨B, hB, fun z hz => ?_⟩
    have hb := H z hz
    have heq : A z = orient s 1 * FreeQ1.b P φm φp s z := by
      change q2CoefExt (P := P) (φm := φm) (φp := φp) s (reflX s z) =
        orient s 1 * FreeQ1.b P φm φp s z
      rw [q2CoefExt_eq s (orient_mem s hz.1)]
      cases s <;> simp [FreeQ1.b, q2Coef, layerA, pack, reflX, phiA, outerT, orient]
    rw [heq, abs_mul]
    simpa only [show |orient s 1| = 1 by cases s <;> simp [orient], one_mul] using hb
  have axB : OutBound T AX := by
    obtain ⟨C, hC, H⟩ := exists_coef_deriv_bound i4.toSimple s
    obtain ⟨B, hB, φ⟩ := (phi_first T i4.toSimple s .time).1.ub i4.toSimple
    refine ⟨C * B, mul_nonneg hC hB, fun z hz => ?_⟩
    change |q2AxExt (P := P) (φm := φm) (φp := φp) s (reflX s z)| ≤ C * B
    rw [q2AxExt_eq s (orient_mem s hz.1)]
    have h : OK T s (orient s z.1) z.2.1 z.2.2 := ⟨orient_mem s hz.1, hz.2⟩
    exact (abs_mul _ _).le.trans (mul_le_mul
      (H _ _ (st_mem T i4.toSimple s (x := orient s z.1) (t := z.2.1) (p := z.2.2) h))
      ((φ _ _ _ h).trans_eq (mul_one _)) (abs_nonneg _) hC)
  have b0 := (value_decay i4 fixed remaining s).um axB
  have b1 := Decay.factor i4 fixed remaining (c := orient s 1) (Ldec i4 fixed remaining s |>.um aB)
    (fun _ _ => rfl)
  exact ((b1.add b0).add (src_decay i4 fixed remaining s)).congr
    (fun z hz => (second_repr i4 fixed remaining s z hz).symm.trans
      (by simpa only [sx, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
        familyXi, familyXiXi, reflF, reflX] using
        q2XXExt_eq D s (z := (orient s z.1, z.2)) (orient_mem s hz.1)))
private theorem second_x_ext : Decay T (reflF s (q2XXExt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) D s)) := by
  apply (second_x i4 fixed remaining s).congr
  intro z hz
  simpa only [sx, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
    familyXi, familyXiXi, reflF, reflX] using
    (q2XXExt_eq D s (z := reflX s z) (orient_mem s hz.1)).symm
private theorem second_reg : Germ T 1 (reflF s (q2XXExt (P := P) (φm := φm) (φp := φp)
  (p₀ := p₀) (E := E) D s)) := by
  intro z hz
  have hU := isOpen_parameterDomain (contDiff_p0 i4.toSimple).continuous
    (c4StagePack i4 fixed).r_com
  have hSecond : ContDiffOn ℝ 1 (fun y : ℝ × (ℝ × ℝ) => familyXiXi (layerDomain s)
      (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s) y.1 y.2.1 y.2.2)
      (layerDomain s ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) := by
    intro y hy
    have hA := c4StagePack_q2Coef_contDiffOn i4 fixed remaining s y hy
    have hX := c4StagePack_q2Ax_contDiffOn i4 fixed remaining s y hy
    have hY := c4StagePack_q2cand_parameter_regular i4 fixed remaining s y hy
    have hG := c4StagePack_q2Acc_contDiffOn i4 fixed remaining s y hy
    have hL := (((contDiffWithinAt_const (c := orient s 1)).mul hA).mul hY).add
      ((contDiffWithinAt_const (c := orient s 1)).mul hG)
    have h := (hX.mul hY).add (((((contDiffWithinAt_const (c := orient s 1)).mul hA).mul hL)).add
      (c4StagePack_q2Source_contDiffOn_one i4 fixed remaining s y hy))
    apply h.congr_of_eventuallyEq_of_mem
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_rad : |w.2.2 - p₀ w.2.1| < (q2Tube i4 fixed remaining).rad := by
      have h' : |w.2.2 - p₀ w.2.1| < (c4StagePack i4 fixed).r_com := by
        simpa only [parameterDomain, Set.mem_ofPred_eq] using hw.2
      rwa [q2Tube_rad]
    have H := second_repr i4 fixed remaining s (reflX s w) ⟨orient_nn s hw.1, hw_rad⟩
    simp only [reflF, reflX, orient_twice, q2L, q2XXExt_eq D s hw.1,
      q2CoefExt_eq s hw.1, q2AxExt_eq s hw.1, q2candExt_eq D s hw.1,
      q2AccExt_eq D s hw.1, q2SourceExt_eq D s hw.1, smul_eq_mul] at H
    refine H.trans ?_
    have hb : FreeQ1.b P φm φp s (orient s w.1, w.2) = orient s 1 *
        q2Coef (P := P) (φm := φm) (φp := φp) s w.2.2 w.1 w.2.1 := by
      simp only [FreeQ1.b, reflX, orient_twice, Prod.mk.eta, layerA, pack,
        phiA, outerT, q2Coef]
      exact orient_apply_eq_mul s _
    rw [hb]
    simp only [q2Src]
    ring
    exact hy
  have h : ContDiffOn ℝ 1 (q2XXExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) D s)
      ((univ : Set ℝ) ×ˢ parameterDomain p₀ (c4StagePack i4 fixed).r_com) :=
    contDiffOn_hestenesExt hU hSecond
  have h' : ContDiffAt ℝ 1 (q2XXExt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    D s) (reflX s z) :=
    h.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp' i4 fixed remaining hz.2⟩)
  exact h'.comp z (refl_cd s 1).contDiffAt
private theorem second_par (θ : Par) :
    Decay T (jpar θ (fun z => orient s 1 *
      (reflF s (q2CoefExt (P := P) (φm := φm) (φp := φp) s) z * q2L i4 fixed remaining s z) +
      reflF s (q2AxExt (P := P) (φm := φm) (φp := φp) s) z * Y z + Fo z)) := by
  let A := reflF s (q2CoefExt (P := P) (φm := φm) (φp := φp) s)
  let AX := reflF s (q2AxExt (P := P) (φm := φm) (φp := φp) s)
  have aB : OutBound T A := by
    obtain ⟨B, hB, H⟩ := FreeQ1.coef_bounds T i4.toSimple s .time .time |>.1
    refine ⟨B, hB, fun z hz => ?_⟩
    have hb := H z hz
    have heq : A z = orient s 1 * FreeQ1.b P φm φp s z := by
      change q2CoefExt (P := P) (φm := φm) (φp := φp) s (reflX s z) =
        orient s 1 * FreeQ1.b P φm φp s z
      rw [q2CoefExt_eq s (orient_mem s hz.1)]
      cases s <;> simp [FreeQ1.b, q2Coef, layerA, pack, reflX, phiA, outerT, orient]
    rw [heq, abs_mul]
    simpa only [show |orient s 1| = 1 by cases s <;> simp [orient], one_mul] using hb
  have axB : OutBound T AX := by
    obtain ⟨C, hC, H⟩ := exists_coef_deriv_bound i4.toSimple s
    obtain ⟨B, hB, φ⟩ := (phi_first T i4.toSimple s .time).1.ub i4.toSimple
    refine ⟨C * B, mul_nonneg hC hB, fun z hz => ?_⟩
    change |q2AxExt (P := P) (φm := φm) (φp := φp) s (reflX s z)| ≤ C * B
    rw [q2AxExt_eq s (orient_mem s hz.1)]
    have h : OK T s (orient s z.1) z.2.1 z.2.2 := ⟨orient_mem s hz.1, hz.2⟩
    exact (abs_mul _ _).le.trans (mul_le_mul
      (H _ _ (st_mem T i4.toSimple s (x := orient s z.1) (t := z.2.1) (p := z.2.2) h))
      ((φ _ _ _ h).trans_eq (mul_one _)) (abs_nonneg _) hC)
  have aD : OutBound T (jpar θ A) := by
    have hp := coeff_pair T i4.toSimple s (B_sp i4.toSimple s) θ
    have ha := has_of_eq i4 fixed remaining s
      (g := q2CoefExt (P := P) (φm := φm) (φp := φp) s) hp.2.choose_spec.1
      (fun x t p hOK => by
        have he := q2CoefExt_eq (P := P) (φm := φm) (φp := φp) s (z := (x, t, p)) hOK.1
        simpa only [Nine.B, state, co, phiA, outerT, q2Coef, Function.uncurry,
          FullJets.pack, reflF, reflX] using he.symm)
    simpa only [A] using outBound_jpar_of_has i4 fixed remaining s ha
      hp.2.choose_spec.2 (fun z hz => coefExt_reg i4 fixed remaining s z hz)
  have axD : OutBound T (jpar θ AX) := by
    have up := coeff_pair T i4.toSimple s ((B_sp i4.toSimple s).dir i4.toSimple (1, 0)) θ
    have pp := phi_first T i4.toSimple s θ
    have hAx0 (x t p : ℝ) (hOK : OK T s x t p) :
        co (dirK P (Nine.B (P := P) s) (1, 0)) (state P φm φp s) (x, t, p) =
          q2Ax0Ext (P := P) (φm := φm) (φp := φp) s (x, t, p) := by
      simp only [co, state]
      have hphase := (instLaws i4 fixed remaining).tube_inside t p (hp' i4 fixed remaining hOK.2)
      have hdir := dirK_fst_eq_deriv (j := Nine.B (P := P) s)
        ((B_sp i4.toSimple s).cd.of_le (by norm_num))
        (Q0cand_amp_mem i4.toSimple hphase.1 hphase.2 hOK.1) t
      have hd := (sideA_hasDerivAt_interior i4.toSimple s (t := t)
        (Q0cand_amp_mem i4.toSimple hphase.1 hphase.2 hOK.1)).deriv
      exact (hdir.trans hd).trans (q2Ax0Ext_eq s (z := (x, t, p)) hOK.1).symm
    have hu := has_of_eq i4 fixed remaining s
      (g := q2Ax0Ext (P := P) (φm := φm) (φp := φp) s) up.2.choose_spec.1 hAx0
    have hdu := up.2.choose_spec.2
    have hphi := has_of_eq i4 fixed remaining s
      (g := q2PhiExt (P := P) (φm := φm) (φp := φp) s) pp.2.choose_spec.1
      (fun x t p hOK => (q2PhiExt_eq s (z := (x, t, p)) hOK.1).symm)
    have hb := ((hdu.um pp.1).add (up.1.um pp.2.choose_spec.2)).ub i4.toSimple
    have hax := has_of_eq i4 fixed remaining s (g := q2AxExt (P := P) (φm := φm)
      (φp := φp) s) (hu.mul hphi)
      (fun x t p hOK => (q2AxExt_eq_mul s (z := (x, t, p)) hOK.1).symm)
    have hb' : UB T s (fun z => up.2.choose z * q2PhiExt (P := P) (φm := φm)
        (φp := φp) s z + q2Ax0Ext (P := P) (φm := φm) (φp := φp) s z * pp.2.choose z) :=
      hb.congr (fun x t p hOK => by
        rw [q2Ax0Ext_eq s (z := (x, t, p)) hOK.1, q2PhiExt_eq s (z := (x, t, p)) hOK.1]
        have h0 := (hAx0 x t p hOK).trans (q2Ax0Ext_eq s (z := (x, t, p)) hOK.1)
        rw [← h0]
        rfl)
    simpa only [AX] using outBound_jpar_of_has i4 fixed remaining s hax hb'
      (fun z hz => axExt_reg i4 fixed remaining s z hz)
  have hAL : Decay T (jpar θ (fun z => orient s 1 * (A z * q2L i4 fixed remaining s z))) := by
    apply Decay.factor i4 fixed remaining (c := orient s 1)
      ((Rev128SecondOrderBarrier.FreeQ1.Decay.um aD (Ldec i4 fixed remaining s)).add
        (Rev128SecondOrderBarrier.FreeQ1.Decay.um aB (Lpdec i4 fixed remaining s θ)))
    intro z hz
    have hprod : Germ T 1 (fun w => A w * q2L i4 fixed remaining s w) :=
      fun w hw => (coefExt_reg i4 fixed remaining s w hw).mul (L_cd i4 fixed remaining s w hw)
    have hm := jpar_mul i4 fixed remaining θ (f := A) (g := q2L i4 fixed remaining s)
      (fun w hw => coefExt_reg i4 fixed remaining s w hw)
      (fun w hw => L_cd i4 fixed remaining s w hw) hz
    have hc := jpar_const_mul i4 fixed remaining θ (orient s 1) hprod hz
    exact hc.trans (congrArg (fun r => orient s 1 * r) hm)
  have hAX : Decay T (jpar θ (fun z => AX z * Y z)) := by
    apply ((Rev128SecondOrderBarrier.FreeQ1.Decay.um axD (value_decay i4 fixed remaining s)).add
      (Rev128SecondOrderBarrier.FreeQ1.Decay.um axB (first_decay i4 fixed remaining s θ))).congr
    intro z hz
    exact (jpar_mul i4 fixed remaining θ
      (fun w hw => axExt_reg i4 fixed remaining s w hw)
      (fun w hw => Y_cd i4 fixed remaining s w hw) hz).symm
  apply ((hAL.add hAX).add (src_decay1 i4 fixed remaining s θ)).congr
  intro z hz
  symm
  have hc : Germ T 1 (fun w => orient s 1 * (A w * q2L i4 fixed remaining s w)) :=
    fun w hw => contDiffAt_const.mul ((coefExt_reg i4 fixed remaining s w hw).mul
      (L_cd i4 fixed remaining s w hw))
  have hx : Germ T 1 (fun w => AX w * Y w) :=
    fun w hw => (axExt_reg i4 fixed remaining s w hw).mul (Y_cd i4 fixed remaining s w hw)
  have h1 := jpar_add i4 fixed remaining θ
    (f := fun w => orient s 1 * (A w * q2L i4 fixed remaining s w) + AX w * Y w)
    (g := Fo) (fun w hw => (hc w hw).add (hx w hw))
    (fun w hw => Fo_cd i4 fixed remaining s w hw) hz
  have h2 := jpar_add i4 fixed remaining θ
    (f := fun w => orient s 1 * (A w * q2L i4 fixed remaining s w)) (g := fun w => AX w * Y w)
    hc hx hz
  exact h1.trans (congrArg (fun r => r + jpar θ Fo z) h2)
private theorem second_par_ext (θ : Par) :
    Decay T (jpar θ (reflF s (q2XXExt (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) D s))) := by
  let R : X → ℝ := fun z => orient s 1 *
    (reflF s (q2CoefExt (P := P) (φm := φm) (φp := φp) s) z * q2L i4 fixed remaining s z) +
    reflF s (q2AxExt (P := P) (φm := φm) (φp := φp) s) z * Y z + Fo z
  have hR : Germ T 1 R := fun w hw =>
    ((contDiffAt_const.mul ((coefExt_reg i4 fixed remaining s w hw).mul
      (L_cd i4 fixed remaining s w hw))).add ((axExt_reg i4 fixed remaining s w hw).mul
        (Y_cd i4 fixed remaining s w hw))).add (Fo_cd i4 fixed remaining s w hw)
  apply (second_par i4 fixed remaining s θ).congr
  intro z hz
  exact (jpar_eq_of_eq i4 fixed remaining θ (second_reg i4 fixed remaining s) hR
    (second_repr i4 fixed remaining s) hz).symm
private theorem per_jet {a b c : ℕ} (ha : a ≤ 2) (hbc : b + c ≤ 1) :
    Decay T (reflF s (Nine.jet s qq a b c)) := by
  have Yreg : Germ T 1 Y := fun z hz => Y_cd i4 fixed remaining s z hz
  have reduce (a b c : ℕ) (hbc : b + c ≤ 1) (k : ℝ) (h : X → ℝ) (H : Germ T 1 h)
      (e : ∀ z ∈ ODom T, reflF s (sx s qq a) z = k * h z)
      (b0 : Decay T h) (bt : ∀ θ, Decay T (jpar θ h)) : Decay T (reflF s (Nine.jet s qq a b c)) := by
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
  · exact reduce 0 b c (by omega) 1 _ Yreg (fun z hz => (sx0 i4 fixed remaining s z hz).trans
      (one_mul _).symm) (value_decay i4 fixed remaining s) (first_decay i4 fixed remaining s)
  · exact reduce 1 b c (by omega) (orient s 1) _ (fun z hz => L_cd i4 fixed remaining s z hz)
      (sx1 i4 fixed remaining s) (Ldec i4 fixed remaining s) (Lpdec i4 fixed remaining s)
  · exact reduce 2 b c (by omega) 1 _ (second_reg i4 fixed remaining s)
      (fun z hz => by
        simpa only [sx, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
          familyXi, familyXiXi, reflF, reflX, one_mul] using
          (q2XXExt_eq D s (z := reflX s z) (orient_mem s hz.1)).symm)
      (second_x_ext i4 fixed remaining s)
      (second_par_ext i4 fixed remaining s)
private theorem common_side : ∃ C k, 0 ≤ C ∧ 0 < k ∧ ∀ x t p, x ∈ layerDomain s →
    |p - p₀ t| < (q2Tube i4 fixed remaining).rad → ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
    |familyJet (layerDomain s) qq a b c x t p| ≤ C * Real.exp (-k * |x|) := by
  classical
  let J := {j : Fin 3 × Fin 3 × Fin 3 // j.1.val ≤ 2 ∧ j.2.1.val + j.2.2.val ≤ 1}
  have H (j : J) := per_jet i4 fixed remaining s j.property.1 j.property.2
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
end FreeQ2
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem c4StagePack_exists_Q2cand_tail_all
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) :
    ∃ C₂ κ₂ : ℝ, 0 < C₂ ∧ 0 < κ₂ ∧ ∀ (side : Side) (ξ t p : ℝ),
      ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side)
        (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
          (instPieces i4 fixed remaining) side) a b c ξ t p| ≤ C₂ * Real.exp (-κ₂ * |ξ|) := by
  let T := q2Tube i4 fixed remaining
  obtain ⟨A, l, hA, hl, ha⟩ := FreeQ2.common_side i4 fixed remaining .minus
  obtain ⟨B, m, hB, hm, hb⟩ := FreeQ2.common_side i4 fixed remaining .plus
  have hCA : A ≤ 1 + max A B := by linarith [le_max_left A B]
  have hCB : B ≤ 1 + max A B := by linarith [le_max_right A B]
  refine ⟨1 + max A B, min l m, by linarith [le_max_left A B], lt_min hl hm, ?_⟩
  intro side x t p hx hp a b c ha2 hbc
  have hp' : |p - p₀ t| < T.rad := by rwa [q2Tube_rad]
  cases side with
  | minus => exact (exp_bound_rate (min_le_left l m) hA x
      (ha x t p hx hp' a b c ha2 hbc)).trans (mul_le_mul_of_nonneg_right hCA (Real.exp_pos _).le)
  | plus => exact (exp_bound_rate (min_le_right l m) hB x
      (hb x t p hx hp' a b c ha2 hbc)).trans (mul_le_mul_of_nonneg_right hCB (Real.exp_pos _).le)
theorem c4StagePack_exists_Q2cand_tail_all_piecesWithQ2
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) (fixed : Fixed P φm φp p₀ Qm Qp)
    (remaining : Pieces) (p2 : ℝ → ℝ) (q1 : Side → ℝ → Family) (delta : ℝ) :
    ∃ C₂ κ₂ : ℝ, 0 < C₂ ∧ 0 < κ₂ ∧ ∀ (side : Side) (ξ t p : ℝ),
      ξ ∈ layerDomain side → |p - p₀ t| < (c4StagePack i4 fixed).r_com →
      ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side)
        ((piecesWithQ2 (instPieces i4 fixed remaining)
          (q2cand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
            (instPieces i4 fixed remaining)) p2 q1 delta).Q2 side) a b c ξ t p| ≤
        C₂ * Real.exp (-κ₂ * |ξ|) :=
  c4StagePack_exists_Q2cand_tail_all i4 fixed remaining
end Rev128SecondOrderBarrier
