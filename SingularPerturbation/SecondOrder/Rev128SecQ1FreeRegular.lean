import SingularPerturbation.SecondOrder.Rev128SecQ1FreeMass

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20
namespace FreeQ1
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
def orient : Side → ℝ → ℝ | .minus,x => -x | .plus,x => x
def reflX (s : Side) (z : X) : X := (orient s z.1,z.2)
def reflF (s : Side) (f : X → ℝ) (z : X) := f (reflX s z)
theorem orient_mem {x : ℝ} (hx : 0 ≤ x) : orient s x ∈ layerDomain s := by cases s <;> first | exact neg_nonpos.mpr hx | exact hx
theorem orient_nn {x : ℝ} (hx : x ∈ layerDomain s) : 0 ≤ orient s x := by cases s <;> first | exact neg_nonneg.mpr hx | exact hx
theorem orient_twice (x : ℝ) : orient s (orient s x) = x := by cases s <;> simp [orient]
theorem orient_abs (x : ℝ) : |orient s x| = |x| := by cases s <;> simp [orient]
theorem refl_cd (n : ℕ) : ContDiff ℝ n (reflX s) := by cases s <;> unfold reflX orient <;> fun_prop
noncomputable def F (P : EquationData) (φm φp : Field) (E : ℝ) (s : Side) := reflF s (src P φm φp E s)
noncomputable def b (P : EquationData) (φm φp : Field) (s : Side) (z : X) := orient s (pack (Rev128SecondOrderBarrier.layerA P φm φp s) (reflX s z))
noncomputable def antiX (f : X → ℝ) (z : X) := ∫ y in (0:ℝ)..z.1, f (y,z.2)
noncomputable def fluxX (f : X → ℝ) (z : X) := antiX f z - mass (volume.restrict (Ioi 0)) f z.2
noncomputable def responseX (b g : X → ℝ) (d : ℝ → ℝ) (z : X) := Real.exp (antiX b z) * (d z.2.1 + antiX (fun w => Real.exp (-antiX b w) * g w) z)
local notation "Ω" => (parameterDomain p₀ T.rad)
local notation "Fo" => (F P φm φp E s)
local notation "bo" => (b P φm φp s)
local notation "Y" => (responseX bo (fluxX Fo) (fun t => -corr P φm φp E s t))
include i in
theorem tube_open : IsOpen Ω := by
  exact isOpen_lt ((continuous_snd.sub ((contDiff_p0 i).continuous.comp continuous_fst)).abs) continuous_const
include i in
theorem F_cd {x : ℝ} {v : V2} (hx : 0 ≤ x) (hv : v ∈ Ω) : ContDiffAt ℝ 2 Fo (x,v) :=
  (src_cd T i s (x := orient s x) (t := v.1) (p := v.2) ⟨orient_mem s hx,hv⟩).comp (f := reflX s) (x,v) (refl_cd s 2).contDiffAt
include i in
theorem b_cd {x : ℝ} {v : V2} (hx : 0 ≤ x) (hv : v ∈ Ω) : ContDiffAt ℝ 3 bo (x,v) := by
  have hp := T.inPhase hv
  let z := reflX s (x,v)
  have hz := orient_mem s hx
  have ht : ContDiff ℝ 3 (fun w : X => w.2.1) := by fun_prop
  have hu : ContDiffAt ℝ 3 (state P φm φp s) z := ((outerT_contDiff i s).comp ht).contDiffAt.add (Q0cand_contDiffAt i hz hp)
  have h := (B_sp i s).cd.contDiffAt (stateStrip_mem_nhds (t := v.1) (Q0cand_amp_mem i hp.1 hp.2 hz))
  have ha : ContDiffAt ℝ 3 (pack (Rev128SecondOrderBarrier.layerA P φm φp s)) z := h.comp (f := fun w : X => (state P φm φp s w,w.2.1)) z (hu.prodMk ht.contDiffAt)
  have hh := ha.comp (f := reflX s) (x,v) (refl_cd s 3).contDiffAt
  cases s with
  | minus => exact hh.neg
  | plus => exact hh
private theorem refl_along (θ : Par) (f : X → ℝ) : along θ (reflF s f) = reflF s (along θ f) := by cases θ <;> rfl
include i in
private theorem dom_of_reflect {f g : X → ℝ} {n : ℕ} (B : RB T s n f)
    (e : ∀ x > 0, ∀ v ∈ Ω, g (x,v) = f (orient s x,v))
    (hc : ∀ x > 0, ∀ v ∈ Ω, ContinuousAt g (x,v)) : MassDom (Ioi 0) Ω (volume.restrict (Ioi 0)) g := by
  obtain ⟨C,k,_,hk,H⟩ := B.exp i
  refine ⟨hc,funCover C k hk H⟩
where funCover C k (hk : 0 < k) (H : ∀ x t p, OK T s x t p → |f (x,t,p)| ≤ C*Real.exp (-k*|x|)) :
        ∃ B : ℝ → ℝ, Integrable B (volume.restrict (Ioi 0)) ∧ ∀ x ∈ Ioi (0:ℝ), ∀ v ∈ Ω, |g (x,v)| ≤ B x := by
        refine ⟨fun x => C*Real.exp (-k*|x|), (integrableOn_exp_abs_Ici hk).mono_set Ioi_subset_Ici_self,fun x hx v hv => ?_⟩
        rw [e x hx v hv]; simpa only [orient_abs] using H (orient s x) v.1 v.2 ⟨orient_mem s hx.le,hv⟩
include i in
theorem mass_src_cd {v : V2} (hv : v ∈ Ω) : ContDiffAt ℝ 2 (mass (volume.restrict (Ioi 0)) Fo) v := by
  have cd x (hx : 0 < x) w (hw : w ∈ Ω) := F_cd T i s hx.le hw
  have cd1 (θ : Par) x (hx : 0 < x) w (hw : w ∈ Ω) : ContDiffAt ℝ 1 (dir Fo θ.vec) (x,w) :=
    ((cd x hx w hw).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have eq1 (θ : Par) x (hx : 0 < x) w (hw : w ∈ Ω) : dir Fo θ.vec (x,w) = along θ (src P φm φp E s) (orient s x,w) := by
    have h := (cd x hx w hw).differentiableAt (by norm_num)
    have hh : HasDerivAt (fun u => Fo (θ.line (x,w) u)) (dir Fo θ.vec (x,w)) (θ.val (x,w)) := by
      cases θ with
      | time => exact h.hasFDerivAt.comp_hasDerivAt (f := Par.time.line (x,w)) _ (par_line _ _)
      | level => exact h.hasFDerivAt.comp_hasDerivAt (f := Par.level.line (x,w)) _ (par_line _ _)
    cases θ <;> exact hh.deriv.symm
  have eq2 (θ η : Par) x (hx : 0 < x) w (hw : w ∈ Ω) : dir (dir Fo θ.vec) η.vec (x,w) = along η (along θ (src P φm φp E s)) (orient s x,w) := by
    have d := (cd1 θ x hx w hw).differentiableAt (by norm_num)
    have hh : HasDerivAt (fun u => dir Fo θ.vec (η.line (x,w) u)) (dir (dir Fo θ.vec) η.vec (x,w)) (η.val (x,w)) := by
      cases η with
      | time => exact d.hasFDerivAt.comp_hasDerivAt (f := Par.time.line (x,w)) _ (par_line _ _)
      | level => exact d.hasFDerivAt.comp_hasDerivAt (f := Par.level.line (x,w)) _ (par_line _ _)
    have ok : OK T s (orient s x) w.1 w.2 := ⟨orient_mem s hx.le,hw⟩
    apply hh.deriv.symm.trans
    cases η <;> apply Filter.EventuallyEq.deriv_eq
    · filter_upwards [near_line T i s .time (x := orient s x) ok] with u hu
      exact eq1 θ x hx (u,w.2) hu.2
    · filter_upwards [near_line T i s .level (x := orient s x) ok] with u hu
      exact eq1 θ x hx (w.1,u) hu.2
  apply mass_c2 measurableSet_Ioi (tube_open T i) hv (fun x hx w hw => cd x hx w hw)
  · exact dom_of_reflect T i s (src_two T i s .time .time).low.1 (by intros; rfl) (fun x hx w hw => (cd x hx w hw).continuousAt)
  · intro θ; exact dom_of_reflect T i s (src_two T i s θ θ).high.1 (eq1 θ) (fun x hx w hw => (cd1 θ x hx w hw).continuousAt)
  · intro θ η; exact dom_of_reflect T i s (along_bd T s (src_two T i s θ η).high) (eq2 θ η) (fun x hx w hw => (((cd1 θ x hx w hw).fderiv_right (m := 0) (by norm_num)).clm_apply (contDiffAt_const (c := η.vec))).continuousAt)
theorem antiX_cd {U : Set V2} {f : X → ℝ} {n : ℕ}
    (h : ∀ x ≥ 0, ∀ v ∈ U, ContDiffAt ℝ n f (x,v)) {x : ℝ} {v : V2} (hx : 0 ≤ x) (hv : v ∈ U) : ContDiffAt ℝ n (antiX f) (x,v) := by
  apply contDiffAt_intervalIntegral n (g := fun y z => f (y,z.2)) (a := fun _ => 0) (b := Prod.fst) contDiffAt_const contDiffAt_fst
  intro y hy
  have hy0 : 0 ≤ y := ((uIcc_of_le hx) ▸ hy : y ∈ Icc 0 x).1
  exact (h y hy0 v hv).comp (y,(x,v)) (show ContDiffAt ℝ n (fun w : ℝ × X => (w.1,w.2.2)) _ by fun_prop)
include i in
theorem flux_cd {x : ℝ} {v : V2} (hx : 0 ≤ x) (hv : v ∈ Ω) : ContDiffAt ℝ 2 (fluxX Fo) (x,v) :=
  (antiX_cd (U := Ω) (fun _ hx _ hv => F_cd T i s hx hv) hx hv).sub ((mass_src_cd T i s hv).comp (f := Prod.snd) (x,v) contDiffAt_snd)
include i in
theorem Y_cd {x : ℝ} {v : V2} (hx : 0 ≤ x) (hv : v ∈ Ω) : ContDiffAt ℝ 2 Y (x,v) := by
  have ha y (hy : 0 ≤ y) w (hw : w ∈ Ω) : ContDiffAt ℝ 2 (antiX bo) (y,w) := antiX_cd (U := Ω) (fun _ hx _ hv => (b_cd T i s hx hv).of_le (by norm_num)) hy hw
  have hd : ContDiff ℝ 2 (corr P φm φp E s) := by cases s <;> first | exact Vm_contDiff_two i | exact Vp_contDiff_two i
  have hc : ContDiff ℝ 2 (fun z : X => -corr P φm φp E s z.2.1) := hd.neg.comp (contDiff_fst.comp contDiff_snd)
  exact (ha x hx v hv).exp.mul (hc.contDiffAt.add (antiX_cd (U := Ω) (fun y hy w hw => (ha y hy w hw).neg.exp.mul (flux_cd T i s hy hw)) hx hv))
open DiplomPhysical.Pullback.HalfLineResponse
include i in
theorem flux_eq {x : ℝ} {v : V2} (hx : 0 ≤ x) (hv : v ∈ Ω) : fluxX Fo (x,v) = tailFlux (fun y => Fo (y,v)) x := by
  obtain ⟨C,k,_,hk,bd⟩ := ((src_two T i s .time .time).low.1).exp i
  have hc : ContinuousOn (fun y => Fo (y,v)) (Ici 0) := fun y hy => ((F_cd T i s hy hv).continuousAt.comp (f := fun y : ℝ => (y,v)) (by fun_prop)).continuousWithinAt
  have hb y (hy : 0 ≤ y) : |Fo (y,v)| ≤ C*Real.exp (-k*y) := by
    simpa only [F,reflF,reflX,orient_abs,abs_of_nonneg hy] using bd (orient s y) v.1 v.2 ⟨orient_mem s hy,hv⟩
  have e := intervalIntegral.integral_interval_add_Ioi (tail_integrable hc hk hb (le_refl 0)) (tail_integrable hc hk hb hx)
  unfold fluxX antiX mass tailFlux; dsimp only; linarith only [e]
private theorem response_congr {a b g h : ℝ → ℝ} (d : ℝ) {x : ℝ} (hx : 0 ≤ x)
    (ha : ∀ y ≥ 0, a y = b y) (hg : ∀ y ≥ 0, g y = h y) : response a g d x = response b h d x := by
  have eq y (hy : 0 ≤ y) : anti a y = anti b y := intervalIntegral.integral_congr (fun z hz => ha z (((uIcc_of_le hy) ▸ hz : z ∈ Icc 0 y).1))
  unfold response; rw [eq x hx]; congr 2
  apply intervalIntegral.integral_congr
  intro y hy; have h0 := (((uIcc_of_le hx) ▸ hy : y ∈ Icc 0 x).1); dsimp only; rw [eq y h0,hg y h0]
include i in
theorem actual_response {x t p : ℝ} (hx : 0 ≤ x) (hv : (t,p) ∈ Ω) : Q1cand P φm φp T.q T.q' E s (orient s x) t p = Y (x,t,p) := by
  let Hc := fun y => Q1actual P φm φp T.q T.q' E s (orient s y) t p
  have heq y (hy : 0 ≤ y) : Hc y = Fo (y,t,p) := actual_eq T i s ⟨orient_mem s hy,hv⟩
  have hflux y (hy : 0 ≤ y) : tailFlux Hc y = fluxX Fo (y,t,p) := by
    rw [flux_eq T i s hy hv]; unfold tailFlux; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun z hz => heq z (hy.trans hz.le))
  cases s with
  | plus => exact response_congr _ hx (fun y _ => by change P.Ap (_ + Qcl P φm φp T.q T.q' .plus y t p) _ _ _ = _; rw [Qcl_eq_Q0cand i T.hq T.hq' T.gap (min_le_right T.r _) .plus hv]; rfl) hflux
  | minus =>
    simp only [Q1cand,orient,Q1L,leftY,neg_neg]
    exact response_congr _ hx (fun y _ => by change -P.Am (_ + Qfam P φm φp T.q T.q' .minus p (-y) t) _ _ _ = _; change -P.Am (_ + Qcl P φm φp T.q T.q' .minus (-y) t p) _ _ _ = _; rw [Qcl_eq_Q0cand i T.hq T.hq' T.gap (min_le_right T.r _) .minus hv]; rfl) hflux
end FreeQ1
open FreeQ1
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Q1cand_parameter_regular (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (hd : 0 < d)
    (ht : ∀ t p, |p-p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hD : ∀ s t p, |p-p₀ t| < r → d ≤ layerPhi P φm φp s 0 t p) (s : Side) :
    ContDiffOn ℝ 2 (pack (Q1cand P φm φp q q' E s)) (layerDomain s ×ˢ parameterDomain p₀ (min r (min (q/2) (q'/2)))) := by
  let T : Tube P φm φp p₀ := ⟨q,q',d,r,hq,hq',hd,hg,ht,hD⟩
  have h (z : X) (hz : z ∈ layerDomain s ×ˢ parameterDomain p₀ T.rad) := (Y_cd T i s (orient_nn s hz.1) hz.2).comp (f := reflX s) (x := z) (refl_cd s 2).contDiffAt
  apply (show ContDiffOn ℝ 2 _ _ from fun z hz => (h z hz).contDiffWithinAt).congr
  intro z hz
  have eq := actual_response T i s (x := orient s z.1) (orient_nn s hz.1) hz.2
  rw [orient_twice] at eq; exact eq
theorem Q1cand_familyClass (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (hd : 0 < d)
    (ht : ∀ t p, |p-p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hD : ∀ s t p, |p-p₀ t| < r → d ≤ layerPhi P φm φp s 0 t p) (s : Side) :
    FamilyClass (layerDomain s) p₀ (min r (min (q/2) (q'/2))) (Q1cand P φm φp q q' E s) :=
  familyClass_of_contDiffOn_two (fun _ hx => layerDomain_uniqueDiff s hx) (Q1cand_parameter_regular i hq hq' hg hd ht hD s)
end Rev128SecondOrderBarrier
