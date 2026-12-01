import SingularPerturbation.SecondOrder.Rev128SecQ1FreeRegular

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier.FreeQ1
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20 HalfLineResponse
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
abbrev ODom (T : Tube P φm φp p₀) := Ici (0:ℝ) ×ˢ parameterDomain p₀ T.rad
def OutBound (T : Tube P φm φp p₀) (f : X → ℝ) := ∃ C ≥ 0, ∀ z ∈ ODom T, |f z| ≤ C
def Decay (T : Tube P φm φp p₀) (f : X → ℝ) := ∃ C k, 0 ≤ C ∧ 0 < k ∧ ∀ z ∈ ODom T, |f z| ≤ C * Real.exp (-k*z.1)
def Germ (T : Tube P φm φp p₀) (n : ℕ) (f : X → ℝ) := ∀ z ∈ ODom T, ContDiffAt ℝ n f z
noncomputable abbrev jpar (θ : Par) (f : X → ℝ) := dir f θ.vec
noncomputable def tailX (f : X → ℝ) (z : X) := tailFlux (fun y => f (y,z.2)) z.1
variable {U : Tube P φm φp p₀} {f g : X → ℝ}
namespace Decay
theorem congr (b : Decay U f) (e : ∀ z ∈ ODom U, f z = g z) : Decay U g := by obtain ⟨C,k,hC,hk,H⟩ := b; exact ⟨C,k,hC,hk,fun z hz => e z hz ▸ H z hz⟩
theorem um (h : OutBound U f) (d : Decay U g) : Decay U (fun z => f z*g z) := by
  obtain ⟨B,hB,b⟩ := h; obtain ⟨C,k,hC,hk,c⟩ := d; refine ⟨B*C,k,mul_nonneg hB hC,hk,fun z hz => ?_⟩
  rw [abs_mul,mul_assoc]; exact mul_le_mul (b z hz) (c z hz) (abs_nonneg _) hB
theorem add (h : Decay U f) (d : Decay U g) : Decay U (fun z => f z+g z) := by
  obtain ⟨B,l,hB,hl,b⟩ := h; obtain ⟨C,k,hC,hk,c⟩ := d; refine ⟨B+C,min l k,add_nonneg hB hC,lt_min hl hk,fun z hz => ?_⟩
  rw [add_mul]; apply (abs_add_le _ _).trans (add_le_add ((b z hz).trans ?_) ((c z hz).trans ?_)) <;> apply mul_le_mul_of_nonneg_left _ (by assumption) <;> apply Real.exp_le_exp.mpr <;> nlinarith [min_le_left l k,min_le_right l k,(show 0 ≤ z.1 from hz.1),mul_nonneg (sub_nonneg.mpr (min_le_left l k)) (show 0 ≤ z.1 from hz.1),mul_nonneg (sub_nonneg.mpr (min_le_right l k)) (show 0 ≤ z.1 from hz.1)]
theorem flux (h : Decay U f) : Decay U (tailX f) := by
  obtain ⟨C,k,hC,hk,H⟩ := h
  exact ⟨C/k,k,div_nonneg hC hk.le,hk,fun z hz => tail_bound hk (fun y hy => H (y,z.2) ⟨hy,hz.2⟩) hz.1⟩
end Decay
include i in
theorem reflect_decay {f : X → ℝ} {n : ℕ} (h : RB T s n f) : Decay T (reflF s f) := by
  obtain ⟨C,k,hC,hk,b⟩ := h.exp i
  refine ⟨C,k,hC,hk,?_⟩; rintro ⟨x,t,p⟩ ⟨hx,hp⟩
  simpa only [reflF,reflX,orient_abs,abs_of_nonneg (show 0 ≤ x from hx)] using b (orient s x) t p ⟨orient_mem s hx,hp⟩
local notation "Fo" => (F P φm φp E s)
local notation "G" => (fluxX Fo)
local notation "bo" => (b P φm φp s)
local notation "Y" => (responseX bo G (fun t => -corr P φm φp E s t))
theorem Germ.dir {n : ℕ} (h : Germ U (n+1) f) (v : X) : Germ U n (Nine.dir f v) := fun z hz => ((h z hz).fderiv_right (m := n) (by norm_cast)).clm_apply contDiffAt_const
theorem Germ.along {n : ℕ} (h : Germ U (n+1) f) (θ : Par) (z : X) (hz : z ∈ ODom U) : HasDerivAt (fun u => f (θ.line z u)) (jpar θ f z) (θ.val z) := by
  have hd := ((h z hz).differentiableAt (by simp)).hasFDerivAt
  cases θ with
  | time => exact hd.comp_hasDerivAt (f := Par.time.line z) _ (par_line _ _)
  | level => exact hd.comp_hasDerivAt (f := Par.level.line z) _ (par_line _ _)
include i in
theorem near_out (θ : Par) {z : X} (hz : z ∈ ODom T) : ∀ᶠ u in 𝓝 (θ.val z), θ.line z u ∈ ODom T := by
  have hn := (tube_open T i).mem_nhds hz.2
  cases θ with
  | time => exact Filter.mem_of_superset ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hn) fun _ hu => ⟨hz.1,hu⟩
  | level => exact Filter.mem_of_superset ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hn) fun _ hu => ⟨hz.1,hu⟩
include i in
theorem src_out_decay : Decay T Fo := reflect_decay T i s (src_two T i s .time .time).low.1
include i in
theorem src_out_decay1 (θ : Par) : Decay T (jpar θ Fo) := by
  have hc : Germ T 2 Fo := fun z hz => F_cd T i s hz.1 hz.2
  apply (reflect_decay T i s (src_two T i s θ θ).high.1).congr
  intro z hz; have hh := (hc.along θ z hz).deriv; cases θ <;> exact hh
include i in
theorem src_out_decay2 (θ η : Par) : Decay T (jpar η (jpar θ Fo)) := by
  have hc : Germ T 2 Fo := fun z hz => F_cd T i s hz.1 hz.2
  apply (reflect_decay T i s (along_bd T s (src_two T i s θ η).high)).congr
  intro z hz
  have eq : (fun u => along θ (src P φm φp E s) (reflX s (η.line z u))) =ᶠ[𝓝 (η.val z)] fun u => jpar θ Fo (η.line z u) := by
    filter_upwards [near_out T i η hz] with u hu
    have hh := (hc.along θ (η.line z u) hu).deriv; cases θ <;> exact hh
  have hh := eq.deriv_eq.trans (((hc.dir θ.vec).along η z hz).deriv)
  cases η <;> exact hh
include i in
theorem tail_has {f : X → ℝ} {n : ℕ} (θ : Par) (hc : Germ T (n+1) f) (h : Decay T f) (hd : Decay T (jpar θ f)) {z : X} (hz : z ∈ ODom T) :
    HasDerivAt (fun u => tailX f (θ.line z u)) (tailX (jpar θ f) z) (θ.val z) := by
  let S := {u | θ.line z u ∈ ODom T}
  have hs : S ∈ 𝓝 (θ.val z) := near_out T i θ hz
  have aux {k : ℕ} {A : X → ℝ} (hA : Germ T k A) {v : V2} (hv : v ∈ parameterDomain p₀ T.rad) : ContinuousOn (fun y => A (y,v)) (Ici 0) :=
    fun x hx => ((hA (x,v) ⟨hx,hv⟩).continuousAt.comp (f := fun y => (y,v)) (by fun_prop)).continuousWithinAt
  obtain ⟨C,k,_,hk,b⟩ := h; obtain ⟨D,l,_,hl,d⟩ := hd
  let u0 := θ.val z; let μ := volume.restrict (Ioi z.1)
  have sub : Ioi z.1 ⊆ Ici 0 := fun _ hy => (show 0 ≤ z.1 from hz.1).trans hy.le
  have meas {m : ℕ} {A : X → ℝ} (a : Germ T m A) {v : V2} (hv : v ∈ parameterDomain p₀ T.rad) := ((aux a hv).mono sub).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have eq0 : θ.line z u0 = z := by cases θ <;> rfl
  have hI := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := u0) (s := S)
    (F := fun u y => f (y,(θ.line z u).2)) (F' := fun u y => jpar θ f (y,(θ.line z u).2))
    (bound := fun y => D*Real.exp (-l*y)) hs (Filter.mem_of_superset hs (fun u hu => meas hc hu.2))
    (by rw [eq0]; exact tail_integrable (aux hc hz.2) hk (fun y hy => b (y,z.2) ⟨hy,hz.2⟩) hz.1)
    (by rw [eq0]; exact meas (hc.dir θ.vec) hz.2)
    ((ae_restrict_mem (μ := volume) (s := Ioi z.1) measurableSet_Ioi).mono fun y hy u hu => d (y,(θ.line z u).2) ⟨sub hy,hu.2⟩)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) z.1).const_mul D)
    ((ae_restrict_mem (μ := volume) (s := Ioi z.1) measurableSet_Ioi).mono fun y hy u hu => by
      have hh := hc.along θ (y,(θ.line z u).2) ⟨sub hy,hu.2⟩; cases θ <;> exact hh)
  have hh := hI.2.neg; rw [eq0] at hh; cases θ <;> exact hh
include i in
theorem flux_tails (θ η : Par) : Decay T G ∧ Decay T (jpar θ G) ∧ Decay T (jpar η (jpar θ G)) := by
  have hf : Germ T 2 Fo := fun z hz => F_cd T i s hz.1 hz.2
  have hg : Germ T 2 G := fun z hz => flux_cd T i s hz.1 hz.2
  have h0 z (hz : z ∈ ODom T) : G z = tailX Fo z := flux_eq T i s hz.1 hz.2
  have e (a : Par) z (hz : z ∈ ODom T) : jpar a G z = tailX (jpar a Fo) z := by
    apply (hg.along a z hz).deriv.symm.trans
    have ev : (fun u => G (a.line z u)) =ᶠ[𝓝 (a.val z)] fun u => tailX Fo (a.line z u) := (near_out T i a hz).mono (fun u hu => h0 _ hu)
    exact ev.deriv_eq.trans ((tail_has T i a hf (src_out_decay T i s) (src_out_decay1 T i s a) hz).deriv)
  refine ⟨(src_out_decay T i s).flux.congr (fun z hz => (h0 z hz).symm),(src_out_decay1 T i s θ).flux.congr (fun z hz => (e θ z hz).symm),?_⟩
  apply (src_out_decay2 T i s θ η).flux.congr; intro z hz; symm
  apply ((hg.dir θ.vec).along η z hz).deriv.symm.trans
  have ev : (fun u => jpar θ G (η.line z u)) =ᶠ[𝓝 (η.val z)] fun u => tailX (jpar θ Fo) (η.line z u) := (near_out T i η hz).mono (fun u hu => e θ _ hu)
  exact ev.deriv_eq.trans ((tail_has T i η (hf.dir θ.vec) (src_out_decay1 T i s θ) (src_out_decay2 T i s θ η) hz).deriv)
end Rev128SecondOrderBarrier.FreeQ1
