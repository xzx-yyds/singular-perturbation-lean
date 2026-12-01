import SingularPerturbation.SecondOrder.Rev128SecQ1FreeFlux

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier.FreeQ1
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20 HalfLineResponse
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
local notation "bo" => (b P φm φp s)
theorem eq_response {v b f : ℝ → ℝ} (hb : ContinuousOn b (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hv : ∀ y ≥ 0, HasDerivWithinAt v (b y * v y + f y) (Ici 0) y) {x : ℝ} (hx : 0 ≤ x) :
    v x = response b f (v 0) x := by
  let h := fun y => Real.exp (anti b y)
  have hh y (hy : 0 ≤ y) : HasDerivWithinAt h (b y * h y) (Ici 0) y := by
    simpa only [h,mul_comm] using (anti_deriv hb hy).exp
  have eq := variation_segment .plus (U := v) (H := h) hv hh (fun y _ => (Real.exp_pos _).ne') hf hx
  simpa only [h,response,anti,intervalIntegral.integral_same,Real.exp_zero,inv_one,mul_one,div_one,div_eq_mul_inv,Real.exp_neg,mul_comm] using eq
include i in
theorem coercivity : ∃ M R μ : ℝ, 0 ≤ M ∧ 0 ≤ R ∧ 0 < μ ∧
    (∀ z ∈ ODom T, |bo z| ≤ M) ∧ ∀ z ∈ ODom T, R ≤ z.1 → bo z ≤ -μ := by
  obtain ⟨δ,hδ,Hδ⟩ := exists_outerCoeff_lower i s
  obtain ⟨M,hM,H⟩ := co_ub T i s (B_sp i s)
  obtain ⟨C,k,_,hk,bd⟩ := (delta_rb T i s).exp i
  obtain ⟨R,hR,br⟩ := LayerTailSign.tail_radius (C := C) hk (half_pos hδ)
  refine ⟨M,R,δ/2,hM,hR.le,half_pos hδ,?_,?_⟩
  · rintro ⟨x,t,p⟩ ⟨hx,hp⟩; have h := H (orient s x) t p ⟨orient_mem s hx,hp⟩
    have abs_orient (a : ℝ) : |orient s a| = |a| := orient_abs s a
    change |orient s _| ≤ M; rw [abs_orient]; exact h.trans_eq (mul_one _)
  · rintro ⟨x,t,p⟩ ⟨hx,hp⟩ hRx
    have h := bd (orient s x) t p ⟨orient_mem s hx,hp⟩
    rw [orient_abs,abs_of_nonneg (show 0 ≤ x from hx)] at h
    have dd := h.trans (br x hRx)
    have e : δ ≤ |layerAbar P φm φp s t| := Hδ t
    change |Rev128SecondOrderBarrier.layerA P φm φp s (orient s x) t p - layerAbar P φm φp s t| ≤ δ / 2 at dd
    cases s with
    | minus =>
      have hm : 0 < layerAbar P φm φp .minus t := i.h.sign_m _ (interface_mem_left i t)
      rw [abs_of_pos hm] at e; simp only [orient] at dd; change -Rev128SecondOrderBarrier.layerA P φm φp .minus (-x) t p ≤ _; linarith [(abs_le.mp dd).1]
    | plus =>
      have hm : layerAbar P φm φp .plus t < 0 := i.h.sign_p _ (interface_mem_right i t)
      rw [abs_of_neg hm] at e; simp only [orient] at dd; change Rev128SecondOrderBarrier.layerA P φm φp .plus x t p ≤ _; linarith [(abs_le.mp dd).2]
def IVP (T : Tube P φm φp p₀) (b V H : X → ℝ) := ∀ v ∈ parameterDomain p₀ T.rad, ∀ x ≥ 0,
  HasDerivWithinAt (fun y => V (y,v)) (b (x,v)*V (x,v)+H (x,v)) (Ici 0) x
theorem Germ.slice {n : ℕ} {f : X → ℝ} (h : Germ T n f) {v : V2} (hv : v ∈ parameterDomain p₀ T.rad) : ContinuousOn (fun x => f (x,v)) (Ici 0) :=
  fun x hx => ((h (x,v) ⟨hx,hv⟩).continuousAt.comp (f := fun y => (y,v)) (by fun_prop)).continuousWithinAt
include i in
theorem ivp_decay {V H : X → ℝ} (h : IVP T bo V H) (hc : ∀ v ∈ parameterDomain p₀ T.rad, ContinuousOn (fun x => H (x,v)) (Ici 0))
    (h0 : OutBound T (atZero V)) (hH : Decay T H) : Decay T V := by
  obtain ⟨M,R,μ,hM,hR,hm,cap,sign⟩ := coercivity T i s
  obtain ⟨D,hD,ini⟩ := h0; obtain ⟨G,k,hG,hk,force⟩ := hH
  let l := min μ k / 2
  have hl : 0 < l := half_pos (lt_min hm hk)
  have hlμ : l < μ := (half_lt_self (lt_min hm hk)).trans_le (min_le_left _ _)
  have hlk : l ≤ k := (half_le_self (lt_min hm hk).le).trans (min_le_right _ _)
  refine ⟨Real.exp ((M+μ)*R)*(D+G/(μ-l)),l,mul_nonneg (Real.exp_pos _).le (add_nonneg hD (div_nonneg hG (sub_nonneg.mpr hlμ.le))),hl,?_⟩
  rintro ⟨x,v⟩ ⟨hx,hv⟩
  have cb : ContinuousOn (fun y => bo (y,v)) (Ici 0) := Germ.slice T (n := 3) (f := bo) (fun z hz => b_cd T i s hz.1 hz.2) hv
  have eq := eq_response cb (hc v hv) (h v hv) hx
  rw [eq]; exact response_bound cb hM hD hG hm hR hlμ hlk (fun y hy => cap (y,v) ⟨hy,hv⟩) (fun y hy => sign (y,v) ⟨hR.trans hy,hv⟩ hy) (fun y hy => force (y,v) ⟨hy,hv⟩) (ini (0,v) ⟨show (0:ℝ) ≤ 0 from le_rfl,hv⟩) hx
end Rev128SecondOrderBarrier.FreeQ1
