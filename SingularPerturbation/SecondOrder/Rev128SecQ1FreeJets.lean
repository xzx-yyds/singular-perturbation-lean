import SingularPerturbation.SecondOrder.Rev128SecQ1FreeVolterra

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier.FreeQ1
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20 HalfLineResponse
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
local notation "bo" => (b P φm φp s)
local notation "G" => (fluxX (F P φm φp E s))
local notation "dd" => (fun z : X => -corr P φm φp E s (Prod.fst (Prod.snd z)))
local notation "Y" => (responseX bo G (fun t => -corr P φm φp E s t))
local notation "L" => (fun z : X => bo z * Y z + G z)
include i
private theorem transport {f h : X → ℝ} {c : ℝ} (hc : Germ T 2 h) (θ η : Par) (u : Two θ η T s (UB T s) f)
    (eq : ∀ z ∈ ODom T, h z = c*f (reflX s z)) : OutBound T h ∧ OutBound T (jpar θ h) ∧ OutBound T (jpar η (jpar θ h)) := by
  have bound {v w : X → ℝ} (b : UB T s v) (e : ∀ z ∈ ODom T, w z = c*v (reflX s z)) : OutBound T w := by
    obtain ⟨B,hB,b⟩ := b; refine ⟨|c| * B,mul_nonneg (abs_nonneg _) hB,fun z hz => ?_⟩
    rw [e z hz,abs_mul]; exact mul_le_mul_of_nonneg_left ((b _ _ _ ⟨orient_mem s hz.1,hz.2⟩).trans_eq (mul_one B)) (abs_nonneg _)
  have step {V W dV : X → ℝ} {a : Par} {n : ℕ} (d : Has a T s V dV) (reg : Germ T (n+1) W) (e : ∀ z ∈ ODom T, W z = c*V (reflX s z)) z (hz : z ∈ ODom T) : jpar a W z = c*dV (reflX s z) := by
    have hh := (d (orient s z.1) z.2.1 z.2.2 ⟨orient_mem s hz.1,hz.2⟩).const_mul c
    have ev : (fun u => W (a.line z u)) =ᶠ[𝓝 (a.val z)] fun u => c*V (reflX s (a.line z u)) := (near_out T i a hz).mono fun u hu => e _ hu
    exact (reg.along a z hz).deriv.symm.trans (ev.deriv_eq.trans (by cases a <;> exact hh.deriv))
  have e1 := step u.has hc eq
  have de := canonical T s u.high
  exact ⟨bound u.low.1 eq,bound u.high.1 e1,bound (along_bd T s u.high) (step de (hc.dir θ.vec) e1)⟩
private theorem cg : Germ T 2 G := fun _ hz => flux_cd T i s hz.1 hz.2
private theorem cy : Germ T 2 Y := fun _ hz => Y_cd T i s hz.1 hz.2
private theorem cb : Germ T 2 bo := fun _ hz => (b_cd T i s hz.1 hz.2).of_le (by norm_num)
private theorem cd : Germ T 2 dd := by
  have h : ContDiff ℝ 2 (corr P φm φp E s) := by cases s <;> first | exact Vm_contDiff_two i | exact Vp_contDiff_two i
  exact fun _ _ => (h.neg.comp (show ContDiff ℝ 2 (fun z : X => z.2.1) by fun_prop)).contDiffAt
private theorem cl : Germ T 2 L := fun z hz => ((cb T i s z hz).mul (cy T i s z hz)).add (cg T i s z hz)
theorem coef_bounds (θ η : Par) : OutBound T bo ∧ OutBound T (jpar θ bo) ∧ OutBound T (jpar η (jpar θ bo)) := by
  apply transport T i s (c := orient s 1) (cb T i s) θ η (adv_two T i s θ η)
  intro z _; cases s <;> simp [b,orient,reflX]
theorem boundary_bounds (θ η : Par) : OutBound T dd ∧ OutBound T (jpar θ dd) ∧ OutBound T (jpar η (jpar θ dd)) := by
  apply transport T i s (c := -1) (cd T i s) θ η (corr_two T i s θ η)
  intro z _; simp [reflX]
omit i in
theorem Germ.prodDir {T : Tube P φm φp p₀} {f g h : X → ℝ} {n : ℕ} (a : Par) (hf : Germ T (n+1) f) (hg : Germ T (n+1) g) (hh : Germ T (n+1) h) {z : X} (hz : z ∈ ODom T) :
    jpar a (fun z => f z*g z + h z) z = jpar a f z*g z + f z*jpar a g z + jpar a h z := by
  have H : Germ T (n+1) (fun z => f z*g z + h z) := fun z hz => ((hf z hz).mul (hg z hz)).add (hh z hz)
  have h1 := ((hf.along a z hz).mul (hg.along a z hz)).add (hh.along a z hz)
  cases a <;> exact (H.along _ z hz).unique h1
local notation "J1" => (fun a z => jpar a bo z * Y z + jpar a G z)
local notation "J2" => (fun a e z => (jpar e (jpar a bo) z * Y z + jpar a bo z * jpar e Y z) + jpar e bo z * jpar a Y z + jpar e (jpar a G) z)
private theorem decVol {V d h H : X → ℝ} (w : Volterra T V d h) (g : Germ T 0 h) (cH : Germ T 0 H)
    (e : ∀ z ∈ ODom T, h z = bo z * V z + H z) (bd : OutBound T d) (bH : Decay T H) : Decay T V := by
  apply ivp_decay T i s (H := H) _ (fun _ hv => cH.slice T hv) _ bH
  · intro v hv x hx; rw [← e (x,v) ⟨hx,hv⟩]; exact w.dx T (fun _ hv => g.slice T hv) hx hv
  · obtain ⟨D,hD,b⟩ := bd; refine ⟨D,hD,fun z hz => ?_⟩; change |V (0,z.2)| ≤ D; rw [w.zero T hz.2]; exact b _ ⟨show (0:ℝ) ≤ 0 from le_rfl,hz.2⟩
theorem value_decay : Decay T Y := decVol T i s (Y_volterra T i s) (fun z hz => (cl T i s z hz).of_le (by norm_num)) (fun z hz => (cg T i s z hz).of_le (by norm_num)) (fun _ _ => rfl) (boundary_bounds T i s .time .time).1 (flux_tails T i s .time .time).1
private theorem w1 (θ : Par) : Volterra T (jpar θ Y) (jpar θ dd) (jpar θ L) := (Y_volterra T i s).par T i (cy T i s) (cd T i s) (cl T i s) θ
private theorem c1 (θ : Par) : Germ T 1 (J1 θ) := fun z hz => (((cb T i s).dir θ.vec z hz).mul ((cy T i s z hz).of_le (by norm_num))).add ((cg T i s).dir θ.vec z hz)
private theorem e1 (θ : Par) {z : X} (hz : z ∈ ODom T) : jpar θ L z = bo z*jpar θ Y z + J1 θ z := by rw [Germ.prodDir θ (cb T i s) (cy T i s) (cg T i s) hz]; ring
theorem first_decay (θ : Par) : Decay T (jpar θ Y) := by
  apply decVol T i s (w1 T i s θ) (fun z hz => ((cl T i s).dir θ.vec z hz).of_le (by norm_num)) (fun z hz => (c1 T i s θ z hz).of_le (by norm_num)) (fun _ hz => e1 T i s θ hz) (boundary_bounds T i s θ θ).2.1
  exact ((value_decay T i s).um (coef_bounds T i s θ θ).2.1).add (flux_tails T i s θ θ).2.1
private theorem e2 (θ η : Par) {z : X} (hz : z ∈ ODom T) : jpar η (jpar θ L) z = bo z*jpar η (jpar θ Y) z + J2 θ η z := by
  have a := cb T i s; have v := cy T i s; have g := cg T i s
  have ev : (fun u => jpar θ L (η.line z u)) =ᶠ[𝓝 (η.val z)] fun u => bo (η.line z u)*jpar θ Y (η.line z u)+J1 θ (η.line z u) :=
    (near_out T i η hz).mono fun _ h => e1 T i s θ h
  have ch := ((a.along η z hz).mul ((v.dir θ.vec).along η z hz)).add (((((a.dir θ.vec).along η z hz).mul (v.along η z hz))).add ((g.dir θ.vec).along η z hz))
  have eq := (((cl T i s).dir θ.vec).along η z hz).deriv.symm.trans ev.deriv_eq
  apply eq.trans; apply ch.deriv.trans
  cases η <;> dsimp only [Par.val,Par.line] <;> ring
theorem second_decay (θ η : Par) : Decay T (jpar η (jpar θ Y)) := by
  have a := cb T i s; have v := cy T i s; have g := cg T i s; have l := cl T i s
  have w := (w1 T i s θ).par T i (v.dir θ.vec) ((cd T i s).dir θ.vec) (l.dir θ.vec) η
  refine decVol T i s w ((l.dir θ.vec).dir η.vec) (H := J2 θ η) ?_ (fun _ h => e2 T i s θ η h) (boundary_bounds T i s θ η).2.2 ?_
  · intro z h
    apply ContDiffAt.add _ (((g.dir θ.vec).dir η.vec) z h)
    apply ContDiffAt.add _ ((((a.dir η.vec) z h).of_le (m := 0) (by norm_num)).mul (((v.dir θ.vec) z h).of_le (by norm_num)))
    exact (((((a.dir θ.vec).dir η.vec) z h).mul ((v z h).of_le (by norm_num)))).add ((((a.dir θ.vec) z h).of_le (m := 0) (by norm_num)).mul (((v.dir η.vec) z h).of_le (by norm_num)))
  · have d0 := value_decay T i s; have d1 := first_decay T i s
    exact (((d0.um (coef_bounds T i s θ η).2.2).add ((d1 η).um (coef_bounds T i s θ η).2.1)).add ((d1 θ).um (coef_bounds T i s η θ).2.1)).add (flux_tails T i s θ η).2.2
end Rev128SecondOrderBarrier.FreeQ1
