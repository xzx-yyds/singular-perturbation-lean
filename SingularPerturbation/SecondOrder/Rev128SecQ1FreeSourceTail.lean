import SingularPerturbation.SecondOrder.Rev128SecQ1FreeSource

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier.FreeQ1
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
variable {θ η : Par} {f g : X → ℝ} {B C D : (X → ℝ) → Prop}
structure Two (θ η : Par) (T : Tube P φm φp p₀) (s : Side) (B : (X → ℝ) → Prop) (f : X → ℝ) : Prop where
  low : Pair η T s B f
  high : Pair η T s B (along θ f)
  has : Has θ T s f (along θ f)
include i
namespace Two
variable {T s}
theorem tr (h : Two θ η T s B f) (op : ∀ {u v}, B u → Agree T s u v → B v) (e : Agree T s f g) : Two θ η T s B g := by
  have tr' : ∀ {u v}, B u → (∀ x t p, OK T s x t p → u (x,t,p) = v (x,t,p)) → B v := fun h e => op h e
  have de := along_congr T i s θ e
  exact ⟨transfer T i s h.low tr' e,transfer T i s h.high tr' de,has_transfer T i s h.has (fun x t p h => (e x t p h).symm) (fun x t p h => (de x t p h).symm)⟩
theorem add (h : Two θ η T s B f) (k : Two θ η T s B g) (ad : ∀ {u v}, B u → B v → B (fun z => u z+v z))
    (tr : ∀ {u v}, B u → Agree T s u v → B v) : Two θ η T s B (fun z => f z+g z) := by
  have hd := h.has.add k.has
  exact ⟨h.low.add k.low ad,transfer T i s (h.high.add k.high ad) (fun h e => tr h e) (fun _ _ _ ok => (hd.val ok).symm),fun x t p ok => (hd.val ok) ▸ hd x t p ok⟩
theorem mul (h : Two θ η T s B f) (k : Two θ η T s C g)
    (op : ∀ {u v}, B u → C v → D (fun z => u z*v z)) (ad : ∀ {u v}, D u → D v → D (fun z => u z+v z))
    (tr : ∀ {u v}, D u → Agree T s u v → D v) : Two θ η T s D (fun z => f z*g z) := by
  have hd := h.has.mul k.has
  have hh := (h.high.mul k.low op ad).add (h.low.mul k.high op ad) ad
  exact ⟨h.low.mul k.low op ad,transfer T i s hh (fun h e => tr h e) (fun _ _ _ ok => (hd.val ok).symm),fun x t p ok => (hd.val ok) ▸ hd x t p ok⟩
omit i in
theorem mono (h : Two θ η T s B f) (op : ∀ {g}, B g → C g) : Two θ η T s C f := ⟨h.low.mono op,h.high.mono op,h.has⟩
end Two
private theorem timeOnly {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hb : ∀ n : ℕ, n ≤ 2 → ∃ M, 0 ≤ M ∧ ∀ t, |iteratedDeriv n v t| ≤ M) (θ η : Par) :
    Two θ η T s (UB T s) (fun z => v z.2.1) := by
  let F (n : ℕ) (z : X) := iteratedDeriv n v z.2.1
  have B (n : ℕ) (hn : n ≤ 2) : UB T s (F n) := by obtain ⟨M,hM,b⟩ := hb n hn; exact ⟨M,hM,fun _ t _ _ => (b t).trans_eq (mul_one _).symm⟩
  have H (a : Par) (n : ℕ) (hn : n < 2) : Pair a T s (UB T s) (F n) := by
    cases a with
    | time => exact ⟨B n (by omega),F (n+1),fun x t p _ => by simpa only [F,Par.line,Par.val,iteratedDeriv_succ] using ((hv.differentiable_iteratedDeriv n (by exact_mod_cast hn)) t).hasDerivAt,B _ (by omega)⟩
    | level => exact ⟨B n (by omega),fun _ => 0,fun x t p _ => hasDerivAt_const p (F n (x,t,p)),bound_const T s 0⟩
  have low (a : Par) : Pair a T s (UB T s) (fun z => v z.2.1) := transfer T i s (H a 0 (by decide)) Bound.congr (by intro x t p _; simp [F])
  refine ⟨low η,?_,canonical T s (low θ)⟩
  cases θ with
  | time => exact transfer T i s (H η 1 (by decide)) Bound.congr (by intro x t p _; simp [F,along,Par.line,Par.val])
  | level => exact transfer T i s (const_pair T s η 0) Bound.congr (by intro x t p _; simp [along,Par.line,Par.val])
local notation "St" => (state P φm φp s)
local notation "O" => (fun z : X => outerT P φm φp s (Prod.fst (Prod.snd z)))
local notation "Q" => (pack (Q0cand P φm φp s))
local notation "Φ" => (pack (layerPhi P φm φp s))
private theorem dq_pair (θ η : Par) : Pair η T s (RB T s 5) (dq P φm φp s θ) := by
  cases θ with
  | level => exact qp_first T i s η
  | time =>
    have b := (dq_bound T i s .time).lift (by decide : 1 ≤ 5)
    have hv := timeQ_one_eq T i s
    cases η with
    | time => exact ⟨b,_,has_transfer T i s (timeQ_has T i s 1 (by decide)) (fun x t p ok => (hv x t p ok).symm) (fun _ _ _ _ => rfl),(u_bound T i s).lift (by decide)⟩
    | level =>
      have e := along_swap T i s (f := Q) (g := Q) (fun _ _ _ _ => rfl) (fun _ _ _ ok => timeQ_cd T i s 0 2 (by decide) ok) .time .level
      have k := along_congr T i s .time (fun _ _ _ ok => (q_has T i s .level).val ok)
      have k' := along_congr T i s .level (fun _ _ _ ok => (q_has T i s .time).val ok)
      have hd := dir_has T s .level (fun _ _ _ ok => (timeQ_cd T i s 1 1 (by decide) ok).differentiableAt (by norm_num))
      have hd' := has_transfer T i s hd (fun x t p ok => (hv x t p ok).symm) (fun _ _ _ _ => rfl)
      exact ⟨b,_,hd',(along_bd T s (qp_first T i s .time)).congr fun x t p ok => (k x t p ok).symm.trans ((e x t p ok).symm.trans ((k' x t p ok).trans (hd'.val ok)))⟩
private theorem de_pair (θ η : Par) : Pair η T s (UB T s) (de P φm φp s θ) := by
  have ho := (outerT_contDiff i s).of_le (m := 2) (by norm_num)
  have h := timeOnly T i s ho (outerT_deriv_bound i s) θ η
  exact transfer T i s h.high Bound.congr (fun _ _ _ ok => (outer_has T i s θ).val ok)
private theorem co_two {j : ℝ × ℝ → ℝ} (hj : SP P 2 j) (θ η : Par) : Two θ η T s (UB T s) (co j St) := by
  have h := ac_has T i s θ (hj.of_le (by decide))
  let a := if θ matches .time then (1:ℝ) else 0
  have bu := coeff_pair T i s (hj.dir i (1,0)) η; have bt := coeff_pair T i s (hj.dir i (0,1)) η
  have w := (de_pair T i s θ η).add ((dq_pair T i s θ η).mono (fun h => h.ub i)) Bound.add
  have H := (bu.mul w Bound.um Bound.add).add (bt.mul (const_pair T s η a) Bound.um Bound.add) Bound.add
  refine ⟨coeff_pair T i s hj η,transfer T i s H Bound.congr ?_,canonical T s (coeff_pair T i s hj θ)⟩
  intro x t p ok; rw [h.val ok]; cases θ <;> rfl
noncomputable def dd (P : EquationData) (φm φp : Field) (s : Side) (j : ℝ × ℝ → ℝ) (θ : Par) (z : X) :=
  co (ju P j) (state P φm φp s) z * dq P φm φp s θ z + Tail20.delta P φm φp s (ju P j) z * de P φm φp s θ z + Tail20.delta P φm φp s (jt P j) z * (if θ matches .time then 1 else 0)
local notation "Δ" => (Tail20.delta P φm φp s)
private theorem delta_has {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) (θ : Par) : Has θ T s (Δ j) (dd P φm φp s j θ) := by
  have h := (ac_has T i s θ (hj.of_le (by omega))).sub (co_has T i s (hj.of_le (by omega)) θ (outer_has T i s θ) (fun _ t _ _ => outerT_mem i s t))
  apply has_transfer T i s h (fun _ _ _ _ => rfl)
  intro x t p _; cases θ <;> simp [dd,Tail20.delta,coD,co] <;> ring
private theorem delta_pair' {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+2) j) (θ : Par) : Pair θ T s (RB T s 5) (Δ j) := by
  have a := (co_ub T i s (hj.dir i (1,0))).um ((dq_bound T i s θ).lift (by cases θ <;> decide : θ.ord ≤ 5))
  have b := ((co_diff T i s (hj.dir i (1,0))).lift (by decide : 0 ≤ 5)).mu (de_bound T i s θ)
  have c := ((co_diff T i s (hj.dir i (0,1))).lift (by decide : 0 ≤ 5)).mu (bound_const T s (if θ matches .time then 1 else 0))
  refine ⟨(co_diff T i s hj).lift (by decide),_,delta_has T i s hj θ,((a.add b).add c).congr ?_⟩
  intro x t p _; cases θ <;> rfl
private theorem delta_two {j : ℝ × ℝ → ℝ} (hj : SP P 3 j) (θ η : Par) : Two θ η T s (RB T s 5) (Δ j) := by
  have h := delta_has T i s hj θ
  have a := (coeff_pair T i s (hj.dir i (1,0)) η).mul (dq_pair T i s θ η) Bound.um Bound.add
  have b := (delta_pair' T i s (hj.dir i (1,0)) η).mul (de_pair T i s θ η) Bound.mu Bound.add
  have c := (delta_pair' T i s (hj.dir i (0,1)) η).mul (const_pair T s η (if θ matches .time then 1 else 0)) Bound.mu Bound.add
  refine ⟨delta_pair' T i s hj η,transfer T i s ((a.add b Bound.add).add c Bound.add) Bound.congr ?_,canonical T s (delta_pair' T i s hj θ)⟩
  intro x t p ok; rw [h.val ok]; cases θ <;> rfl
private theorem lin_two (θ η : Par) : Two θ η T s (PB T s 1) (fun z => z.1) := by
  have h (a : Par) : Has a T s (fun z => z.1) (fun _ => 0) := by intro x t p _; cases a <;> exact hasDerivAt_const _ x
  have z : Pair η T s (PB T s 1) (fun _ => 0) := ⟨⟨0,le_rfl,by simp⟩,fun _ => 0,fun x t p _ => hasDerivAt_const _ (0:ℝ),⟨0,le_rfl,by simp⟩⟩
  have v : PB T s 1 (fun z => z.1) := ⟨1,zero_le_one,by simp⟩
  exact ⟨⟨v,_,h η,z.1⟩,transfer T i s z Bound.congr (fun _ _ _ ok => ((h θ).val ok).symm),fun x t p ok => (h θ).val ok ▸ h θ x t p ok⟩
theorem corr_two (θ η : Par) : Two θ η T s (UB T s) (fun z => corr P φm φp E s z.2.1) := by
  have hc : ContDiff ℝ 2 (corr P φm φp E s) := by cases s <;> first | exact Vm_contDiff_two i | exact Vp_contDiff_two i
  have hp : Function.Periodic (corr P φm φp E s) P.T := by
    cases s with
    | minus => exact (sideFacts_minus i T.hq T.hq' T.gap 0).pv
    | plus => exact (sideFacts_plus i T.hq T.hq' T.gap 0).pv
  exact timeOnly T i s hc (exists_iteratedDeriv_bound i.h.geometry.period_pos hc hp) θ η
omit i in
private theorem ub_lin {f : X → ℝ} (b : UB T s f) : PB T s 1 f := by
  obtain ⟨K,hK,bd⟩ := b; exact ⟨K,hK,fun x t p h => (bd x t p h).trans (mul_le_mul_of_nonneg_left (by simp) hK)⟩
theorem weight_two (θ η : Par) : Two θ η T s (PB T s 1) (weight P φm φp E s) := by
  have x := lin_two T i s θ η
  have ax (v : BoxPoint) := co_two T i s (axis_sp i s v) θ η
  have sl := timeOnly T i s (slopeT_contDiff_two i s) (slopeT_deriv_bound i s) θ η
  have v := (corr_two T i s θ η).mono (ub_lin T s)
  have ns := timeOnly T i s (speedT_contDiff_two i).neg (exists_iteratedDeriv_bound i.h.geometry.period_pos (speedT_contDiff_two i).neg (fun t => congrArg Neg.neg (periodic_deriv (x0_periodic i) t))) θ η
  have l := (x.mul i sl Bound.mu Bound.add Bound.congr).add i v Bound.add Bound.congr
  have h1 := (ax ((1,0,0),0)).mul i l Bound.um Bound.add Bound.congr
  have h2 := x.mul i (ax ((0,1,0),0)) Bound.mu Bound.add Bound.congr
  have h3 := (ax ((0,0,0),1)).mono (ub_lin T s)
  have w := ((h1.add i h2 Bound.add Bound.congr).add i h3 Bound.add Bound.congr).add i (ns.mono (ub_lin T s)) Bound.add Bound.congr
  exact w.tr i Bound.congr (by intro x t p _; rfl)
omit i in
private theorem lin_mul_rb {f g : X → ℝ} (a : PB T s 1 f) (b : RB T s 5 g) : RB T s 6 (fun z => f z*g z) := by
  obtain ⟨K,hK,H⟩ := a.mul b
  refine ⟨K,hK,fun x t p ok => (H x t p ok).trans_eq ?_⟩
  simp only [wt,pow_one]; ring
theorem src_two (θ η : Par) : Two θ η T s (RB T s 6) (src P φm φp E s) := by
  have ph2 : Two θ η T s (RB T s 5) Φ := ⟨phi_first T i s η,phi_second T i s θ η,canonical T s (phi_first T i s θ)⟩
  have k : SP P 3 (Kfun P φm φp s) := ⟨Kreg_contDiffOn i s,fun z hz => by simpa [Kfun,Function.uncurry] using Kreg_periodic i s hz.1 z.2⟩
  have a := (weight_two T i s θ η).mul i ph2 (lin_mul_rb T s) Bound.add Bound.congr
  have b := (delta_two T i s k θ η).mono (fun h => h.lift (by decide : 5 ≤ 6))
  exact (a.add i b Bound.add Bound.congr).tr i Bound.congr (by
    intro x t p ok; unfold src Tail20.delta; dsimp only [Kfun,Function.uncurry]; rw [Kreg_outer_zero i s t,sub_zero,ph_eq i s ok.1 (T.inPhase ok.2)]; rfl)
theorem adv_two (θ η : Par) : Two θ η T s (UB T s) (pack (Rev128SecondOrderBarrier.layerA P φm φp s)) :=
  co_two T i s ((B_sp i s).of_le (m := 2) (by decide)) θ η
end Rev128SecondOrderBarrier.FreeQ1
