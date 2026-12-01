import SingularPerturbation.SecondOrder.Rev128SecQ0Tail20Calc

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier.Tail20
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
local notation "B₀" => (Nine.B (P := P) s)
local notation "St" => (state P φm φp s)
local notation "O" => (fun z : X => outerT P φm φp s (Prod.fst (Prod.snd z)))
local notation "Q" => (pack (Q0cand P φm φp s))
local notation "H" => (pack (layerPhi P φm φp s))
local notation "A" => (co B₀ St)
local notation "V" => (dq P φm φp s Par.time)
noncomputable def edge (P : EquationData) (φm φp : Field) (s : Side) (n : ℕ) (z : X) := iteratedDeriv n (outerT P φm φp s) z.2.1
local notation "eJ" => (edge P φm φp s)
noncomputable def delta (P : EquationData) (φm φp : Field) (s : Side) (j : ℝ × ℝ → ℝ) (z : X) := co j (state P φm φp s) z - j (outerT P φm φp s z.2.1,z.2.1)
noncomputable def integral (P : EquationData) (φm φp : Field) (s : Side) (j : ℝ × ℝ → ℝ) := delta P φm φp s (prim P j)
local notation "Δ" => (delta P φm φp s)
local notation "IΔ" => (integral P φm φp s)
include i
theorem integral_eq {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P n j) {x t p : ℝ} (h : OK T s x t p) :
    IΔ j (x,t,p) = ∫ y in O (x,t,p)..St (x,t,p), j (y,t) := by
  have hc : ContinuousOn (fun y => j (y,t)) (Icc P.stateLo P.stateHi) := hj.cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy,mem_univ _⟩)
  have hi (a b : ℝ) (ha : a ∈ Icc P.stateLo P.stateHi) (hb : b ∈ Icc P.stateLo P.stateHi) : IntervalIntegrable (fun y => j (y,t)) volume a b := (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have he := outerT_mem i s t
  have hz := st_mem T i s h
  have hv := intervalIntegral.integral_add_adjacent_intervals (hi _ _ ⟨le_rfl,(stateLo_lt_stateHi i).le⟩ he) (hi _ _ he hz)
  change (∫ y in P.stateLo..St (x,t,p), j (y,t)) - (∫ y in P.stateLo..O (x,t,p), j (y,t)) = _
  rw [← hv]; ring
theorem integral_bound {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P n j) : RB T s 0 (IΔ j) := by
  obtain ⟨M,hM,b⟩ := hj.bound i
  obtain ⟨K,hK,bK⟩ := q_ratio T i s
  refine ⟨M*K,mul_nonneg hM hK,fun x t p ok => ?_⟩
  rw [integral_eq T i s hj ok]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := O (x,t,p)) (b := St (x,t,p)) (f := fun y => j (y,t)) (C := M)
    (fun y hy => b y (uIcc_subset_Icc (outerT_mem i s t) (st_mem T i s ok) (Ioc_subset_Icc_self hy)) t)
  simp only [Real.norm_eq_abs,state,pack,add_sub_cancel_left] at hh
  simpa only [wt,pow_zero,one_mul,mul_assoc,state,pack] using hh.trans (mul_le_mul_of_nonneg_left (bK x t p ok) hM)
theorem integral_has {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) :
    Has .time T s (IΔ j) (fun z => co j St z * V z + Δ j z * eJ 1 z + IΔ (jt P j) z) := by
  let J := prim P j
  have hJ := (prim_sp i hj).of_le (m := 1) (by omega)
  have h1 := ac_has T i s .time hJ
  have h2 := co_has T i s hJ .time (outer_has T i s .time) (fun _ t _ _ => outerT_mem i s t)
  intro x t p ok
  apply ((h1.sub h2) x t p ok).congr_deriv
  have hu := st_mem T i s ok; have he := outerT_mem i s t
  dsimp only [coD,co,J,delta,integral,de,edge,iteratedDeriv_one]
  simp only [prim_ju i hj hu,prim_ju i hj he,prim_jt i hj hu,prim_jt i hj he,ite_true,mul_one,iteratedDeriv_one]
  ring
theorem phi_eq_integral {x t p : ℝ} (ok : OK T s x t p) : H (x,t,p) = IΔ B₀ (x,t,p) := by
  have hp := T.inPhase ok.2
  rw [integral_eq T i s (B_sp i s) ok]
  change familyXi _ _ _ _ _ = _
  rw [familyXi_Q0cand_eq_all i hp.1 hp.2 ok.1]
  apply intervalIntegral.integral_congr
  intro y hy
  exact sideCoeff_eq_sideA (uIcc_subset_Icc (outerT_mem i s t) (st_mem T i s ok) hy)
def Agree (T : Tube P φm φp p₀) (s : Side) (f h : X → ℝ) := ∀ x t p, OK T s x t p → f (x,t,p) = h (x,t,p)
theorem has_transfer {θ : Par} {f g h k : X → ℝ} (a : Has θ T s f g) (ef : Agree T s h f) (eg : Agree T s k g) : Has θ T s h k := by
  intro x t p ok
  rw [eg _ _ _ ok]
  apply (a x t p ok).congr_of_eventuallyEq
  filter_upwards [near_line T i s θ ok] with v hv
  exact ef _ _ _ hv
noncomputable def timeQ (P : EquationData) (φm φp : Field) (s : Side) (n : ℕ) : X → ℝ :=
  (fun f => dir f Par.time.vec)^[n] (pack (Q0cand P φm φp s))
local notation "W" => (timeQ P φm φp s 1)
local notation "U" => (timeQ P φm φp s 2)
local notation "U₃" => (timeQ P φm φp s 3)
theorem timeQ_cd (n k : ℕ) (hk : n+k ≤ 3) {x t p : ℝ} (ok : OK T s x t p) : ContDiffAt ℝ k (timeQ P φm φp s n) (x,t,p) := by
  induction n generalizing k with
  | zero => exact (Q0cand_contDiffAt i ok.1 (T.inPhase ok.2)).of_le (by norm_cast; omega)
  | succ n ih =>
    have h := ih (k+1) (by omega)
    rw [timeQ,Function.iterate_succ_apply']
    exact (h.fderiv_right (m := k) (by norm_cast)).clm_apply contDiffAt_const
theorem timeQ_has (n : ℕ) (hn : n < 3) : Has .time T s (timeQ P φm φp s n) (timeQ P φm φp s (n+1)) := by
  have e : timeQ P φm φp s (n+1) = dir (timeQ P φm φp s n) Par.time.vec := by
    unfold timeQ; rw [Function.iterate_succ_apply']
  rw [e]
  exact dir_has T s .time (fun _ _ _ ok => (timeQ_cd T i s n 1 (by omega) ok).differentiableAt (by norm_num))
theorem timeQ_one_eq : Agree T s W V := fun _ _ _ ok => ((timeQ_has T i s 0 (by decide)).val ok).symm.trans ((q_has T i s .time).val ok)
theorem edge_has (n : ℕ) (hn : n < 3) : Has .time T s (eJ n) (eJ (n+1)) := by
  intro x t p _
  change HasDerivAt (iteratedDeriv n (outerT P φm φp s)) _ t
  rw [edge,iteratedDeriv_succ]; exact ((outerT_contDiff i s).differentiable_iteratedDeriv n (by exact_mod_cast hn) t).hasDerivAt
theorem edge_bound (n : ℕ) (hn : n ≤ 3) : UB T s (eJ n) := by
  have hp : Function.Periodic (outerT P φm φp s) P.T := outer_trace_periodic i s
  have hper (k : ℕ) : Function.Periodic (iteratedDeriv k (outerT P φm φp s)) P.T := by
    induction k with
    | zero => simpa using hp
    | succ k ih => rw [iteratedDeriv_succ]; exact periodic_deriv ih
  obtain ⟨K,hK,b⟩ := exists_abs_bound i.h.geometry.period_pos ((outerT_contDiff i s).continuous_iteratedDeriv n (by exact_mod_cast hn)) (hper n)
  exact ⟨K,hK,fun _ t _ _ => (b t).trans_eq (mul_one K).symm⟩
noncomputable def drift (P : EquationData) (φm φp : Field) (s : Side) (j : ℝ × ℝ → ℝ) (z : X) :=
  co (ju P j) (state P φm φp s) z * (edge P φm φp s 1 z + timeQ P φm φp s 1 z) + co (jt P j) (state P φm φp s) z
noncomputable def diffDrift (P : EquationData) (φm φp : Field) (s : Side) (j : ℝ × ℝ → ℝ) (z : X) :=
  co (ju P j) (state P φm φp s) z * timeQ P φm φp s 1 z + delta P φm φp s (ju P j) z * edge P φm φp s 1 z + delta P φm φp s (jt P j) z
local notation "dotB" => (drift P φm φp s)
local notation "dotΔ" => (diffDrift P φm φp s)
theorem co_time {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) : Has .time T s (co j St) (dotB j) := by
  apply has_transfer T i s (ac_has T i s .time (hj.of_le (m := 1) (by omega))) (by intros _ _ _ _; rfl)
  intro x t p ok
  simp [drift,coD,de,edge,timeQ_one_eq T i s x t p ok]
theorem delta_time {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) : Has .time T s (Δ j) (dotΔ j) := by
  have h2 := co_has T i s (hj.of_le (m := 1) (by omega)) .time (outer_has T i s .time) (fun _ t _ _ => outerT_mem i s t)
  apply has_transfer T i s ((co_time T i s hj).sub h2) (by intros _ _ _ _; rfl)
  intro x t p ok
  simp [diffDrift,drift,delta,coD,co,de,edge]; ring
noncomputable def Rone (P : EquationData) (φm φp : Field) (s : Side) (z : X) := delta P φm φp s (Nine.B (P := P) s) z * edge P φm φp s 1 z + integral P φm φp s (jt P (Nine.B (P := P) s)) z
local notation "R₁" => (Rone P φm φp s)
local notation "Ht" => (fun z => A z * W z + R₁ z)
theorem phi_time : Has .time T s H Ht := by
  apply has_transfer T i s (integral_has T i s (B_sp i s)) (fun _ _ _ h => phi_eq_integral T i s h)
  intro x t p ok
  simp only [Rone,timeQ_one_eq T i s x t p ok]; ring
noncomputable def Rtwo (P : EquationData) (φm φp : Field) (s : Side) (z : X) :=
  let b := Nine.B (P := P) s
  let st := state P φm φp s
  let w := timeQ P φm φp s 1 z
  drift P φm φp s b z * w + (diffDrift P φm φp s b z * edge P φm φp s 1 z + delta P φm φp s b z * edge P φm φp s 2 z +
    (co (jt P b) st z * w + delta P φm φp s (jt P b) z * edge P φm φp s 1 z + integral P φm φp s (jt P (jt P b)) z))
local notation "R₂" => (Rtwo P φm φp s)
local notation "Htt" => (fun z => A z * U z + R₂ z)
theorem phi_time2 : Has .time T s Ht Htt := by
  have b := B_sp i s
  have g1 := (delta_time T i s b).mul (edge_has T i s 1 (by decide))
  have g2 := integral_has T i s (b.dir i (0,1))
  have hh := ((co_time T i s b).mul (timeQ_has T i s 1 (by decide))).add (g1.add g2)
  apply has_transfer T i s hh (by intros _ _ _ _; rfl)
  intro x t p ok
  simp only [Rtwo, timeQ_one_eq T i s x t p ok]; ring
theorem w_ode {x t p : ℝ} (ok : OK T s x t p) : HasDerivWithinAt (fun y => W (y,t,p)) (Ht (x,t,p)) (layerDomain s) x := by
  apply var_ode T i s .time (f := Q) (k := H) (fun _ _ _ h => timeQ_cd T i s 0 2 (by decide) h) _ (timeQ_has T i s 0 (by decide)) (phi_time T i s) ok
  exact fun y v b h => (Q0cand_familyClass i T.phase s).has_xi y v b h.1 (h.2.trans_le (min_le_left _ _))
theorem u_ode {x t p : ℝ} (ok : OK T s x t p) : HasDerivWithinAt (fun y => U (y,t,p)) (Htt (x,t,p)) (layerDomain s) x :=
  var_ode T i s .time (fun _ _ _ h => timeQ_cd T i s 1 2 (by decide) h) (fun _ _ _ h => w_ode T i s h) (timeQ_has T i s 1 (by decide)) (phi_time2 T i s) ok
theorem w_bound : RB T s 1 W := (dq_bound T i s .time).congr (fun x t p h => (timeQ_one_eq T i s x t p h).symm)
theorem co_ub {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P n j) : UB T s (co j St) := co_bound T i s hj (fun _ _ _ => st_mem T i s)
theorem drift_ub {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) : UB T s (dotB j) :=
  ((co_ub T i s (hj.dir i (1,0))).um ((edge_bound T i s 1 (by decide)).add ((w_bound T i s).ub i))).add (co_ub T i s (hj.dir i (0,1)))
theorem dd_bound {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+2) j) : RB T s 1 (dotΔ j) :=
  (((co_ub T i s (hj.dir i (1,0))).um (w_bound T i s)).add (((co_diff T i s (hj.dir i (1,0))).lift (by decide : 0 ≤ 1)).mu (edge_bound T i s 1 (by decide)))).add ((co_diff T i s (hj.dir i (0,1))).lift (by decide))
theorem ht_bound : RB T s 1 Ht :=
  ((co_ub T i s (B_sp i s)).um (w_bound T i s)).add ((((co_diff T i s (B_sp i s)).mu (edge_bound T i s 1 (by decide))).add (integral_bound T i s ((B_sp i s).dir i (0,1)))).lift (by decide))
theorem rtwo_bound : RB T s 2 R₂ := by
  have b := B_sp i s
  have edge1 := edge_bound T i s 1 (by decide); have edge2 := edge_bound T i s 2 (by decide)
  have h1 := (drift_ub T i s b).um (w_bound T i s)
  have h2 := (dd_bound T i s b).mu edge1
  have h3 := ((co_diff T i s b).mu edge2).lift (by decide : 0 ≤ 1)
  have bt := b.dir i (0,1)
  have h4 := (co_ub T i s bt).um (w_bound T i s)
  have h5 := ((co_diff T i s bt).mu edge1).lift (by decide : 0 ≤ 1)
  have h6 := (integral_bound T i s (bt.dir i (0,1))).lift (by decide : 0 ≤ 1)
  exact (h1.add ((h2.add h3).add ((h4.add h5).add h6))).lift (by decide)
def Slice (T : Tube P φm φp p₀) (s : Side) (f : X → ℝ) := ∀ t p, |p-p₀ t| < T.rad → ContinuousOn (fun x => f (x,t,p)) (layerDomain s)
namespace Slice
variable {T s} {f g : X → ℝ}
omit i in
theorem add (a : Slice T s f) (b : Slice T s g) : Slice T s (fun z => f z+g z) := fun t p h => (a t p h).add (b t p h)
omit i in
theorem sub (a : Slice T s f) (b : Slice T s g) : Slice T s (fun z => f z-g z) := fun t p h => (a t p h).sub (b t p h)
omit i in
theorem mul (a : Slice T s f) (b : Slice T s g) : Slice T s (fun z => f z*g z) := fun t p h => (a t p h).mul (b t p h)
end Slice
omit i in
theorem edge_slice (n : ℕ) : Slice T s (eJ n) := fun t _ _ => continuousOn_const (c := iteratedDeriv n (outerT P φm φp s) t)
theorem time_slice (n : ℕ) (hn : n ≤ 3) : Slice T s (timeQ P φm φp s n) := fun t p hp x hx =>
  ((timeQ_cd T i s n 0 (by omega) ⟨hx,hp⟩).continuousAt.comp (f := fun y : ℝ => (y,t,p)) (by fun_prop)).continuousWithinAt
theorem co_slice {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P n j) : Slice T s (co j St) := by
  intro t p hp
  have hq := time_slice T i s 0 (by decide) t p hp
  apply hj.cd.continuousOn.comp (f := fun x => (St (x,t,p),t))
  · exact ((continuousOn_const (c := outerT P φm φp s t)).add hq).prodMk (continuousOn_const (c := t))
  · exact fun x hx => ⟨st_mem T i s ⟨hx,hp⟩,mem_univ _⟩
theorem delta_slice {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P n j) : Slice T s (Δ j) :=
  (co_slice T i s hj).sub (show Slice T s (co j O) from fun t _ _ => continuousOn_const (c := j (outerT P φm φp s t,t)))
theorem drift_slice {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) : Slice T s (dotB j) :=
  ((co_slice T i s (hj.dir i (1,0))).mul ((edge_slice T s 1).add (time_slice T i s 1 (by decide)))).add (co_slice T i s (hj.dir i (0,1)))
theorem dd_slice {n : ℕ} {j : ℝ × ℝ → ℝ} (hj : SP P (n+1) j) : Slice T s (dotΔ j) :=
  (((co_slice T i s (hj.dir i (1,0))).mul (time_slice T i s 1 (by decide))).add ((delta_slice T i s (hj.dir i (1,0))).mul (edge_slice T s 1))).add (delta_slice T i s (hj.dir i (0,1)))
theorem rtwo_slice : Slice T s R₂ := by
  have b := B_sp i s; have bt := b.dir i (0,1)
  have hw := time_slice T i s 1 (by decide); have he := edge_slice T s 1
  exact ((drift_slice T i s b).mul hw).add ((((dd_slice T i s b).mul he).add ((delta_slice T i s b).mul (edge_slice T s 2))).add
    ((((co_slice T i s bt).mul hw).add ((delta_slice T i s bt).mul he)).add (delta_slice T i s (prim_sp i (bt.dir i (0,1))))))
theorem u_zero {t p : ℝ} (hp : |p-p₀ t| < T.rad) : U (0,t,p) = -eJ 2 (0,t,p) := by
  have ok : OK T s 0 t p := ⟨layerDomain_zero s,hp⟩
  have eq : (fun v => W (0,v,p)) =ᶠ[𝓝 t] (fun v => -eJ 1 (0,v,p)) := by
    filter_upwards [near_line T i s .time ok] with v hv
    rw [timeQ_one_eq T i s 0 v p hv]; unfold edge; rw [iteratedDeriv_one]
    exact q0T_boundary i s (t := v) (p := p) (T.inPhase hv.2).1 (T.inPhase hv.2).2
  exact ((timeQ_has T i s 1 (by decide) 0 t p ok).deriv.symm.trans eq.deriv_eq).trans ((edge_has T i s 1 (by decide) 0 t p ok).neg.deriv)
theorem u_variation {x t p : ℝ} (h : OK T s x t p) : U (x,t,p) = H (x,t,p) * (-eJ 2 (0,t,p) / H (0,t,p) + ∫ y in (0:ℝ)..x, R₂ (y,t,p) / H (y,t,p)) := by
  rw [← u_zero T i s h.2]
  exact variation_segment s (fun _ hy => u_ode T i s ⟨hy,h.2⟩) (fun _ hy => phi_ode T i s ⟨hy,h.2⟩) (fun _ hy => (phi_pos T i s ⟨hy,h.2⟩).ne') (rtwo_slice T i s t p h.2) h.1
theorem u_bound : RB T s 3 U := by
  obtain ⟨N,hN,bN⟩ := rtwo_bound T i s
  obtain ⟨F,hF,bF⟩ := edge_bound T i s 2 (by decide)
  refine ⟨F/T.d+N,add_nonneg (div_nonneg hF T.hd.le) hN,fun x t p h => ?_⟩
  have ok : OK T s 0 t p := ⟨layerDomain_zero s,h.2⟩
  have he : |U (0,t,p)| ≤ F/T.d * |H (0,t,p)| := by
    rw [u_zero T i s h.2,abs_neg,div_mul_eq_mul_div,le_div_iff₀ T.hd]
    exact mul_le_mul (by simpa only [mul_one] using bF 0 t p ok) ((T.phi0 s t p (h.2.trans_le (min_le_left _ _))).trans (le_abs_self _)) T.hd.le hF
  have hb := ratio_side s (v := fun y => U (y,t,p)) (ψ := fun y => H (y,t,p)) (G := fun y => R₂ (y,t,p)) («A» := fun y => A (y,t,p)) (k := 2)
    (fun _ hy => u_ode T i s ⟨hy,h.2⟩) (fun _ hy => phi_ode T i s ⟨hy,h.2⟩) (rtwo_slice T i s t p h.2) (fun _ hy => (phi_pos T i s ⟨hy,h.2⟩).ne') he hN
    (fun y hy => by simpa only [wt,pack,mul_assoc] using bN y t p ⟨hy,h.2⟩) x h.1
  change _ ≤ (F/T.d+N) * ((1+|x|)^3 * |H (x,t,p)|)
  rw [← mul_assoc]; apply hb.trans (mul_le_mul_of_nonneg_right _ (abs_nonneg _))
  have hj : (1:ℝ) ≤ (1+|x|)^3 := one_le_pow₀ (by linarith [abs_nonneg x])
  nlinarith [mul_nonneg (div_nonneg hF T.hd.le) (sub_nonneg.mpr hj)]
structure One (T : Tube P φm φp p₀) (s : Side) (M : (X → ℝ) → Prop) (f : X → ℝ) : Prop where
  value : M f
  c : Slice T s f
  deriv : ∃ g, Has .time T s f g ∧ M g ∧ Slice T s g
namespace One
variable {T s} {f g : X → ℝ} {B C D : (X → ℝ) → Prop}
omit i in
theorem add (a : One T s B f) (b : One T s B g) (ad : ∀ {f g}, B f → B g → B (fun z => f z + g z)) : One T s B (fun z => f z+g z) := by
  obtain ⟨_,df,bf,cf⟩ := a.deriv; obtain ⟨_,dg,bg,cg⟩ := b.deriv
  exact ⟨ad a.value b.value,a.c.add b.c,_,df.add dg,ad bf bg,cf.add cg⟩
omit i in
theorem mul (a : One T s B f) (b : One T s C g) (m : ∀ {f g}, B f → C g → D (fun z => f z * g z))
    (ad : ∀ {f g}, D f → D g → D (fun z => f z+g z)) : One T s D (fun z => f z*g z) := by
  obtain ⟨_,df,bf,cf⟩ := a.deriv; obtain ⟨_,dg,bg,cg⟩ := b.deriv
  exact ⟨m a.value b.value,a.c.mul b.c,_,df.mul dg,ad (m bf b.value) (m a.value bg), (cf.mul b.c).add (a.c.mul cg)⟩
omit i in
theorem mono (a : One T s B f) (m : ∀ {g}, B g → D g) : One T s D f := by
  obtain ⟨_,h,b,c⟩ := a.deriv; exact ⟨m a.value,a.c,_,h,m b,c⟩
end One
theorem edge_one (n : ℕ) (hn : n < 3) : One T s (UB T s) (eJ n) := ⟨edge_bound T i s n (by omega),edge_slice T s n,_,edge_has T i s n hn,edge_bound T i s _ (by omega),edge_slice T s _⟩
theorem w_one : One T s (RB T s 3) W := ⟨(w_bound T i s).lift (by decide),time_slice T i s 1 (by decide),_,timeQ_has T i s 1 (by decide),u_bound T i s,time_slice T i s 2 (by decide)⟩
theorem coef_one {n : ℕ} {j : ℝ × ℝ → ℝ} (b : SP P (n+1) j) : One T s (UB T s) (co j St) :=
  ⟨co_ub T i s b,co_slice T i s b,_,co_time T i s b,drift_ub T i s b,drift_slice T i s b⟩
theorem delta_one {n : ℕ} {j : ℝ × ℝ → ℝ} (b : SP P (n+2) j) : One T s (RB T s 3) (Δ j) :=
  ⟨(co_diff T i s b).lift (by decide),delta_slice T i s b,_,delta_time T i s b,(dd_bound T i s b).lift (by decide),dd_slice T i s b⟩
theorem ip_one {n : ℕ} {j : ℝ × ℝ → ℝ} (b : SP P (n+1) j) : One T s (RB T s 3) (IΔ j) := by
  let f := fun z => co j St z * W z + Δ j z * eJ 1 z + IΔ (jt P j) z
  have hd : Has .time T s (IΔ j) f := has_transfer T i s (integral_has T i s b) (by intros _ _ _ _; rfl) (by intro x t p ok; simp [f,timeQ_one_eq T i s x t p ok])
  exact ⟨(integral_bound T i s b).lift (by decide),delta_slice T i s (prim_sp i b),f,hd,
    ((((co_ub T i s b).um (w_bound T i s)).lift (by decide)).add (((co_diff T i s b).mu (edge_bound T i s 1 (by decide))).lift (by decide))).add ((integral_bound T i s (b.dir i (0,1))).lift (by decide)),
    (((co_slice T i s b).mul (time_slice T i s 1 (by decide))).add ((delta_slice T i s b).mul (edge_slice T s 1))).add (delta_slice T i s (prim_sp i (b.dir i (0,1))))⟩
theorem rtwo_one : One T s (RB T s 3) R₂ := by
  have b := B_sp i s; have bu := b.dir i (1,0); have bt := b.dir i (0,1)
  have w := w_one T i s; have e := edge_one T i s 1 (by decide)
  have v := e.add (w.mono (fun h => h.ub i)) Bound.add
  have dot := ((coef_one T i s bu).mul v Bound.um Bound.add).add (coef_one T i s bt) Bound.add
  have dd := (((coef_one T i s bu).mul w Bound.um Bound.add).add ((delta_one T i s bu).mul e Bound.mu Bound.add) Bound.add).add (delta_one T i s bt) Bound.add
  have a := dot.mul w Bound.um Bound.add
  have c := (dd.mul e Bound.mu Bound.add).add ((delta_one T i s b).mul (edge_one T i s 2 (by decide)) Bound.mu Bound.add) Bound.add
  have k := ((coef_one T i s bt).mul w Bound.um Bound.add).add ((delta_one T i s bt).mul e Bound.mu Bound.add) Bound.add
  exact a.add (c.add (k.add (ip_one T i s (bt.dir i (0,1))) Bound.add) Bound.add) Bound.add
end Rev128SecondOrderBarrier.Tail20
