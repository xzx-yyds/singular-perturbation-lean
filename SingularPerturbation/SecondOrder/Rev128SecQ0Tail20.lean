import SingularPerturbation.SecondOrder.Rev128SecQ0Tail20Mixed

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds
namespace Tail20
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
local notation "q" => (Q0cand P φm φp s)
local notation "Q" => (pack (Q0cand P φm φp s))
local notation "H" => (pack (layerPhi P φm φp s))
local notation "A" => (co (Nine.B (P := P) s) (state P φm φp s))
local notation "Qp" => (dq P φm φp s Par.level)
local notation "Dt" => (along Par.time)
local notation "Dp" => (along Par.level)
include i
private theorem eq_time (n : ℕ) (hn : n ≤ 3) : Agree T s (Dt^[n] Q) (timeQ P φm φp s n) := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']; intro x t p ok
    exact (along_congr T i s .time (ih (by omega)) x t p ok).trans ((timeQ_has T i s n (by omega)).val ok)
private theorem pure_bound {n : ℕ} (hn : n ≤ 3) : RB T s 5 (Dt^[n] Q) := by
  have b : RB T s 5 (timeQ P φm φp s n) := by
    interval_cases n
    · obtain ⟨K,hK,h⟩ := q_ratio T i s
      have b0 : RB T s 0 Q := ⟨K,hK,fun x t p ok => by simpa only [wt,pack,pow_zero,one_mul] using h x t p ok⟩
      exact b0.lift (by decide)
    · exact (w_bound T i s).lift (by decide)
    · exact (u_bound T i s).lift (by decide)
    · exact third_time_bound T i s
  exact b.congr (fun x t p ok => (eq_time T i s n hn x t p ok).symm)
private theorem par_bound {b c : ℕ} (h : b+c ≤ 3) : RB T s 5 (Dp^[c] (Dt^[b] Q)) := by
  have eqp : Agree T s (Dp Q) Qp := fun _ _ _ ok => (q_has T i s .level).val ok
  have sw := along_swap T i s (f := Q) (g := Q) (fun _ _ _ _ => rfl) (fun _ _ _ ok => timeQ_cd T i s 0 2 (by decide) ok) .time .level
  have etp : Agree T s (Dp (Dt Q)) (Dt Qp) := fun x t p ok => (sw x t p ok).trans (along_congr T i s .time eqp x t p ok)
  have stt := along_swap T i s (eq_time T i s 1 (by decide)) (fun _ _ _ ok => timeQ_cd T i s 1 2 (by decide) ok) .time .level
  have e2 : Agree T s (Dp (Dt (Dt Q))) (Dt (Dt Qp)) := fun x t p ok => (stt x t p ok).trans (along_congr T i s .time etp x t p ok)
  rcases c with _|c
  · exact pure_bound T i s (by omega)
  · have hb : b ≤ 2 := by omega
    interval_cases b
    · have hc : c ≤ 2 := by omega
      interval_cases c
      · exact (qp_first T i s .level).1.congr (fun x t p ok => (eqp x t p ok).symm)
      · exact (along_bd T s (qp_first T i s .level)).congr (fun x t p ok => (along_congr T i s .level eqp x t p ok).symm)
      · exact (along_bd T s (qp_second T i s .level .level)).congr (fun x t p ok => (along_congr T i s .level (along_congr T i s .level eqp) x t p ok).symm)
    · have hc : c ≤ 1 := by omega
      interval_cases c
      · exact (along_bd T s (qp_first T i s .time)).congr (fun x t p ok => (etp x t p ok).symm)
      · exact (along_bd T s (qp_second T i s .time .level)).congr (fun x t p ok => (along_congr T i s .level etp x t p ok).symm)
    · obtain rfl : c = 0 := by omega
      exact (along_bd T s (qp_second T i s .time .time)).congr (fun x t p ok => (e2 x t p ok).symm)
private theorem it_congr {f g : X → ℝ} (θ : Par) (n : ℕ) (e : Agree T s f g) : Agree T s ((along θ)^[n] f) ((along θ)^[n] g) := by
  induction n with
  | zero => exact e
  | succ n ih => simpa only [Function.iterate_succ_apply'] using along_congr T i s θ ih
private theorem spatial3 : RB T s 5 (sx s q 3) := by
  have bs := B_sp i s
  have a := co_ub T i s bs; have au := co_ub T i s (bs.dir i (1,0))
  have h := (phi_first T i s .time).1
  have B := ((au.um h).mu (h.ub i)).add (a.um (a.um h))
  apply B.congr
  intro x t p ok
  have hp := T.inPhase ok.2
  have ha : HasDerivWithinAt (fun y => A (y,t,p)) (layerAx P φm φp s x t p) (layerDomain s) x := by
    cases s with
    | minus => exact layerCoef_hasDerivWithin_minus i t hp ok.1
    | plus => exact layerCoef_hasDerivWithin_plus i t hp ok.1
  have d := ha.mul (phi_ode T i s ok)
  have hu := Q0cand_amp_mem i hp.1 hp.2 ok.1
  have be := (dirK_fst_eq_deriv (j := Nine.B (P := P) s) (bs.cd.of_le (by norm_num)) hu t).trans (sideA_hasDerivAt_interior i s hu).deriv
  have eq (y : ℝ) (hy : y ∈ layerDomain s) := Q0cand_ode i s y t p hy hp.1 hp.2
  have hh := d.congr (f₁ := fun y => familyXiXi (layerDomain s) q y t p) eq (eq _ ok.1)
  simp only [sx,iteratedDerivWithin_succ,iteratedDerivWithin_zero]
  change _ = derivWithin (fun y => familyXiXi (layerDomain s) q y t p) _ x
  rw [hh.derivWithin (layerDomain_uniqueDiff s ok.1)]
  dsimp only [co,ju,state,outerT,pack]; rw [be]; rfl
omit i in
private theorem iter_t (f : X → ℝ) (n : ℕ) (x t p : ℝ) : (Dt^[n] f) (x,t,p) = iteratedDeriv n (fun t => f (x,t,p)) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',iteratedDeriv_succ]; change deriv (fun u => (Dt^[n] f) (x,u,p)) t = _; simp only [ih]
omit i in
private theorem iter_p (f : X → ℝ) (n : ℕ) (x t p : ℝ) : (Dp^[n] f) (x,t,p) = iteratedDeriv n (fun p => f (x,t,p)) p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',iteratedDeriv_succ]; change deriv (fun u => (Dp^[n] f) (x,t,u)) p = _; simp only [ih]
theorem jet_ratio {a b c : ℕ} (h : a+b+c ≤ 3) : RB T s 5 (Nine.jet s q a b c) := by
  suffices bd : RB T s 5 (Dp^[c] (Dt^[b] (sx s q a))) by
    exact bd.congr (fun x t p _ => by simp only [iter_p,iter_t,Nine.jet,sx,familyJet])
  have pass {g : X → ℝ} (e : Agree T s (sx s q a) g) (bg : RB T s 5 (Dp^[c] (Dt^[b] g))) : RB T s 5 (Dp^[c] (Dt^[b] (sx s q a))) :=
    bg.congr fun x t p ok => (it_congr T i s .level c (it_congr T i s .time b e) x t p ok).symm
  have ha : a ≤ 3 := by omega
  interval_cases a
  · exact pass (g := Q) (fun _ _ _ _ => by simp [sx,pack]) (par_bound T i s (by omega))
  · apply pass (g := H) (fun _ _ _ _ => by simp [sx,pack,layerPhi,familyXi]); have hb : b ≤ 2 := by omega
    interval_cases b
    · have hc : c ≤ 2 := by omega
      interval_cases c
      · exact (phi_first T i s .level).1
      · exact along_bd T s (phi_first T i s .level)
      · exact along_bd T s (phi_second T i s .level .level)
    · have hc : c ≤ 1 := by omega
      interval_cases c
      · exact along_bd T s (phi_first T i s .time)
      · exact along_bd T s (phi_second T i s .time .level)
    · obtain rfl : c = 0 := by omega
      exact along_bd T s (phi_second T i s .time .time)
  · apply pass (g := fun z => A z * H z) (fun x t p ok => by simp only [sx,iteratedDerivWithin_succ,iteratedDerivWithin_zero]; exact Q0cand_ode i s x t p ok.1 (T.inPhase ok.2).1 (T.inPhase ok.2).2)
    have B (θ : Par) := (coeff_pair T i s (B_sp i s) θ).mul (phi_first T i s θ) Bound.um Bound.add
    rcases (show b = 0 ∧ c = 0 ∨ b = 1 ∧ c = 0 ∨ b = 0 ∧ c = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (B .time).1
    · exact along_bd T s (B .time)
    · exact along_bd T s (B .level)
  · obtain rfl : b = 0 := by omega
    obtain rfl : c = 0 := by omega
    exact spatial3 T i s
private theorem uniform_ratio : ∃ K ≥ 0, ∀ x t p, OK T s x t p → ∀ a b c : ℕ, a+b+c ≤ 3 →
    |familyJet (layerDomain s) q a b c x t p| ≤ K * wt P φm φp s 5 (x,t,p) := by
  classical
  let J := {j : Fin 4 × Fin 4 × Fin 4 // j.1.val+j.2.1.val+j.2.2.val ≤ 3}
  have h (j : J) := jet_ratio T i s j.property
  choose C hC bd using h
  let K := ∑ j : J, C j
  refine ⟨K,Finset.sum_nonneg fun j _ => hC j,?_⟩
  intro x t p ok a b c ha
  let j : J := ⟨(⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩),ha⟩
  exact (bd j x t p ok).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun y _ => hC y) (Finset.mem_univ j)) (by unfold wt; positivity))
end Tail20
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem exists_Q0cand_tail_all (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d)
    (htube : ∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t)
    (hPhi : ∀ side t p, |p - p₀ t| < r → d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
        ∀ a b c : ℕ, a + b + c ≤ 3 →
          |familyJet (layerDomain side) (Q0cand P φm φp side) a b c ξ t p|
            ≤ C * Real.exp (-κ * |ξ|) := by
  let T : Nine.Tube P φm φp p₀ := ⟨q,q',d,r,hq,hq',hd,hgap,htube,hPhi⟩
  obtain ⟨K₁,hK₁,b₁⟩ := Tail20.uniform_ratio T i .minus
  obtain ⟨K₂,hK₂,b₂⟩ := Tail20.uniform_ratio T i .plus
  obtain ⟨C,k,hC,hk,bH⟩ := exists_Q0cand_deriv_tail i hq hq' hgap
  obtain ⟨D,hD,bD⟩ := pow_mul_exp_abs_le hk 5
  let K := 1+max K₁ K₂
  have hK : 0 < K := by dsimp [K]; linarith [le_max_left K₁ K₂]
  refine ⟨K*C*D,k/2,by positivity,half_pos hk,?_⟩
  intro s x t p hx hp a b c habc
  have ok : Nine.OK T s x t p := ⟨hx,hp⟩
  have ht := T.inPhase hp
  have hψ : |layerPhi P φm φp s x t p| ≤ C * Real.exp (-k*|x|) := by
    unfold layerPhi familyXi; rw [derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff s hx) (Q0slice_xi_hasDerivAt i s hx ht)]
    exact bH s t x p hx (hp.trans_le (min_le_right _ _))
  have h0 : |familyJet (layerDomain s) (Q0cand P φm φp s) a b c x t p| ≤ K * Nine.wt P φm φp s 5 (x,t,p) := by
    cases s with
    | minus => exact (b₁ x t p ok a b c habc).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [le_max_left K₁ K₂]) (by unfold Nine.wt; positivity))
    | plus => exact (b₂ x t p ok a b c habc).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [le_max_right K₁ K₂]) (by unfold Nine.wt; positivity))
  apply h0.trans
  calc K * Nine.wt P φm φp s 5 (x,t,p) ≤ K * ((1+|x|)^5 * (C * Real.exp (-k*|x|))) := by unfold Nine.wt; gcongr
       _ = (K*C)*((1+|x|)^5*Real.exp (-k*|x|)) := by ring
       _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (bD x) (mul_nonneg hK.le hC.le)
end Rev128SecondOrderBarrier
