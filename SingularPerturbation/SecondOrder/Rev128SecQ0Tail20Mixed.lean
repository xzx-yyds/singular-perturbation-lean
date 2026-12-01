import SingularPerturbation.SecondOrder.Rev128SecQ0Tail20Third

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier.Tail20
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
local notation "Q" => (pack (Q0cand P φm φp s))
local notation "H" => (pack (layerPhi P φm φp s))
local notation "A" => (co (Nine.B (P := P) s) (state P φm φp s))
local notation "Qp" => (dq P φm φp s Par.level)
local notation "W" => (timeQ P φm φp s 1)
local notation "U" => (timeQ P φm φp s 2)
local notation "Ht" => (fun z => A z * W z + Rone P φm φp s z)
local notation "Htt" => (fun z => A z * U z + Rtwo P φm φp s z)
local notation "D₀" => (atZero H)
local notation "Z" => (fun z : X => (D₀ z)⁻¹)
include i
theorem along_congr {f g : X → ℝ} (θ : Par) (e : Agree T s f g) : Agree T s (along θ f) (along θ g) := by
  intro x t p ok; apply Filter.EventuallyEq.deriv_eq
  filter_upwards [near_line T i s θ ok] with v hv; exact e _ _ _ hv
theorem along_swap {f g : X → ℝ} (e : Agree T s f g) (h : ∀ x t p, OK T s x t p → ContDiffAt ℝ 2 g (x,t,p)) (θ η : Par) :
    Agree T s (along η (along θ f)) (along θ (along η f)) := by
  have hh (a : Par) := dir_has T s a (fun x t p ok => (h x t p ok).differentiableAt (by norm_num))
  have hd (a b : Par) := dir_has T s b (f := dir g a.vec) (fun x t p ok =>
    ((((h x t p ok).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := a.vec))).differentiableAt (by norm_num)))
  have v (a : Par) : Agree T s (along a f) (dir g a.vec) := fun x t p ok => (along_congr T i s a e x t p ok).trans ((hh a).val ok)
  intro x t p ok
  exact ((along_congr T i s η (v θ) x t p ok).trans ((hd θ η).val ok)).trans
    ((dir_clairaut (h x t p ok) θ.vec η.vec).trans (((along_congr T i s θ (v η) x t p ok).trans ((hd η θ).val ok)).symm))
variable {θ η : Par}
omit i in
theorem along_bd {f : X → ℝ} {w : ℝ × ℝ × ℝ → ℝ} (h : Pair θ T s (Bound T s w) f) : Bound T s w (along θ f) := by
  obtain ⟨_,df,hd,b⟩ := h; exact b.congr (fun _ _ _ ok => (hd.val ok).symm)
theorem phi_first (θ : Par) : Pair θ T s (RB T s 5) H := (phi_pair T i s θ).mono (fun b => b.lift (by decide))
theorem zero_pair {f : X → ℝ} {n : ℕ} (b : Pair θ T s (RB T s n) f) : Pair θ T s (UB T s) (atZero f) := by
  obtain ⟨b0,df,hd,bd⟩ := b
  exact ⟨atZero_ub (b0.ub i),_,has_zero hd,atZero_ub (bd.ub i)⟩
omit i in
theorem inv_has {f g : X → ℝ} (h : Has θ T s f g) (hn : ∀ x t p, OK T s x t p → f (x,t,p) ≠ 0) :
    Has θ T s (fun z => (f z)⁻¹) (fun z => -g z * ((f z)⁻¹ * (f z)⁻¹)) := by
  intro x t p ok
  have hh := h x t p ok
  cases θ <;> apply (hh.inv (hn x t p ok)).congr_deriv <;> simp [Par.val,Par.line,div_eq_mul_inv,pow_two]
theorem inv_pair (θ : Par) : Pair θ T s (UB T s) Z := by
  obtain ⟨_,df,hd,b⟩ := zero_pair T i s (phi_first T i s θ)
  have inv := invD_ub T s
  exact ⟨inv,_,inv_has T s hd (fun _ _ _ h => (phi_pos T i s ⟨layerDomain_zero s,h.2⟩).ne'),b.neg.um (inv.um inv)⟩
theorem qp_repr : Agree T s Qp (fun z => H z * Z z) := by
  intro x t p ok; have hp := T.inPhase ok.2
  simpa only [dq,pack,atZero,div_eq_mul_inv] using familyP_Q0cand_eq_div i s hp.1 hp.2 ok.1
theorem qp_first (θ : Par) : Pair θ T s (RB T s 5) Qp :=
  transfer T i s ((phi_first T i s θ).mul (inv_pair T i s θ) Bound.mu Bound.add) Bound.congr (fun x t p ok => (qp_repr T i s x t p ok).symm)
theorem hp_has : Has .level T s H (fun z => A z * Qp z) := fun _ _ _ ok => familyXi_Q0cand_slice_hasDerivAt i (T.inPhase ok.2).1 (T.inPhase ok.2).2 ok.1
theorem phi_second (θ η : Par) : Pair η T s (RB T s 5) (along θ H) := by
  have valB := along_bd T s (phi_first T i s θ)
  have hpH := hp_has T i s
  have hpP (a : Par) : Pair a T s (RB T s 5) (along .level H) :=
    transfer T i s ((coeff_pair T i s (B_sp i s) a).mul (qp_first T i s a) Bound.um Bound.add) Bound.congr (fun _ _ _ h => (hpH.val h).symm)
  cases θ with
  | level => exact hpP η
  | time =>
    cases η with
    | time =>
      have h := phi_time2 T i s
      have b := (co_ub T i s (B_sp i s)).um (u_bound T i s)
      exact ⟨valB,_,has_transfer T i s h (fun _ _ _ ok => (phi_time T i s).val ok) (fun _ _ _ _ => rfl), (b.add ((rtwo_bound T i s).lift (by decide))).lift (by decide)⟩
    | level =>
      have e : Agree T s H (ph P φm φp s) := fun x t p ok => (ph_eq i s (z := (x,t,p)) ok.1 (T.inPhase ok.2)).symm
      have hcd (x t p : ℝ) (ok : OK T s x t p) := ph_cd i s (z := (x,t,p)) ok.1 (T.inPhase ok.2)
      have sw := along_swap T i s e hcd .time .level
      have dr := dir_has T s .time (fun x t p ok => (hcd x t p ok).differentiableAt (by norm_num))
      have e1 : Agree T s (along .time H) (dir (ph P φm φp s) Par.time.vec) := fun x t p ok => (along_congr T i s .time e x t p ok).trans (dr.val ok)
      have d2 := dir_has T s .level (f := dir (ph P φm φp s) Par.time.vec) (fun x t p ok => ((((hcd x t p ok).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Par.time.vec))).differentiableAt (by norm_num)))
      have ht := has_transfer T i s d2 e1 (fun _ _ _ _ => rfl)
      exact ⟨valB,_,ht,(along_bd T s (hpP .time)).congr (fun x t p ok => (sw x t p ok).symm.trans (ht.val ok))⟩
omit i in
theorem canonical {f : X → ℝ} {B : (X → ℝ) → Prop} (b : Pair θ T s B f) : Has θ T s f (along θ f) := by
  obtain ⟨_,g,h,_⟩ := b; intro x t p ok; rw [h.val ok]; exact h x t p ok
omit i in
theorem neg_pair {f : X → ℝ} (b : Pair θ T s (UB T s) f) : Pair θ T s (UB T s) (fun z => -f z) := by
  obtain ⟨b0,df,hd,bd⟩ := b; exact ⟨b0.neg,fun z => -df z,fun x t p ok => (hd x t p ok).neg,bd.neg⟩
theorem inv_second (θ η : Par) : Pair η T s (UB T s) (along θ Z) := by
  have b := zero_pair T i s (phi_second T i s θ η)
  have v := inv_pair T i s η
  have d := has_zero (canonical T s (phi_first T i s θ))
  have h := inv_has T s d (fun _ _ _ ok => (phi_pos T i s ⟨layerDomain_zero s,ok.2⟩).ne')
  exact transfer T i s ((neg_pair T s b).mul (v.mul v Bound.um Bound.add) Bound.um Bound.add) Bound.congr (fun _ _ _ ok => (h.val ok).symm)
theorem qp_second (θ η : Par) : Pair η T s (RB T s 5) (along θ Qp) := by
  have h := (canonical T s (phi_first T i s θ)).mul (canonical T s (inv_pair T i s θ))
  have e := along_congr T i s θ (qp_repr T i s)
  have u := (phi_second T i s θ η).mul (inv_pair T i s η) Bound.mu Bound.add
  have v := (phi_first T i s η).mul (inv_second T i s θ η) Bound.mu Bound.add
  exact transfer T i s (u.add v Bound.add) Bound.congr (fun x t p ok => ((e x t p ok).trans (h.val ok)).symm)
end Rev128SecondOrderBarrier.Tail20
