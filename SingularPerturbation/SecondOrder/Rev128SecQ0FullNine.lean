import SingularPerturbation.SecondOrder.Rev128SecQ0FullTail

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder FullJets
namespace Nine
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem ratio_side (s : Side) {v ψ G A : ℝ → ℝ} {m n : ℝ} {k : ℕ}
    (hv : ∀ x ∈ layerDomain s, HasDerivWithinAt v (A x * v x + G x) (layerDomain s) x)
    (hf : ∀ x ∈ layerDomain s, HasDerivWithinAt ψ (A x * ψ x) (layerDomain s) x)
    (hg : ContinuousOn G (layerDomain s)) (hn : ∀ x ∈ layerDomain s, ψ x ≠ 0)
    (hb : |v 0| ≤ m * |ψ 0|) (h0 : 0 ≤ n)
    (hG : ∀ x ∈ layerDomain s, |G x| ≤ n * (1+|x|)^k * |ψ x|) :
    ∀ x ∈ layerDomain s, |v x| ≤ (m+n*(1+|x|)^(k+1))*|ψ x| := by
  cases s with
  | minus => exact abs_ratio_le_of_ode_within hv hf hg (hn 0 (layerDomain_zero .minus)) hn hb h0 hG
  | plus =>
    have ref {x : ℝ} (hx : x ∈ Iic (0:ℝ)) : -x ∈ layerDomain .plus := show (0:ℝ) ≤ -x from neg_nonneg.mpr hx
    have V (x : ℝ) (hx : x ∈ Iic (0:ℝ)) := hasDerivWithinAt_neg_comp_neg (hv (-x) (ref hx))
    have F (x : ℝ) (hx : x ∈ Iic (0:ℝ)) := hasDerivWithinAt_neg_comp_neg (hf (-x) (ref hx))
    have h := abs_ratio_le_of_ode_within (v := fun x => v (-x)) (ψ := fun x => ψ (-x))
      (R := fun x => -G (-x)) (A := fun x => -A (-x)) (k := k)
      (fun x hx => by simpa [neg_add_rev,add_comm] using V x hx)
      (fun x hx => by simpa using F x hx) ((hg.comp continuous_neg.continuousOn (fun _ hx => ref hx)).neg)
      (by simpa using hn 0 (layerDomain_zero .plus)) (fun _ hx => hn _ (ref hx))
      (by simpa using hb) h0 (fun x hx => by simpa using hG (-x) (ref hx))
    intro x hx
    simpa only [neg_neg,abs_neg] using h (-x) (show -x ≤ 0 from neg_nonpos.mpr hx)
structure Tube (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) where
  q : ℝ
  q' : ℝ
  d : ℝ
  r : ℝ
  hq : 0 < q
  hq' : 0 < q'
  hd : 0 < d
  gap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t
  phase : ∀ t p, |p-p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t
  phi0 : ∀ s t p, |p-p₀ t| < r → d ≤ layerPhi P φm φp s 0 t p
variable (T : Tube P φm φp p₀)
noncomputable abbrev Tube.rad := min T.r (min (T.q/2) (T.q'/2))
abbrev OK (s : Side) (x t p : ℝ) := x ∈ layerDomain s ∧ |p-p₀ t| < T.rad
theorem Tube.inPhase {t p : ℝ} (hp : |p-p₀ t| < T.rad) : traceM P φm t < p ∧ p < traceP P φp t := T.phase t p (hp.trans_le (min_le_left _ _))
variable (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
include i
theorem phi_pos {x t p : ℝ} (h : OK T s x t p) : 0 < layerPhi P φm φp s x t p :=
  familyXi_Q0cand_pos i T.hq T.hq' T.gap T.phase h.2 s h.1
theorem phi_ode {x t p : ℝ} (h : OK T s x t p) : HasDerivWithinAt (fun y => layerPhi P φm φp s y t p)
    (layerA P φm φp s x t p * layerPhi P φm φp s x t p) (layerDomain s) x := by
  have hp := T.inPhase h.2
  have H := (Q0cand_familyClass i T.phase s).has_xixi x t p h.1 (h.2.trans_le (min_le_left _ _))
  rw [Q0cand_ode i s x t p h.1 hp.1 hp.2] at H; exact H
theorem q_ratio : ∃ L ≥ 0, ∀ x t p, OK T s x t p → |Q0cand P φm φp s x t p| ≤ L * |layerPhi P φm φp s x t p| := by
  obtain ⟨l,hl,b⟩ := exists_ratio i T.hq T.hq' T.gap s
  refine ⟨l⁻¹,inv_nonneg.mpr hl.le,fun x t p h => ?_⟩
  have H := Q0cand_abs_le_of_ratio i s hl b T.hq T.hq' T.gap T.phase t p h.2 x h.1
  rw [abs_of_pos (phi_pos T i s h),inv_mul_eq_div]; exact (le_div_iff₀ hl).mpr (by simpa [mul_comm] using H)
theorem qt_ratio : ∃ L ≥ 0, ∀ x t p, OK T s x t p → |q0T P φm φp s p x t| ≤ L * (1+|x|) * |layerPhi P φm φp s x t p| := by
  obtain ⟨U,hU,bu⟩ := q_ratio T i s
  obtain ⟨M,hM,bm⟩ := exists_psiTilde_t_bound i s
  obtain ⟨F,hF,bf⟩ := exists_outer_deriv_bound i s
  refine ⟨F/T.d+M*U,add_nonneg (div_nonneg hF T.hd.le) (mul_nonneg hM hU),fun x t p h => ?_⟩
  have hp := T.inPhase h.2
  have hp' := h.2.trans_le (min_le_left _ _)
  have he : |q0T P φm φp s p 0 t| ≤ F/T.d * |layerPhi P φm φp s 0 t p| := by
    rw [q0T_boundary i s hp.1 hp.2,abs_neg,div_mul_eq_mul_div,le_div_iff₀ T.hd]
    exact mul_le_mul (bf t) ((T.phi0 s t p hp').trans (le_abs_self _)) T.hd.le hF
  have hb := ratio_side s (v := fun y => q0T P φm φp s p y t) (ψ := fun y => layerPhi P φm φp s y t p)
    (G := fun y => q0R P φm φp s p y t) (A := fun y => layerA P φm φp s y t p) (k := 0)
    (fun y hy => by
      have H := q0T_ode i s hy hp
      have hu := Ioo_subset_Icc_self (Q0cand_amp_mem i hp.1 hp.2 hy)
      rw [coefPair_eq_sideCoeff P s hu,sideCoeff_eq_sideA hu] at H
      simpa only [q0R,layerA,phiA,outerT,mul_comm (q0T ..)] using H)
    (fun y hy => phi_ode T i s ⟨hy,h.2⟩) (q0R_continuousOn i s hp)
    (fun y hy => (phi_pos T i s ⟨hy,h.2⟩).ne') he (mul_nonneg hM hU)
    (fun y hy => by
      have H := q0R_abs_le i s bm (Q0cand_amp_mem i hp.1 hp.2 hy)
      simpa only [pow_zero,mul_one,mul_assoc] using H.trans (mul_le_mul_of_nonneg_left (bu y t p ⟨hy,h.2⟩) hM)) x h.1
  apply hb.trans (mul_le_mul_of_nonneg_right _ (abs_nonneg _))
  change F/T.d + M*U*(1+|x|)^1 ≤ (F/T.d+M*U)*(1+|x|)
  rw [pow_one]; nlinarith [mul_nonneg (div_nonneg hF T.hd.le) (abs_nonneg x)]
open MassBounds
noncomputable abbrev B := Function.uncurry (phiA P (sideA P s))
theorem B_sp : SP P 3 (B (P := P) s) := by
  have hcoef : ContDiffOn ℝ 3 (full (sideA P s)) (boxSet P E s) := by
    cases s <;> first | exact i.hAm4.of_le (by norm_num) | exact i.hAp4.of_le (by norm_num)
  exact ⟨phiA_contDiffOn i s hcoef,fun z hz => by simpa [B,Function.uncurry] using phiA_periodic i s (sideA_periodicData i s) hz.1 z.2⟩
noncomputable abbrev Y := sol P φm φp s
noncomputable abbrev A := pack (layerA P φm φp s)
noncomputable abbrev Δ := g P φm φp s
noncomputable abbrev F := pack (layerPhi P φm φp s)
theorem sol_first {x t p : ℝ} (h : OK T s x t p) :
    HasDerivWithinAt (fun y => sol P φm φp s (y,t,p)) (layerA P φm φp s x t p * sol P φm φp s (x,t,p) + g P φm φp s (x,t,p)) (layerDomain s) x := by
  have hp := T.inPhase h.2
  have hc := sol_cd i s (z := (x,t,p)) h.1 hp (fun y hy => (phi_pos T i s ⟨hy,h.2⟩).ne')
  have hd := (hasDerivAt_axis (z := (x,t,p)) (hc.differentiableAt (by norm_num))).hasDerivWithinAt (s := layerDomain s)
  let m := muSide P φm φp E s (P.x0 t) t
  have hm : m ≠ 0 := (mu_pos i s (x := P.x0 t) (t := t) (by cases s <;> first | exact interface_mem_left i t | exact interface_mem_right i t)).ne'
  have hh := q0Part_first i s T.phase (h.2.trans_le (min_le_left _ _)) h.1 (fun y hy => (phi_pos T i s ⟨hy,h.2⟩).ne')
  have he (y : ℝ) (hy : y ∈ layerDomain s) : q0Part P φm φp E s y t p = m * sol P φm φp s (y,t,p) := q0Part_eq_sol i s (z := (y,t,p)) hy hp
  have h' := ((hd.const_mul m).congr (fun y hy => he y hy) (he x h.1)).derivWithin (layerDomain_uniqueDiff s h.1)
  have eq := h'.symm.trans (hh.derivWithin (layerDomain_uniqueDiff s h.1))
  rw [he x h.1] at eq
  apply hd.congr_deriv
  apply mul_left_cancel₀ hm
  change _ = m * (layerA P φm φp s x t p * sol P φm φp s (x,t,p) + (layerA P φm φp s x t p - layerAbar P φm φp s t))
  rw [eq]; dsimp only [m]; ring
theorem delta_ratio : ∃ D ≥ 0, ∀ x t p, OK T s x t p → |g P φm φp s (x,t,p)| ≤ D * |layerPhi P φm φp s x t p| := by
  obtain ⟨K,hK,bK⟩ := (B_sp i s).lipschitz i
  obtain ⟨L,hL,bL⟩ := q_ratio T i s
  refine ⟨K*L,mul_nonneg hK hL,fun x t p h => ?_⟩
  have hp := T.inPhase h.2
  have b := bK _ (Ioo_subset_Icc_self (Q0cand_amp_mem i hp.1 hp.2 h.1)) _ (outerT_mem i s t) t
  simp only [outerT,add_sub_cancel_left] at b
  exact b.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (bL x t p h) hK)
theorem sol_ratio : ∃ D ≥ 0, ∀ x t p, OK T s x t p → |sol P φm φp s (x,t,p)| ≤ D * (1+|x|) * |layerPhi P φm φp s x t p| := by
  obtain ⟨D,hD,bD⟩ := delta_ratio T i s
  refine ⟨D,hD,fun x t p h => ?_⟩
  have hp := T.inPhase h.2
  have b := ratio_side s (v := fun y => sol P φm φp s (y,t,p)) (ψ := fun y => layerPhi P φm φp s y t p)
    (A := fun y => layerA P φm φp s y t p) (G := fun y => g P φm φp s (y,t,p)) (k := 0) (m := 0)
    (fun y hy => sol_first T i s ⟨hy,h.2⟩) (fun y hy => phi_ode T i s ⟨hy,h.2⟩)
    (fun y hy => ((g_cd i s (z := (y,t,p)) hy hp).continuousAt.comp (f := fun u => (u,t,p)) (by fun_prop)).continuousWithinAt)
    (fun y hy => (phi_pos T i s ⟨hy,h.2⟩).ne') (by simp [sol]) hD
    (fun y hy => by simpa only [pow_zero,mul_one] using bD y t p ⟨hy,h.2⟩) x h.1
  simpa using b
def Bound (T : Tube P φm φp p₀) (s : Side) (w f : X → ℝ) : Prop :=
  ∃ K ≥ 0, ∀ x t p, OK T s x t p → |f (x,t,p)| ≤ K * w (x,t,p)
noncomputable def wt (P : EquationData) (φm φp : Field) (s : Side) (n : ℕ) (z : X) :=
  (1+|z.1|)^n * |layerPhi P φm φp s z.1 z.2.1 z.2.2|
abbrev UB (T : Tube P φm φp p₀) (s : Side) := Bound T s (fun _ => 1)
abbrev RB (T : Tube P φm φp p₀) (s : Side) (n : ℕ) := Bound T s (wt P φm φp s n)
namespace Bound
variable {T s} {u v f h j : X → ℝ}
omit i in
theorem congr (b : Bound T s u f) (e : ∀ x t p, OK T s x t p → f (x,t,p) = h (x,t,p)) : Bound T s u h := by
  obtain ⟨c,hc,b⟩ := b; exact ⟨c,hc,fun x t p ok => e x t p ok ▸ b x t p ok⟩
omit i in
theorem add (b : Bound T s u f) (c : Bound T s u h) : Bound T s u (fun z => f z + h z) := by
  obtain ⟨a,ha,ba⟩ := b; obtain ⟨d,hd,bd⟩ := c
  exact ⟨a+d,add_nonneg ha hd,fun x t p ok => by simpa only [add_mul] using (abs_add_le _ _).trans (add_le_add (ba x t p ok) (bd x t p ok))⟩
omit i in
theorem neg (b : Bound T s u f) : Bound T s u (fun z => -f z) := by simpa [Bound] using b
omit i in
theorem mul (b : Bound T s u f) (c : Bound T s v h) : Bound T s (fun z => u z * v z) (fun z => f z * h z) := by
  obtain ⟨a,ha,ba⟩ := b; obtain ⟨d,hd,bd⟩ := c
  refine ⟨a*d,mul_nonneg ha hd,fun x t p ok => ?_⟩
  rw [abs_mul]; exact (mul_le_mul (ba x t p ok) (bd x t p ok) (abs_nonneg _) ((abs_nonneg _).trans (ba x t p ok))).trans_eq (by ring)
omit i in
theorem um (b : UB T s f) (c : Bound T s v h) : Bound T s v (fun z => f z * h z) := by simpa only [one_mul] using b.mul c
omit i in
theorem mu (b : Bound T s v f) (c : UB T s h) : Bound T s v (fun z => f z * h z) := by simpa only [mul_one] using b.mul c
omit i in
theorem lift {l n : ℕ} (b : RB T s l f) (hl : l ≤ n) : RB T s n f := by
  obtain ⟨a,ha,ba⟩ := b
  refine ⟨a,ha,fun x t p ok => (ba x t p ok).trans (mul_le_mul_of_nonneg_left ?_ ha)⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hl) (abs_nonneg _)
theorem exp {n : ℕ} (b : RB T s n f) : ∃ C k, 0 ≤ C ∧ 0 < k ∧ ∀ x t p, OK T s x t p → |f (x,t,p)| ≤ C * Real.exp (-k * |x|) := by
  obtain ⟨c,hc,bc⟩ := b
  obtain ⟨a,k,ha,hk,ba⟩ := exists_Q0cand_deriv_tail i T.hq T.hq' T.gap
  obtain ⟨d,hd,bd⟩ := pow_mul_exp_abs_le hk n
  refine ⟨c*a*d,k/2,by positivity,half_pos hk,fun x t p ok => ?_⟩
  have hp := T.inPhase ok.2
  have H : |layerPhi P φm φp s x t p| ≤ a * Real.exp (-k*|x|) := by
    unfold layerPhi familyXi; rw [derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff s ok.1) (Q0slice_xi_hasDerivAt i s ok.1 hp)]
    exact ba s t x p ok.1 (ok.2.trans_le (min_le_right _ _))
  apply (bc x t p ok).trans
  calc c * wt P φm φp s n (x,t,p) ≤ c * ((1+|x|)^n * (a * Real.exp (-k*|x|))) := by unfold wt; gcongr
       _ = (c*a)*((1+|x|)^n * Real.exp (-k*|x|)) := by ring
       _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (bd x) (mul_nonneg hc ha.le)
theorem ub {n : ℕ} (b : RB T s n f) : UB T s f := by
  obtain ⟨C,k,hC,hk,H⟩ := b.exp i
  exact ⟨C,hC,fun x t p ok => (H x t p ok).trans (mul_le_mul_of_nonneg_left (exp_neg_abs_le_one hk x) hC)⟩
end Bound
inductive Par where | time | level
namespace Par
def val : Par → X → ℝ | .time,z => z.2.1 | .level,z => z.2.2
def line : Par → X → ℝ → X | .time,z,v => (z.1,v,z.2.2) | .level,z,v => (z.1,z.2.1,v)
def vec : Par → X | .time => (0,1,0) | .level => (0,0,1)
def ord : Par → ℕ | .time => 1 | .level => 0
end Par
local notation "Q" => (pack (Q0cand P φm φp s))
local notation "V" => (sol P φm φp s)
local notation "G" => (g P φm φp s)
local notation "L" => (pack (layerA P φm φp s))
local notation "Φ" => (pack (layerPhi P φm φp s))
local notation "o" => (outerT P φm φp s)
noncomputable def state (P : EquationData) (φm φp : Field) (s : Side) (z : X) := outerT P φm φp s z.2.1 + pack (Q0cand P φm φp s) z
local notation "St" => (state P φm φp s)
noncomputable def along (θ : Par) (f : X → ℝ) (z : X) := deriv (fun v => f (θ.line z v)) (θ.val z)
def Has (θ : Par) (T : Tube P φm φp p₀) (s : Side) (f df : X → ℝ) := ∀ x t p, OK T s x t p →
  HasDerivAt (fun v => f (θ.line (x,t,p) v)) (df (x,t,p)) (θ.val (x,t,p))
variable {θ : Par}
namespace Has
variable {T s} {f g df dg : X → ℝ}
omit i in
theorem add (h : Has θ T s f df) (h' : Has θ T s g dg) : Has θ T s (fun z => f z + g z) (fun z => df z + dg z) :=
  fun x t p H => (h x t p H).add (h' x t p H)
omit i in
theorem sub (h : Has θ T s f df) (h' : Has θ T s g dg) : Has θ T s (fun z => f z - g z) (fun z => df z - dg z) :=
  fun x t p H => (h x t p H).sub (h' x t p H)
omit i in
theorem mul (h : Has θ T s f df) (h' : Has θ T s g dg) : Has θ T s (fun z => f z * g z) (fun z => df z * g z + f z * dg z) := by
  intro x t p H
  have hh := (h x t p H).mul (h' x t p H)
  cases θ <;> exact hh
omit i in
theorem val (h : Has θ T s f df) {x t p : ℝ} (H : OK T s x t p) : along θ f (x,t,p) = df (x,t,p) := (h x t p H).deriv
end Has
theorem near_line (θ : Par) {x t p : ℝ} (h : OK T s x t p) : ∀ᶠ v in 𝓝 (θ.val (x,t,p)),
    let z := θ.line (x,t,p) v; OK T s z.1 z.2.1 z.2.2 := by
  cases θ with
  | time =>
    have ht : Continuous (fun u => |p-p₀ u|) := (continuous_const.sub (contDiff_p0 i).continuous).abs
    filter_upwards [ht.continuousAt.eventually_lt_const h.2] with v hv
    exact ⟨h.1,hv⟩
  | level =>
    have ht : Continuous (fun v : ℝ => |v-p₀ t|) := (continuous_id.sub continuous_const).abs
    filter_upwards [ht.continuousAt.eventually_lt_const h.2] with v hv
    exact ⟨h.1,hv⟩
omit i in
theorem par_line (θ : Par) (z : X) : HasDerivAt (θ.line z) θ.vec (θ.val z) := by
  cases θ with
  | time => exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  | level => exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
noncomputable def dir (f : X → ℝ) (v : X) (z : X) := fderiv ℝ f z v
omit i in
theorem dir_has {f : X → ℝ} (θ : Par) (hf : ∀ x t p, OK T s x t p → DifferentiableAt ℝ f (x,t,p)) :
    Has θ T s f (dir f θ.vec) := by
  intro x t p h
  have H := (hf x t p h).hasFDerivAt
  cases θ <;> exact H.comp_hasDerivAt (f := _) _ (par_line _ (x,t,p))
omit i in
theorem dir_clairaut {f : X → ℝ} {z : X} (h : ContDiffAt ℝ 2 f z) (v w : X) :
    dir (dir f v) w z = dir (dir f w) v z := by
  have H := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have K (u : X) : fderiv ℝ (dir f u) z = (fderiv ℝ (fderiv ℝ f) z).flip u := by
    apply HasFDerivAt.fderiv
    unfold dir
    simpa only [ContinuousLinearMap.compSL_apply,ContinuousLinearMap.comp_zero,zero_add] using H.clm_apply (hasFDerivAt_const u z)
  unfold dir at *; rw [K v,K w]; exact h.isSymmSndFDerivAt (by norm_num) w v
theorem var_ode {f k fθ kθ : X → ℝ} (θ : Par)
    (hcd : ∀ x t p, OK T s x t p → ContDiffAt ℝ 2 f (x,t,p))
    (hξ : ∀ x t p, OK T s x t p → HasDerivWithinAt (fun y => f (y,t,p)) (k (x,t,p)) (layerDomain s) x)
    (hp : Has θ T s f fθ) (hd : Has θ T s k kθ) {x t p : ℝ} (h : OK T s x t p) :
    HasDerivWithinAt (fun y => fθ (y,t,p)) (kθ (x,t,p)) (layerDomain s) x := by
  let dx : X := (1,0,0)
  have reg (v : X) {y u a : ℝ} (ok : OK T s y u a) : ContDiffAt ℝ 1 (dir f v) (y,u,a) :=
    ((hcd y u a ok).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have evθ {y u a : ℝ} (ok : OK T s y u a) : fθ (y,u,a) = dir f θ.vec (y,u,a) :=
    (hp.val ok).symm.trans ((dir_has T s θ (fun z u a ok => (hcd z u a ok).differentiableAt (by norm_num))).val ok)
  have evx {y u a : ℝ} (ok : OK T s y u a) : dir f dx (y,u,a) = k (y,u,a) :=
    ((hasDerivAt_axis (z := (y,u,a)) ((hcd y u a ok).differentiableAt (by norm_num))).hasDerivWithinAt.derivWithin (layerDomain_uniqueDiff s ok.1)).symm.trans
      ((hξ y u a ok).derivWithin (layerDomain_uniqueDiff s ok.1))
  have heq : (fun v => dir f dx (θ.line (x,t,p) v)) =ᶠ[𝓝 (θ.val (x,t,p))] fun v => k (θ.line (x,t,p) v) := by
    filter_upwards [near_line T i s θ h] with v hv
    exact evx hv
  have H := dir_has T s θ (f := dir f dx) (fun _ _ _ ok => (reg dx ok).differentiableAt (by norm_num))
  have K : dir (dir f dx) θ.vec (x,t,p) = kθ (x,t,p) := (H.val h).symm.trans (heq.deriv_eq.trans (hd.val h))
  have hD := (hasDerivAt_axis (z := (x,t,p)) ((reg θ.vec h).differentiableAt (by norm_num))).hasDerivWithinAt (s := layerDomain s)
  change HasDerivWithinAt _ (dir (dir f θ.vec) dx (x,t,p)) _ _ at hD
  rw [dir_clairaut (hcd x t p h),K] at hD
  exact hD.congr (fun _ hy => evθ ⟨hy,h.2⟩) (evθ h)
noncomputable def dq (P : EquationData) (φm φp : Field) (s : Side) : Par → X → ℝ
  | .time,z => q0T P φm φp s z.2.2 z.1 z.2.1
  | .level,z => familyP (Q0cand P φm φp s) z.1 z.2.1 z.2.2
noncomputable def de (P : EquationData) (φm φp : Field) (s : Side) : Par → X → ℝ
  | .time,z => deriv (outerT P φm φp s) z.2.1
  | .level,_ => 0
local notation "DQ" => (dq P φm φp s)
local notation "DE" => (de P φm φp s)
local notation "O" => (fun z : X => outerT P φm φp s (Prod.fst (Prod.snd z)))
theorem q_has (θ : Par) : Has θ T s Q (DQ θ) := by
  intro x t p h; have hp := T.inPhase h.2
  cases θ with
  | time => exact Q0_sliceT_hasDerivAt i s h.1 hp
  | level => exact Q0cand_slice_hasDerivAt i hp.1 hp.2 h.1
theorem outer_has (θ : Par) : Has θ T s O (DE θ) := by
  intro x t p _; cases θ with
  | time => exact ((outerT_contDiff i s).differentiable (by norm_num) t).hasDerivAt
  | level => exact hasDerivAt_const p (o t)
theorem dq_bound (θ : Par) : RB T s θ.ord (DQ θ) := by
  cases θ with
  | time =>
    obtain ⟨M,hM,b⟩ := qt_ratio T i s
    exact ⟨M,hM,fun x t p h => by simpa only [dq,wt,Par.ord,pow_one,mul_assoc] using b x t p h⟩
  | level =>
    refine ⟨T.d⁻¹,inv_nonneg.mpr T.hd.le,fun x t p h => ?_⟩
    have hp := T.inPhase h.2
    simp only [dq,Par.ord,wt,pow_zero,one_mul,familyP_Q0cand_eq_div i s hp.1 hp.2 h.1,abs_div, inv_mul_eq_div]
    apply div_le_div_of_nonneg_left (abs_nonneg _) T.hd
    exact (T.phi0 s t p (h.2.trans_le (min_le_left _ _))).trans (le_abs_self _)
theorem de_bound (θ : Par) : UB T s (DE θ) := by
  cases θ with
  | time => obtain ⟨M,hM,b⟩ := exists_outer_deriv_bound i s; exact ⟨M,hM,fun _ t _ _ => (b t).trans_eq (mul_one M).symm⟩
  | level => exact ⟨0,le_rfl,by simp [de]⟩
noncomputable def co (j : ℝ × ℝ → ℝ) (u : X → ℝ) (z : X) := j (u z,z.2.1)
noncomputable def coD (P : EquationData) (θ : Par) (j : ℝ × ℝ → ℝ) (u du : X → ℝ) (z : X) :=
  co (ju P j) u z * du z + co (jt P j) u z * (if θ matches .time then 1 else 0)
theorem co_has {j : ℝ × ℝ → ℝ} (hj : SP P 1 j) (θ : Par) {u du : X → ℝ} (h : Has θ T s u du)
    (hm : ∀ x t p, OK T s x t p → u (x,t,p) ∈ Icc P.stateLo P.stateHi) :
    Has θ T s (co j u) (coD P θ j u du) := by
  intro x t p ok
  have H := (hj.cd.differentiableOn (by decide) (u (x,t,p),t) ⟨hm x t p ok,mem_univ _⟩).hasFDerivWithinAt
  have hd := h x t p ok
  have hv := near_line T i s θ ok
  cases θ with
  | time =>
    have C := hd.prodMk (hasDerivAt_id t)
    have hh := H.comp_hasDerivAt (f := fun v => (u (x,v,p),v)) t C (hv.mono (fun v hv => ⟨hm _ _ _ hv,mem_univ _⟩))
    have e : (du (x,t,p), (1:ℝ)) = du (x,t,p) • ((1:ℝ),(0:ℝ)) + ((0:ℝ),1) := by ext <;> simp
    rw [e,map_add,map_smul] at hh
    simpa [coD,co,Par.line,Par.val,ju,jt,dirK,MassBounds.Strip,Function.comp_def,mul_comm] using hh
  | level =>
    have C := hd.prodMk (hasDerivAt_const p t)
    have hh := H.comp_hasDerivAt (f := fun v => (u (x,t,v),t)) p C (hv.mono (fun v hv => ⟨hm _ _ _ hv,mem_univ _⟩))
    have e : (du (x,t,p), (0:ℝ)) = du (x,t,p) • ((1:ℝ),(0:ℝ)) := by ext <;> simp
    rw [e,map_smul] at hh
    simpa [coD,co,Par.line,Par.val,ju,jt,dirK,MassBounds.Strip,Function.comp_def,mul_comm] using hh
local notation "β" => (B (P := P) s)
local notation "bU" => (co (ju P β) St)
local notation "ds" => (fun θ z => DE θ z + DQ θ z)
local notation "Ac" => (fun θ => coD P θ β St (ds θ))
local notation "Ec" => (fun θ => coD P θ β O (DE θ))
local notation "dg" => (fun θ z => Ac θ z - Ec θ z)
theorem st_mem {x t p : ℝ} (h : OK T s x t p) : St (x,t,p) ∈ Icc P.stateLo P.stateHi :=
  Ioo_subset_Icc_self (Q0cand_amp_mem i (T.inPhase h.2).1 (T.inPhase h.2).2 h.1)
theorem co_bound {j : ℝ × ℝ → ℝ} {n : ℕ} (hj : SP P n j) {u : X → ℝ}
    (hu : ∀ x t p, OK T s x t p → u (x,t,p) ∈ Icc P.stateLo P.stateHi) : UB T s (co j u) := by
  obtain ⟨M,hM,b⟩ := hj.bound i
  exact ⟨M,hM,fun x t p ok => (b _ (hu x t p ok) t).trans_eq (mul_one _).symm⟩
theorem co_diff {j : ℝ × ℝ → ℝ} {n : ℕ} (hj : SP P (n+1) j) : RB T s 0 (fun z => co j St z - co j O z) := by
  obtain ⟨M,hM,b⟩ := hj.lipschitz i
  obtain ⟨K,hK,c⟩ := q_ratio T i s
  refine ⟨M*K,mul_nonneg hM hK,fun x t p ok => ?_⟩
  have bb := b _ (st_mem T i s ok) _ (outerT_mem i s t) t
  simp only [state,add_sub_cancel_left] at bb
  simpa only [co,state,wt,pow_zero,one_mul,mul_assoc] using bb.trans (mul_le_mul_of_nonneg_left (c x t p ok) hM)
omit i in
theorem bound_const (a : ℝ) : UB T s (fun _ => a) := ⟨|a|,abs_nonneg _,fun _ _ _ _ => (mul_one _).symm.le⟩
theorem coD_bound {j : ℝ × ℝ → ℝ} {n : ℕ} (hj : SP P (n+1) j) (θ : Par) : UB T s (coD P θ j St (ds θ)) := by
  have H (v : ℝ × ℝ) := co_bound T i s (hj.dir i v) (fun _ _ _ ok => st_mem T i s ok)
  exact ((H (1,0)).um ((de_bound T i s θ).add ((dq_bound T i s θ).ub i))).add ((H (0,1)).um (bound_const T s _))
theorem ac_has (θ : Par) {j : ℝ × ℝ → ℝ} (hj : SP P 1 j) : Has θ T s (co j St) (coD P θ j St (ds θ)) :=
  co_has T i s hj θ ((outer_has T i s θ).add (q_has T i s θ)) (fun _ _ _ ok => st_mem T i s ok)
theorem dg_has (θ : Par) : Has θ T s G (dg θ) :=
  (ac_has T i s θ ((B_sp i s).of_le (by decide))).sub (co_has T i s ((B_sp i s).of_le (by decide)) θ (outer_has T i s θ) (fun _ t _ _ => outerT_mem i s t))
theorem dg_bound (θ : Par) : RB T s θ.ord (dg θ) := by
  have bs := B_sp i s
  have bu := co_bound T i s (bs.dir i (1,0)) (fun _ _ _ ok => st_mem T i s ok)
  have k := (co_diff T i s (bs.dir i (1,0))).lift (Nat.zero_le θ.ord)
  have l := (co_diff T i s (bs.dir i (0,1))).lift (Nat.zero_le θ.ord)
  have H := ((k.mu (de_bound T i s θ)).add (bu.um (dq_bound T i s θ))).add (l.mu (bound_const T s (if θ matches .time then 1 else 0)))
  exact H.congr (by intro x t p _; cases θ <;> simp [coD] <;> ring)
theorem sol_rb : RB T s 1 V := by
  obtain ⟨K,hK,b⟩ := sol_ratio T i s
  exact ⟨K,hK,fun x t p ok => by simpa only [wt,pow_one,mul_assoc] using b x t p ok⟩
theorem delta_rb : RB T s 0 G := by
  obtain ⟨K,hK,b⟩ := delta_ratio T i s
  exact ⟨K,hK,fun x t p ok => by simpa [wt] using b x t p ok⟩
local notation "vθ" => (fun θ => dir V (Par.vec θ))
local notation "rhs" => (fun θ z => Ac θ z * V z + dg θ z)
local notation "vx" => (fun z => L z * V z + G z)
local notation "vxθ" => (fun θ z => Ac θ z * V z + L z * vθ θ z + dg θ z)
theorem vcd {x t p : ℝ} (ok : OK T s x t p) : ContDiffAt ℝ 2 V (x,t,p) :=
  sol_cd i s (z := (x,t,p)) ok.1 (T.inPhase ok.2) (fun _ hy => (phi_pos T i s ⟨hy,ok.2⟩).ne')
theorem v_has (θ : Par) : Has θ T s V (vθ θ) :=
  dir_has T s θ (fun _ _ _ ok => (vcd T i s ok).differentiableAt (by norm_num))
theorem vx_has (θ : Par) : Has θ T s vx (vxθ θ) :=
  ((ac_has T i s θ ((B_sp i s).of_le (by decide))).mul (v_has T i s θ)).add (dg_has T i s θ)
theorem rhs_bound (θ : Par) : RB T s θ.ord (rhs θ) := by
  cases θ with
  | time => exact ((coD_bound T i s (B_sp i s) .time).um (sol_rb T i s)).add (dg_bound T i s .time)
  | level =>
    have b := (co_bound T i s ((B_sp i s).dir i (1,0)) (fun _ _ _ ok => st_mem T i s ok)).um (dq_bound T i s .level)
    apply ((b.mu ((sol_rb T i s).ub i)).add (dg_bound T i s .level)).congr
    intro x t p _; simp [coD,de]
theorem rhs_cont (θ : Par) {t p : ℝ} (hp : |p-p₀ t| < T.rad) : ContinuousOn (fun x => rhs θ (x,t,p)) (layerDomain s) := by
  have nj : ∀ (f : X → ℝ), (∀ x ∈ layerDomain s, ContDiffAt ℝ 2 f (x,t,p)) → ContinuousOn (fun x => dir f θ.vec (x,t,p)) (layerDomain s) := by
    intro f hf x hx
    have hd := ((hf x hx).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := θ.vec))
    exact (hd.continuousAt.comp (f := fun y : ℝ => (y,t,p)) (by fun_prop)).continuousWithinAt
  have la (x : ℝ) (hx : x ∈ layerDomain s) : ContDiffAt ℝ 2 L (x,t,p) := by
    have h1 := g_cd i s (z := (x,t,p)) hx (T.inPhase hp)
    have h2 := ((valAe_contDiff_three i s).of_le (m := 2) (by norm_num)).comp (show ContDiff ℝ 2 (fun z : X => z.2.1) by fun_prop)
    exact (h1.add h2.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall (fun _ => (sub_add_cancel _ _).symm))
  have cc : ContinuousOn (fun x => V (x,t,p)) (layerDomain s) := fun x hx => ((vcd T i s ⟨hx,hp⟩).continuousAt.comp (f := fun y : ℝ => (y,t,p)) (by fun_prop)).continuousWithinAt
  have dl := nj L la
  have dg' := nj G (fun x hx => g_cd i s (z := (x,t,p)) hx (T.inPhase hp))
  apply (dl.mul cc |>.add dg').congr
  intro x hx
  have ok : OK T s x t p := ⟨hx,hp⟩
  have hgc : Has θ T s G (dir G θ.vec) := dir_has T s θ (fun x t p h => (g_cd i s (z := (x,t,p)) h.1 (T.inPhase h.2)).differentiableAt (by norm_num))
  have eqg := ((dg_has T i s θ).val ok).symm.trans (hgc.val ok)
  have eqA := (ac_has T i s θ ((B_sp i s).of_le (m := 1) (by decide)) x t p ok).deriv
  have eqA' := ((la x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hh : HasDerivAt (fun v => L (θ.line (x,t,p) v)) (dir L θ.vec (x,t,p)) (θ.val (x,t,p)) := by
    cases θ with
    | time => exact eqA'.comp_hasDerivAt (f := Par.time.line (x,t,p)) t (par_line .time (x,t,p))
    | level => exact eqA'.comp_hasDerivAt (f := Par.level.line (x,t,p)) p (par_line .level (x,t,p))
  exact congrArg₂ (fun a b => a*V (x,t,p)+b) (eqA.symm.trans hh.deriv) eqg
theorem dv_rb (θ : Par) : RB T s (θ.ord+1) (vθ θ) := by
  obtain ⟨N,hN,bN⟩ := rhs_bound T i s θ
  refine ⟨N,hN,fun x t p h => ?_⟩
  have ode (y : ℝ) (hy : y ∈ layerDomain s) := var_ode T i s θ (fun _ _ _ H => vcd T i s H)
    (fun _ _ _ H => sol_first T i s H) (v_has T i s θ) (vx_has T i s θ) (x := y) (t := t) (p := p) ⟨hy,h.2⟩
  have bz : vθ θ (0,t,p) = 0 := by
    have hh := (v_has T i s θ 0 t p ⟨layerDomain_zero s,h.2⟩).deriv
    rw [← hh]; cases θ <;> simp [Par.line,sol]
  have H := ratio_side s (v := fun y => vθ θ (y,t,p)) (ψ := fun y => Φ (y,t,p))
    (A := fun y => L (y,t,p)) («G» := fun y => rhs θ (y,t,p)) (m := 0) (n := N) (k := θ.ord)
    (fun y hy => (ode y hy).congr_deriv (by ring)) (fun y hy => phi_ode T i s ⟨hy,h.2⟩) (rhs_cont T i s θ h.2)
    (fun y hy => (phi_pos T i s ⟨hy,h.2⟩).ne') (by simp [bz]) hN
    (fun y hy => by simpa only [wt,pack,mul_assoc] using bN y t p ⟨hy,h.2⟩) x h.1
  simpa only [wt,pack,zero_add,mul_assoc] using H
def Pair (θ : Par) (T : Tube P φm φp p₀) (s : Side) (W : (X → ℝ) → Prop) (f : X → ℝ) :=
  W f ∧ ∃ df, Has θ T s f df ∧ W df
namespace Pair
variable {s T} {W : (X → ℝ) → Prop} {f h : X → ℝ}
omit i in
theorem add {θ : Par} (a : Pair θ T s W f) (b : Pair θ T s W h)
    (op : ∀ {u v}, W u → W v → W (fun z => u z + v z)) : Pair θ T s W (fun z => f z + h z) := by
  obtain ⟨b0,b1,hd,b2⟩ := b; obtain ⟨a0,a1,he,a2⟩ := a
  exact ⟨op a0 b0,_,he.add hd,op a2 b2⟩
omit i in
theorem mul {θ : Par} {U W' W : (X → ℝ) → Prop} (a : Pair θ T s U f) (b : Pair θ T s W' h)
    (op : ∀ {f g}, U f → W' g → W (fun z => f z*g z)) (ad : ∀ {f g}, W f → W g → W (fun z => f z+g z)) :
    Pair θ T s W (fun z => f z*h z) := by
  obtain ⟨b0,b1,hd,b2⟩ := b; obtain ⟨a0,a1,he,a2⟩ := a
  exact ⟨op a0 b0,_,he.mul hd,ad (op a2 b0) (op a0 b2)⟩
omit i in
theorem mono {θ : Par} {U W' : (X → ℝ) → Prop} (a : Pair θ T s U f) (op : ∀ {g}, U g → W' g) : Pair θ T s W' f := by
  obtain ⟨h,_,hd,b⟩ := a; exact ⟨op h,_,hd,op b⟩
end Pair
theorem v_pair (θ : Par) : Pair θ T s (RB T s 2) V := ⟨(sol_rb T i s).lift (by decide),_,v_has T i s θ,
  (dv_rb T i s θ).lift (by cases θ <;> decide)⟩
theorem delta_pair (θ : Par) : Pair θ T s (RB T s 2) G := ⟨(delta_rb T i s).lift (by decide),_,dg_has T i s θ,
  (dg_bound T i s θ).lift (by cases θ <;> decide)⟩
theorem coeff_pair {j : ℝ × ℝ → ℝ} {n : ℕ} (hj : SP P (n+1) j) (θ : Par) : Pair θ T s (UB T s) (co j St) :=
  ⟨co_bound T i s hj (fun _ _ _ => st_mem T i s),_,ac_has T i s θ (hj.of_le (by omega)),coD_bound T i s hj θ⟩
theorem phi_pair (θ : Par) : Pair θ T s (RB T s 2) Φ := by
  have H : RB T s 0 Φ := ⟨1,zero_le_one,by simp [wt,pack]⟩
  refine ⟨H.lift (by decide),?_⟩
  have ba : UB T s L := (coeff_pair T i s (B_sp i s) θ).1
  cases θ with
  | level =>
    refine ⟨_,?_,(ba.um (dq_bound T i s .level)).lift (by decide)⟩
    intro x t p ok; exact familyXi_Q0cand_slice_hasDerivAt i (T.inPhase ok.2).1 (T.inPhase ok.2).2 ok.1
  | time =>
    obtain ⟨M,hM,bM⟩ := exists_psiTilde_t_bound i s
    obtain ⟨K,hK,bK⟩ := q_ratio T i s
    have br : RB T s 0 (fun z => q0R P φm φp s z.2.2 z.1 z.2.1) := by
      refine ⟨M*K,mul_nonneg hM hK,fun x t p ok => ?_⟩
      have hp := T.inPhase ok.2
      have H := q0R_abs_le i s bM (Q0cand_amp_mem i hp.1 hp.2 ok.1)
      simpa only [wt,pow_zero,one_mul,mul_assoc] using H.trans (mul_le_mul_of_nonneg_left (bK x t p ok) hM)
    refine ⟨_,?_,(((dq_bound T i s .time).mu ba).lift (by decide : 1 ≤ 2)).add (br.lift (by decide))⟩
    intro x t p ok
    have hp := T.inPhase ok.2
    have hh := Q0xi_t_hasDerivAt i s ok.1 hp
    have hu := Ioo_subset_Icc_self (Q0cand_amp_mem i hp.1 hp.2 ok.1)
    rw [coefPair_eq_sideCoeff P s hu,sideCoeff_eq_sideA hu] at hh; exact hh
local notation "vxx" => (fun z => L z * vx z + bU z * Φ z * (V z + 1))
theorem v_xx {x t p : ℝ} (ok : OK T s x t p) : HasDerivWithinAt (fun y => vx (y,t,p)) (vxx (x,t,p)) (layerDomain s) x := by
  have hp := T.inPhase ok.2
  have ha : HasDerivWithinAt (fun y => L (y,t,p)) (layerAx P φm φp s x t p) (layerDomain s) x := by
    cases s with
    | minus => exact layerCoef_hasDerivWithin_minus i t hp ok.1
    | plus => exact layerCoef_hasDerivWithin_plus i t hp ok.1
  have be : bU (x,t,p) = derivWithin (fun z => sideA P s z (P.x0 t) t 0) (Icc P.stateLo P.stateHi) (St (x,t,p)) := by
    have hu := Q0cand_amp_mem i hp.1 hp.2 ok.1
    exact (dirK_fst_eq_deriv (j := β) ((B_sp i s).cd.of_le (by norm_num)) hu t).trans (sideA_hasDerivAt_interior i s hu).deriv
  have HH := (ha.mul (sol_first T i s ok)).add (ha.sub_const (layerAbar P φm φp s t))
  apply HH.congr_deriv; dsimp only; rw [be]; unfold layerAx; dsimp only [pack,state,outerT]; ring
omit i in
theorem const_pair (θ : Par) (a : ℝ) : Pair θ T s (UB T s) (fun _ => a) :=
  ⟨bound_const T s a,fun _ => 0,fun x t p _ => hasDerivAt_const (θ.val (x,t,p)) a,bound_const T s 0⟩
theorem spatial_pairs (θ : Par) : Pair θ T s (RB T s 2) vx ∧ Pair θ T s (RB T s 2) vxx := by
  have a := coeff_pair T i s (B_sp i s) θ
  have u := coeff_pair T i s ((B_sp i s).dir i (1,0)) θ
  have v := v_pair T i s θ
  have f := phi_pair T i s θ
  have x := (a.mul v Bound.um Bound.add).add (delta_pair T i s θ) Bound.add
  exact ⟨x,(a.mul x Bound.um Bound.add).add ((u.mul f Bound.um Bound.add).mul
    ((v.mono (fun h => h.ub i)).add (const_pair T s θ 1) Bound.add) Bound.mu Bound.add) Bound.add⟩
noncomputable def sx (s : Side) (f : Family) (a : ℕ) (z : X) := iteratedDerivWithin a (fun y => f y z.2.1 z.2.2) (layerDomain s) z.1
noncomputable def mu (P : EquationData) (φm φp : Field) (E : ℝ) (s : Side) (z : X) := muSide P φm φp E s (P.x0 z.2.1) z.2.1
local notation "M" => (mu P φm φp E s)
local notation "part" => (q0Part P φm φp E s)
local notation "hom" => (q0Hom P φm φp E s)
local notation "fullQ" => (q0Full P φm φp E s)
theorem mu_pair (θ : Par) : Pair θ T s (UB T s) M := by
  obtain ⟨K,hK,b⟩ := exists_mu_bound i s
  refine ⟨⟨K,hK,fun _ t _ _ => (b _ t (by cases s <;> first | exact interface_mem_left i t | exact interface_mem_right i t)).trans_eq (mul_one _).symm⟩,?_⟩
  cases θ with
  | time =>
    obtain ⟨K,hK,b⟩ := exists_muTrace_deriv_bound i s
    exact ⟨fun z => deriv (fun u => muSide P φm φp E s (P.x0 u) u) z.2.1,fun _ t _ _ => ((muTrace_contDiff i s).differentiable (by norm_num) t).hasDerivAt,
      K,hK,fun _ t _ _ => (b t).trans_eq (mul_one _).symm⟩
  | level => exact ⟨fun _ => 0,fun x t p _ => hasDerivAt_const p (M (x,t,p)),bound_const T s 0⟩
theorem part_x {x t p : ℝ} (ok : OK T s x t p) : HasDerivWithinAt (fun y => part y t p) (M (x,t,p)*vx (x,t,p)) (layerDomain s) x :=
  ((sol_first T i s ok).const_mul (M (x,t,p))).congr (fun y hy => q0Part_eq_sol i s (z := (y,t,p)) hy (T.inPhase ok.2)) (q0Part_eq_sol i s (z := (x,t,p)) ok.1 (T.inPhase ok.2))
theorem part_xx {x t p : ℝ} (ok : OK T s x t p) : HasDerivWithinAt (fun y => familyXi (layerDomain s) part y t p) (M (x,t,p)*vxx (x,t,p)) (layerDomain s) x :=
  ((v_xx T i s ok).const_mul (M (x,t,p))).congr (fun _ hy => (part_x T i s ⟨hy,ok.2⟩).derivWithin (layerDomain_uniqueDiff s hy)) ((part_x T i s ok).derivWithin (layerDomain_uniqueDiff s ok.1))
theorem transfer {θ : Par} {f h : X → ℝ} {W : (X → ℝ) → Prop} (b : Pair θ T s W f)
    (tr : ∀ {l k}, W l → (∀ x t p, OK T s x t p → l (x,t,p) = k (x,t,p)) → W k)
    (e : ∀ x t p, OK T s x t p → f (x,t,p) = h (x,t,p)) : Pair θ T s W h := by
  obtain ⟨b0,df,hf,bd⟩ := b
  refine ⟨tr b0 e,df,fun x t p ok => (hf x t p ok).congr_of_eventuallyEq ?_,bd⟩
  filter_upwards [near_line T i s θ ok] with v hv
  exact (e _ _ _ hv).symm
theorem part_pair (a : ℕ) (ha : a ≤ 2) (θ : Par) : Pair θ T s (RB T s 2) (sx s part a) := by
  have b := mu_pair T i s θ
  interval_cases a
  · exact transfer T i s (b.mul (v_pair T i s θ) Bound.um Bound.add) Bound.congr (fun x t p ok => by simpa [sx,mu,pack] using (q0Part_eq_sol i s (z := (x,t,p)) ok.1 (T.inPhase ok.2)).symm)
  · exact transfer T i s (b.mul (spatial_pairs T i s θ).1 Bound.um Bound.add) Bound.congr (fun x t p ok => by simpa only [sx,iteratedDerivWithin_one] using ((part_x T i s ok).derivWithin (layerDomain_uniqueDiff s ok.1)).symm)
  · exact transfer T i s (b.mul (spatial_pairs T i s θ).2 Bound.um Bound.add) Bound.congr (fun x t p ok => by simpa only [sx,iteratedDerivWithin_succ,iteratedDerivWithin_zero,familyXi] using ((part_xx T i s ok).derivWithin (layerDomain_uniqueDiff s ok.1)).symm)
theorem hom_diff (a : ℕ) (ha : a ≤ 2) (θ : Par) {x t p : ℝ} (ok : OK T s x t p) : DifferentiableAt ℝ (fun v => sx s hom a (θ.line (x,t,p) v)) (θ.val (x,t,p)) := by
  let qp := familyP (Q0cand P φm φp s)
  let b := bU
  have hp := T.inPhase ok.2
  have hc := familyP_Q0cand_familyClass i T.phase s
  have eqb {x t p : ℝ} (H : OK T s x t p) : b (x,t,p) = derivWithin (fun z => sideA P s z (P.x0 t) t 0) (Icc P.stateLo P.stateHi) (St (x,t,p)) := by
    have hp := T.inPhase H.2; have hu := Q0cand_amp_mem i hp.1 hp.2 H.1
    exact (dirK_fst_eq_deriv (j := β) ((B_sp i s).cd.of_le (by norm_num)) hu t).trans (sideA_hasDerivAt_interior i s hu).deriv
  have D (f : X → ℝ) (h : ∃ df, Has θ T s f df) : DifferentiableAt ℝ (fun v => f (θ.line (x,t,p) v)) (θ.val (x,t,p)) := by obtain ⟨_,hd⟩ := h; exact (hd x t p ok).differentiableAt
  have dm := D M ⟨_,(mu_pair T i s θ).2.choose_spec.1⟩
  have da := D L ⟨_,ac_has T i s θ ((B_sp i s).of_le (by decide))⟩
  have db := D b ⟨_,ac_has T i s θ (((B_sp i s).dir i (1,0)).of_le (by decide))⟩
  have dph := D Φ ⟨_,(phi_pair T i s θ).2.choose_spec.1⟩
  have dv : DifferentiableAt ℝ (fun v => pack qp (θ.line (x,t,p) v)) (θ.val (x,t,p)) := by
    cases θ with
    | time => exact (familyP_Q0cand_hasDerivAt_t i s hp.1 hp.2 ok.1).differentiableAt
    | level => exact (familyP_Q0cand_slice_hasDerivAt i hp.1 hp.2 ok.1).differentiableAt
  have hxe {x t p : ℝ} (H : OK T s x t p) := (hc.has_xi x t p H.1 (H.2.trans_le (min_le_left _ _))).differentiableWithinAt
  have hxx {x t p : ℝ} (H : OK T s x t p) := (hc.has_xixi x t p H.1 (H.2.trans_le (min_le_left _ _))).differentiableWithinAt
  interval_cases a
  · apply (dm.neg.mul dv).congr_of_eventuallyEq; filter_upwards with v; simp [sx,q0Hom,q0cand,mu,pack,qp]
  · apply (dm.neg.mul (da.mul dv)).congr_of_eventuallyEq
    filter_upwards [near_line T i s θ ok] with v H
    let z := θ.line (x,t,p) v
    change sx s hom 1 z = -M z * (L z * pack qp z)
    simp only [sx,iteratedDerivWithin_one]; change familyXi (layerDomain s) (fun y t p => (-muSide P φm φp E s (P.x0 t) t) * qp y t p) z.1 z.2.1 z.2.2 = _
    rw [familyXi_const_mul (hd := hxe H),familyXi_familyP_Q0cand i s _ (T.inPhase H.2) H.1]; rfl
  · apply (dm.neg.mul (((db.mul dph).add (da.mul da)).mul dv)).congr_of_eventuallyEq
    filter_upwards [near_line T i s θ ok] with v H
    let z := θ.line (x,t,p) v
    change sx s hom 2 z = -M z * ((b z * Φ z + L z * L z) * pack qp z)
    simp only [sx,iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    change familyXiXi (layerDomain s) (fun y t p => (-muSide P φm φp E s (P.x0 t) t) * qp y t p) z.1 z.2.1 z.2.2 = _
    rw [familyXiXi_const_mul H.1 (hxx H) (fun y hy => hxe ⟨hy,H.2⟩),familyXiXi_familyP_Q0cand i s _ (T.inPhase H.2) H.1]
    rw [show b z = _ from eqb H]; rfl
theorem sx_sum {a : ℕ} (ha : a ≤ 2) {x t p : ℝ} (ok : OK T s x t p) :
    sx s fullQ a (x,t,p) = sx s hom a (x,t,p) + sx s part a (x,t,p) := by
  have hc := q0cand_familyClass i T.phase s
  have hp := ok.2.trans_le (min_le_left _ _)
  have x1 {y : ℝ} (hy : y ∈ layerDomain s) : familyXi (layerDomain s) fullQ y t p = familyXi (layerDomain s) hom y t p + familyXi (layerDomain s) part y t p :=
    derivWithin_add (hc.has_xi y t p hy hp).differentiableWithinAt (part_x T i s ⟨hy,ok.2⟩).differentiableWithinAt
  interval_cases a
  · simp [sx,q0Full,q0Hom]
  · simpa only [sx,iteratedDerivWithin_one,familyXi] using x1 ok.1
  · simp only [sx,iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    change derivWithin (fun y => familyXi (layerDomain s) fullQ y t p) _ x = _
    rw [derivWithin_congr (fun y hy => x1 hy) (x1 ok.1)]
    exact derivWithin_add (hc.has_xixi x t p ok.1 hp).differentiableWithinAt (part_xx T i s ok).differentiableWithinAt
theorem par_sum {a : ℕ} (ha : a ≤ 2) (θ : Par) {x t p : ℝ} (ok : OK T s x t p) :
    along θ (sx s fullQ a) (x,t,p) = along θ (sx s hom a) (x,t,p) + along θ (sx s part a) (x,t,p) := by
  obtain ⟨_,df,hd,_⟩ := part_pair T i s a ha θ
  have eq : (fun v => sx s fullQ a (θ.line (x,t,p) v)) =ᶠ[𝓝 (θ.val (x,t,p))] fun v => sx s hom a (θ.line (x,t,p) v) + sx s part a (θ.line (x,t,p) v) := by
    filter_upwards [near_line T i s θ ok] with v hv; exact sx_sum T i s ha hv
  exact eq.deriv_eq.trans (deriv_add (hom_diff T i s a ha θ ok) (hd x t p ok).differentiableAt)
noncomputable def jet (s : Side) (f : Family) (a b c : ℕ) (z : X) := familyJet (layerDomain s) f a b c z.1 z.2.1 z.2.2
theorem jet_bound {a b c : ℕ} (ha : a ≤ 2) (hbc : b+c ≤ 1) : RB T s 2 (jet s part a b c) := by
  have H (θ : Par) : RB T s 2 (along θ (sx s part a)) := by
    obtain ⟨_,df,hd,bd⟩ := part_pair T i s a ha θ
    exact bd.congr (fun _ _ _ ok => (hd.val ok).symm)
  rcases (show b = 0 ∧ c = 0 ∨ b = 1 ∧ c = 0 ∨ b = 0 ∧ c = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (part_pair T i s a ha .time).1.congr (by intros; simp [jet,familyJet,sx])
  · exact (H .time).congr (by intros; simp [jet,familyJet,sx,along,Par.line,Par.val])
  · exact (H .level).congr (by intros; simp [jet,familyJet,sx,along,Par.line,Par.val])
theorem jet_sum {a b c : ℕ} (ha : a ≤ 2) (hbc : b+c ≤ 1) {x t p : ℝ} (ok : OK T s x t p) :
    jet s fullQ a b c (x,t,p) = jet s hom a b c (x,t,p) + jet s part a b c (x,t,p) := by
  rcases (show b = 0 ∧ c = 0 ∨ b = 1 ∧ c = 0 ∨ b = 0 ∧ c = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [jet,familyJet,iteratedDeriv_zero,sx] using sx_sum T i s ha ok
  · simpa only [jet,familyJet,iteratedDeriv_zero,iteratedDeriv_one,sx,along,Par.line,Par.val] using par_sum T i s ha .time ok
  · simpa only [jet,familyJet,iteratedDeriv_zero,iteratedDeriv_one,sx,along,Par.line,Par.val] using par_sum T i s ha .level ok
theorem part_all : ∃ C k, 0 ≤ C ∧ 0 < k ∧ ∀ x t p, OK T s x t p → ∀ a b c : ℕ, a ≤ 2 → b+c ≤ 1 →
    |jet s part a b c (x,t,p)| ≤ C * Real.exp (-k*|x|) := by
  classical
  let Bc (j : Fin 3) : ℕ := if j = 1 then 1 else 0
  let Cc (j : Fin 3) : ℕ := if j = 2 then 1 else 0
  have H (a j : Fin 3) := (jet_bound T i s (a := a.val) (b := Bc j) (c := Cc j) (by omega) (by fin_cases j <;> decide)).exp i
  choose C k hC hk hb using H
  let total := ∑ a : Fin 3, ∑ j : Fin 3, C a j
  let l := min (min (min (k 0 0) (k 0 1)) (k 0 2)) (min (min (min (k 1 0) (k 1 1)) (k 1 2)) (min (min (k 2 0) (k 2 1)) (k 2 2)))
  have hl : 0 < l := by simp only [l,lt_min_iff]; aesop
  have hle (a j : Fin 3) : l ≤ k a j := by fin_cases a <;> fin_cases j <;> simp [l,min_le_iff]
  have H' (a j : Fin 3) (x t p : ℝ) (ok : OK T s x t p) :=
    exp_bound_rate (hle a j) (hC a j) x (hb a j x t p ok)
  refine ⟨total,l,Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun j _ => hC a j)),hl,?_⟩
  intro x t p ok a b c ha hbc
  let a' : Fin 3 := ⟨a,by omega⟩
  have TT (j : Fin 3) := (H' a' j x t p ok).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun j _ => hC a' j) (Finset.mem_univ j)).trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun j _ => hC a j)) (Finset.mem_univ a'))) (Real.exp_pos _).le)
  rcases (show b = 0 ∧ c = 0 ∨ b = 1 ∧ c = 0 ∨ b = 0 ∧ c = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact TT 0
  · exact TT 1
  · exact TT 2
end Nine
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem exists_q0Full_tail_all (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d)
    (htube : ∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t)
    (hPhi : ∀ side t p, |p - p₀ t| < r → d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side → |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
        ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 → |familyJet (layerDomain side) (q0Full P φm φp E side) a b c ξ t p| ≤ C * Real.exp (-κ * |ξ|) := by
  by_cases hr : r ≤ 0
  · refine ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ t p _ hp => False.elim ?_⟩
    exact (not_lt_of_ge (abs_nonneg (p - p₀ t))) (hp.trans_le ((min_le_left _ _).trans hr))
  let T : Nine.Tube P φm φp p₀ := ⟨q,q',d,r,hq,hq',hd,hgap,htube,hPhi⟩
  obtain ⟨H,k,hH,hk,bH⟩ := exists_q0cand_tail_all i hq hq' hgap hd htube hPhi
  obtain ⟨A,l,hA,hl,ba⟩ := Nine.part_all T i .minus
  obtain ⟨B,m,hB,hm,bb⟩ := Nine.part_all T i .plus
  let K := min k (min l m)
  refine ⟨H+max A B,K,add_pos_of_pos_of_nonneg hH (hA.trans (le_max_left _ _)),lt_min hk (lt_min hl hm),?_⟩
  intro side x t p hx hp a b c ha hbc
  have ok : Nine.OK T side x t p := ⟨hx,hp⟩
  change |Nine.jet side (q0Full P φm φp E side) a b c (x,t,p)| ≤ _
  rw [Nine.jet_sum T i side ha hbc ok,add_mul]
  apply (abs_add_le _ _).trans (add_le_add (exp_bound_rate (min_le_left k _) hH.le x (bH side x t p hx hp a b c ha hbc)) _)
  cases side with
  | minus => exact (exp_bound_rate ((min_le_right k _).trans (min_le_left l m)) hA x (ba x t p ok a b c ha hbc)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  | plus => exact (exp_bound_rate ((min_le_right k _).trans (min_le_right l m)) hB x (bb x t p ok a b c ha hbc)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
end Rev128SecondOrderBarrier
