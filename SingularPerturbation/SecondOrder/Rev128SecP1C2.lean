import SingularPerturbation.SecondOrder.Rev128SecP1C2Delta
import SingularPerturbation.SecondOrder.Rev128SecU2Periodic

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
private theorem deriv_slice_meas {S : Set ℝ} (hS : MeasurableSet S) {G : ℝ → ℝ → ℝ}
    (hm : ∀ t, AEStronglyMeasurable (fun x => G x t) (volume.restrict S))
    (hd : ∀ x ∈ S, Differentiable ℝ (G x)) (t : ℝ) :
    AEStronglyMeasurable (fun x => deriv (G x) t) (volume.restrict S) := by
  obtain ⟨v, _, _, hv⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x => (v n)⁻¹ • (G x (t + v n) - G x t))
  · exact fun n => ((hm (t + v n)).sub (hm t)).const_smul ((v n)⁻¹)
  · filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
    exact ((hd x hx t).hasDerivAt.tendsto_slope_zero_right).comp hv
theorem HmReg_continuousOn_xi (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (corr : ℝ → ℝ) (t : ℝ) :
    ContinuousOn (fun x => HmReg P φm φp p₀ E side corr x t) (layerDomain side) := by
  obtain ⟨_, _, _, r, _, _, _, _, hr, htube, _⟩ := exists_layer_tail_data i
  have hc := Q0cand_familyClass i htube side
  have hs : MapsTo (fun x : ℝ => (x, (t, p₀ t))) (layerDomain side)
      (layerDomain side ×ˢ parameterDomain p₀ r) := fun _ hx => ⟨hx, by simpa [parameterDomain] using hr⟩
  have hcurve : Continuous (fun x : ℝ => (x, (t, p₀ t))) := continuous_id.prodMk continuous_const
  have hψ : ContinuousOn (fun x => psiT P φm φp p₀ side x t) (layerDomain side) :=
    hc.xi_c1.continuousOn.comp hcurve.continuousOn hs
  have hq : ContinuousOn (fun x => qT P φm φp p₀ side x t) (layerDomain side) :=
    hc.joint_c1.continuousOn.comp hcurve.continuousOn hs
  have hz : ContinuousOn (fun x => ptAT P φm φp p₀ side x t) (layerDomain side) :=
    ((continuousOn_const.add hq).prodMk continuousOn_const).prodMk continuousOn_const
  have hmap : MapsTo (fun x => ptAT P φm φp p₀ side x t) (layerDomain side) (boxSet P E side) :=
    fun _ hx => ptAT_mapsTo i side hx t
  have hJ := fun {g : BoxPoint → ℝ} (hg : ContinuousOn g (boxSet P E side)) => hg.comp hz hmap
  have ha : ContDiffOn ℝ 4 (full (sideA P side)) (boxSet P E side) := by
    cases side <;> first | exact i.hAm4 | exact i.hAp4
  have hf : ContDiffOn ℝ 3 (full (sideF P side)) (boxSet P E side) := by
    cases side <;> first | exact i.hfm3 | exact i.hfp3
  unfold HmReg
  apply ContinuousOn.add _ ((hJ hf.continuousOn).sub continuousOn_const)
  apply ContinuousOn.add _ (((hJ ha.continuousOn).sub continuousOn_const).mul continuousOn_const)
  apply ContinuousOn.mul _ hψ
  apply ContinuousOn.sub _ continuousOn_const
  apply ContinuousOn.add _ (hJ (jetEBox_contDiffOn i side).continuousOn)
  apply ContinuousOn.add _ ((hJ (jetXBox_contDiffOn i side).continuousOn).mul continuousOn_id)
  exact (hJ (jetUBox_contDiffOn i side).continuousOn).mul
    ((continuousOn_id.mul continuousOn_const).add continuousOn_const)
theorem HmReg_meas_time_jets (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {corr : ℝ → ℝ} (hcor : ContDiff ℝ 2 corr) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ layerDomain side) (t : ℝ) :
    let G := HmReg P φm φp p₀ E side corr
    AEStronglyMeasurable (fun x => G x t) (volume.restrict S) ∧
    AEStronglyMeasurable (fun x => iteratedFDeriv ℝ 1 (G x) t) (volume.restrict S) ∧
    AEStronglyMeasurable (fun x => iteratedFDeriv ℝ 2 (G x) t) (volume.restrict S) := by
  let G := HmReg P φm φp p₀ E side corr
  have h0 : ∀ t, AEStronglyMeasurable (fun x => G x t) (volume.restrict S) := fun s =>
    ((HmReg_continuousOn_xi i side corr s).mono hsub).aestronglyMeasurable hS
  have hcd : ∀ x ∈ S, ContDiff ℝ 2 (G x) := fun _ hx => HmReg_contDiff_two i side (hsub hx) hcor
  have h1 := deriv_slice_meas hS h0 (fun x hx => (hcd x hx).differentiable (by norm_num))
  have h2 := deriv_slice_meas hS h1 (fun x hx => (contDiff_deriv_one (hcd x hx)).differentiable (by norm_num))
  refine ⟨h0 t, ?_, ?_⟩
  · simpa only [iteratedFDeriv_eq_equiv_comp, iteratedDeriv_one, Function.comp_apply] using
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) ℝ).continuous.comp_aestronglyMeasurable (h1 t)
  · simpa only [iteratedFDeriv_eq_equiv_comp, iteratedDeriv_two_eq, Function.comp_apply] using
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).continuous.comp_aestronglyMeasurable (h2 t)
theorem Wfun_split_xi (side : Side) (corr : ℝ → ℝ) (x t : ℝ) :
    let z := ptAT P φm φp p₀ side x t
    Wfun P φm φp p₀ E side corr x t = x * (jetUBox P E side z * slopeT P φm φp side t + jetXBox P E side z)
      + (jetUBox P E side z * corr t + jetEBox P E side z - speedT P t) := by
  dsimp only [Wfun]
  ring
namespace MassBounds
def Bd (S : Set ℝ) (w : ℝ → ℝ) (f : Field) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ t, |f x t| ≤ C * w x
abbrev U (S : Set ℝ) := Bd S (fun _ => 1)
abbrev Lin (S : Set ℝ) := Bd S (fun x => 1 + |x|)
def Tail (S : Set ℝ) (f : Field) : Prop := ∃ k > 0, Bd S (fun x => Real.exp (-k * |x|)) f
variable {S : Set ℝ} {w v : ℝ → ℝ} {f g f' g' : Field}
theorem Bd.congr (h : Bd S w f) (e : ∀ x ∈ S, ∀ t, f x t = g x t) : Bd S w g := by
  obtain ⟨c,hc,b⟩ := h
  exact ⟨c,hc, fun x hx t => e x hx t ▸ b x hx t⟩
theorem Bd.add (h : Bd S w f) (h' : Bd S w g) : Bd S w (fun x t => f x t + g x t) := by
  obtain ⟨c,hc,b⟩ := h; obtain ⟨d,hd,a⟩ := h'
  refine ⟨c+d, add_nonneg hc hd, fun x hx t => ?_⟩
  simpa [add_mul] using (abs_add_le (f x t) (g x t)).trans (add_le_add (b x hx t) (a x hx t))
theorem Bd.neg (h : Bd S w f) : Bd S w (fun x t => -f x t) := by
  simpa [Bd] using h
theorem Bd.mul (h : Bd S w f) (h' : Bd S v g) : Bd S (fun x => w x * v x) (fun x t => f x t * g x t) := by
  obtain ⟨c,hc,b⟩ := h; obtain ⟨d,hd,a⟩ := h'
  refine ⟨c*d, mul_nonneg hc hd, fun x hx t => ?_⟩
  rw [abs_mul]; calc
    _ ≤ c * w x * (d * v x) := mul_le_mul (b x hx t) (a x hx t) (abs_nonneg _) ((abs_nonneg _).trans (b x hx t))
    _ = _ := by ring
theorem Bd.weak (h : Bd S w f) (hv : ∀ x, w x ≤ v x) : Bd S v f := by
  obtain ⟨c,hc,b⟩ := h
  exact ⟨c,hc,fun x hx t => (b x hx t).trans (mul_le_mul_of_nonneg_left (hv x) hc)⟩
theorem Bd.umul (h : U S f) (h' : Bd S w g) : Bd S w (fun x t => f x t * g x t) := by
  simpa only [one_mul] using h.mul h'
theorem Bd.mulu (h : Bd S w f) (h' : U S g) : Bd S w (fun x t => f x t * g x t) := by
  simpa only [mul_one] using h.mul h'
theorem Tail.congr (h : Tail S f) (e : ∀ x ∈ S, ∀ t, f x t = g x t) : Tail S g := by
  obtain ⟨k,hk,b⟩ := h; exact ⟨k,hk,b.congr e⟩
theorem Tail.bounded (h : Tail S f) : U S f := by
  obtain ⟨k,hk,b⟩ := h; exact b.weak (exp_neg_abs_le_one hk)
theorem Tail.rate {k l : ℝ} (h : Bd S (fun x => Real.exp (-k * |x|)) f) (hl : l ≤ k) :
    Bd S (fun x => Real.exp (-l * |x|)) f := by
  exact h.weak fun x => Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (abs_nonneg x)])
theorem Tail.add (h : Tail S f) (h' : Tail S g) : Tail S (fun x t => f x t + g x t) := by
  obtain ⟨k,hk,b⟩ := h; obtain ⟨l,hl,a⟩ := h'
  exact ⟨min k l,lt_min hk hl,(Tail.rate b (min_le_left k l)).add (Tail.rate a (min_le_right k l))⟩
theorem Tail.mul_lin (h : Lin S f) (h' : Tail S g) : Tail S (fun x t => f x t * g x t) := by
  obtain ⟨k,hk,b⟩ := h'; obtain ⟨c,hc,b'⟩ := h.mul b
  obtain ⟨d,hd,hdx⟩ := pow_mul_exp_abs_le hk 1
  refine ⟨k/2,half_pos hk,c*d,mul_nonneg hc hd.le, fun x hx t => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (hdx x) hc
  rw [pow_one] at hh
  simpa only [mul_assoc] using (b' x hx t).trans hh
structure Close (S : Set ℝ) (f g : Field) : Prop where
  left : U S f
  right : U S g
  diff : Tail S (fun x t => f x t - g x t)
theorem Close.add (a : Close S f g) (b : Close S f' g') :
    Close S (fun x t => f x t + f' x t) (fun x t => g x t + g' x t) :=
  ⟨a.left.add b.left,a.right.add b.right,(a.diff.add b.diff).congr (by intros; ring)⟩
theorem Close.mul (a : Close S f g) (b : Close S f' g') :
    Close S (fun x t => f x t * f' x t) (fun x t => g x t * g' x t) := by
  obtain ⟨k,hk,h⟩ := a.diff; obtain ⟨l,hl,j⟩ := b.diff
  have h1 : Tail S (fun x t => (f x t - g x t) * f' x t) := ⟨_,hk,h.mulu b.left⟩
  have h2 : Tail S (fun x t => g x t * (f' x t - g' x t)) := ⟨_,hl,a.right.umul j⟩
  exact ⟨a.left.umul b.left,a.right.umul b.right,(h1.add h2).congr (by intros; ring)⟩
open DiplomPhysical.Pullback.SideJets
abbrev Strip (P : EquationData) := Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)
structure SP (P : EquationData) (n : ℕ) (j : ℝ × ℝ → ℝ) : Prop where
  cd : ContDiffOn ℝ n j (Strip P)
  per : ∀ z ∈ Strip P, j (z + (0, P.T)) = j z
variable {j : ℝ × ℝ → ℝ} {n : ℕ}
theorem SP.dir (i : SecondBarrierInputsSimple P φm φp p₀ E) (h : SP P (n+1) j) (v : ℝ × ℝ) :
    SP P n (dirK P j v) := by
  constructor
  · exact (h.cd.fderivWithin (uniqueDiffOn_strip i) (by norm_cast)).clm_apply contDiffOn_const
  · exact direction_shift (D := Strip P) (by intro z; simp [Strip]) h.per v
theorem SP.bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (h : SP P n j) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ Icc P.stateLo P.stateHi, ∀ t, |j (s,t)| ≤ B := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := P.T))).exists_bound_of_continuousOn
    (mono_strip h.cd.continuousOn)
  refine ⟨max M 0,le_max_right _ _,fun s hs t => ?_⟩
  have hp : Function.Periodic (fun t => j (s,t)) P.T := fun t => by
    simpa using h.per (s,t) ⟨hs,mem_univ _⟩
  rw [periodic_reduce hp t]
  exact (hM _ ⟨hs,periodic_offset_mem i.h.geometry.period_pos t⟩).trans (le_max_left _ _)
theorem SP.lipschitz (i : SecondBarrierInputsSimple P φm φp p₀ E) (h : SP P (n+1) j) :
    ∃ B, 0 ≤ B ∧ ∀ u ∈ Icc P.stateLo P.stateHi, ∀ e ∈ Icc P.stateLo P.stateHi, ∀ t,
      |j (u,t) - j (e,t)| ≤ B * |u-e| := by
  obtain ⟨B,hB,hb⟩ := (h.dir i (1,0)).bound i
  refine ⟨B,hB,fun u hu e he t => ?_⟩
  apply (convex_Icc P.stateLo P.stateHi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => j (s,t)) (f' := fun s => dirK P j (1,0) (s,t)) _ (fun s hs => hb s hs t) he hu
  intro s hs
  have hd := (h.cd.differentiableOn (by simp)
    (s,t) ⟨hs,mem_univ _⟩).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun s : ℝ => (s,t)) (1,0) (Icc P.stateLo P.stateHi) s :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).hasDerivWithinAt
  exact hd.comp_hasDerivWithinAt (f := fun s : ℝ => (s,t)) s hc (fun _ hz => ⟨hz,mem_univ _⟩)
theorem SP.of_le (h : SP P n j) {m : ℕ} (hm : m ≤ n) : SP P m j :=
  ⟨h.cd.of_le (by exact_mod_cast hm),h.per⟩
theorem closed_chain {w : ℝ → ℝ} (hw : ∀ t, w t ∈ Icc P.stateLo P.stateHi)
    (hj : ContDiffOn ℝ 1 j (Strip P)) {a t : ℝ} (hd : HasDerivAt w a t) :
    HasDerivAt (fun s => j (w s,s)) (dirK P j (1,0) (w t,t) * a + dirK P j (0,1) (w t,t)) t := by
  have h := (hj.differentiableOn one_ne_zero (w t,t) ⟨hw t,mem_univ _⟩).hasFDerivWithinAt
  have hc : HasDerivAt (fun s => (w s,s)) (a,1) t := hd.prodMk (hasDerivAt_id t)
  have hh := h.comp_hasDerivAt (f := fun s => (w s,s)) t hc (Eventually.of_forall (fun s => (show (w s,s) ∈ Strip P from ⟨hw s,mem_univ _⟩)))
  have e : (a,(1:ℝ)) = a • ((1:ℝ),(0:ℝ)) + ((0:ℝ),1) := by ext <;> simp
  rw [e,map_add,map_smul] at hh
  rw [mul_comm (dirK P j (1,0) (w t,t)) a]
  exact hh
structure J (S : Set ℝ) where
  v : Field
  d : Field
  e : Field
  hd : ∀ x ∈ S, ∀ t, HasDerivAt (v x) (d x t) t
  he : ∀ x ∈ S, ∀ t, HasDerivAt (d x) (e x t) t
noncomputable def J.ofCD (f : Field) (h : ∀ x ∈ S, ContDiff ℝ 2 (f x)) : J S :=
  ⟨f,fun x => deriv (f x),fun x => deriv (deriv (f x)),
   fun x hx t => ((h x hx).differentiable (by norm_num) t).hasDerivAt,
   fun x hx t => ((contDiff_deriv_one (h x hx)).differentiable (by norm_num) t).hasDerivAt⟩
def J.add (a b : J S) : J S :=
  ⟨fun x t => a.v x t + b.v x t, fun x t => a.d x t + b.d x t, fun x t => a.e x t + b.e x t,
   fun x h t => (a.hd x h t).add (b.hd x h t),fun x h t => (a.he x h t).add (b.he x h t)⟩
noncomputable def J.mul (a b : J S) : J S :=
  ⟨fun x t => a.v x t * b.v x t, fun x t => a.d x t * b.v x t + a.v x t * b.d x t,
   fun x t => (a.e x t * b.v x t + a.d x t * b.d x t) + (a.d x t * b.d x t + a.v x t * b.e x t),
   fun x h t => (a.hd x h t).mul (b.hd x h t),fun x h t => ((a.he x h t).mul (b.hd x h t)).add ((a.hd x h t).mul (b.he x h t))⟩
def J.neg (a : J S) : J S :=
  ⟨fun x t => -a.v x t, fun x t => -a.d x t,fun x t => -a.e x t,
   fun x h t => (a.hd x h t).neg, fun x h t => (a.he x h t).neg⟩
structure Jets {S : Set ℝ} (Pred : Field → Prop) (a : J S) : Prop where
  v : Pred a.v
  d : Pred a.d
  e : Pred a.e
variable {A B C : Field → Prop} {a b : J S}
theorem Jets.add (h : Jets A a) (k : Jets A b)
    (ha : ∀ {f g}, A f → A g → A (fun x t => f x t + g x t)) : Jets A (a.add b) :=
  ⟨ha h.v k.v, ha h.d k.d, ha h.e k.e⟩
theorem Jets.mul (h : Jets A a) (k : Jets B b)
    (hm : ∀ {f g}, A f → B g → C (fun x t => f x t * g x t))
    (ha : ∀ {f g}, C f → C g → C (fun x t => f x t + g x t)) : Jets C (a.mul b) :=
  ⟨hm h.v k.v,ha (hm h.d k.v) (hm h.v k.d),ha (ha (hm h.e k.v) (hm h.d k.d)) (ha (hm h.d k.d) (hm h.v k.e))⟩
theorem Jets.mono (h : Jets A a) (m : ∀ {f}, A f → B f) : Jets B a := ⟨m h.v,m h.d,m h.e⟩
noncomputable def ev (j : ℝ × ℝ → ℝ) (w : Field) : Field := fun x t => j (w x t,t)
noncomputable abbrev ju (P : EquationData) (j : ℝ × ℝ → ℝ) := dirK P j (1,0)
noncomputable abbrev jt (P : EquationData) (j : ℝ × ℝ → ℝ) := dirK P j (0,1)
noncomputable def J.comp (i : SecondBarrierInputsSimple P φm φp p₀ E) (j : ℝ × ℝ → ℝ)
    (h : SP P 2 j) (a : J S) (hw : ∀ x ∈ S, ∀ t, a.v x t ∈ Icc P.stateLo P.stateHi) : J S where
  v := ev j a.v
  d := fun x t => ev (ju P j) a.v x t * a.d x t + ev (jt P j) a.v x t
  e := fun x t => ((ev (ju P (ju P j)) a.v x t * a.d x t + ev (jt P (ju P j)) a.v x t) * a.d x t +
        ev (ju P j) a.v x t * a.e x t) + (ev (ju P (jt P j)) a.v x t * a.d x t + ev (jt P (jt P j)) a.v x t)
  hd x hx t := closed_chain (hw x hx) (h.cd.of_le (by norm_num)) (a.hd x hx t)
  he x hx t := ((closed_chain (hw x hx) ((h.dir i (1,0)).cd) (a.hd x hx t)).mul (a.he x hx t)).add
    (closed_chain (hw x hx) ((h.dir i (0,1)).cd) (a.hd x hx t))
theorem SP.ub (i : SecondBarrierInputsSimple P φm φp p₀ E) (h : SP P n j) {f : Field}
    (hw : ∀ x ∈ S, ∀ t, f x t ∈ Icc P.stateLo P.stateHi) : U S (ev j f) := by
  obtain ⟨B,hB,b⟩ := h.bound i; exact ⟨B,hB,fun x hx t => by simpa [ev] using b _ (hw x hx t) t⟩
theorem SP.close (i : SecondBarrierInputsSimple P φm φp p₀ E) (h : SP P (n+1) j)
    (hf : ∀ x ∈ S, ∀ t, f x t ∈ Icc P.stateLo P.stateHi) (hg : ∀ x ∈ S, ∀ t, g x t ∈ Icc P.stateLo P.stateHi)
    (hd : Tail S (fun x t => f x t - g x t)) : Close S (ev j f) (ev j g) := by
  refine ⟨h.ub i hf,h.ub i hg,?_⟩
  obtain ⟨k,hk,c,hc,bc⟩ := hd; obtain ⟨M,hM,hL⟩ := h.lipschitz i
  refine ⟨k,hk,M*c,mul_nonneg hM hc,fun x hx t => ?_⟩
  simpa only [ev,mul_assoc] using (hL _ (hf x hx t) _ (hg x hx t) t).trans (mul_le_mul_of_nonneg_left (bc x hx t) hM)
theorem comp_ub (i : SecondBarrierInputsSimple P φm φp p₀ E) (h : SP P 2 j)
    (hw : ∀ x ∈ S, ∀ t, a.v x t ∈ Icc P.stateLo P.stateHi) (ha : Jets (U S) a) :
    Jets (U S) (J.comp i j h a hw) := by
  let hu := h.dir i (1,0); let ht := h.dir i (0,1)
  have bu := hu.ub i hw; have bt := ht.ub i hw
  refine ⟨h.ub i hw,(bu.umul ha.d).add bt,?_⟩
  have cu := (((hu.dir i (1,0)).ub i hw).umul ha.d).add ((hu.dir i (0,1)).ub i hw)
  have ct := (((ht.dir i (1,0)).ub i hw).umul ha.d).add ((ht.dir i (0,1)).ub i hw)
  exact ((cu.umul ha.d).add (bu.umul ha.e)).add ct
structure CJ (a b : J S) : Prop where
  v : Close S a.v b.v
  d : Close S a.d b.d
  e : Close S a.e b.e
theorem comp_close (i : SecondBarrierInputsSimple P φm φp p₀ E) (h : SP P 3 j)
    (hw : ∀ x ∈ S, ∀ t, a.v x t ∈ Icc P.stateLo P.stateHi)
    (hz : ∀ x ∈ S, ∀ t, b.v x t ∈ Icc P.stateLo P.stateHi) (hc : CJ a b) :
    CJ (J.comp i j (h.of_le (by decide)) a hw) (J.comp i j (h.of_le (by decide)) b hz) := by
  let hu := h.dir i (1,0); let ht := h.dir i (0,1)
  have bu := hu.close i hw hz hc.v.diff; have bt := ht.close i hw hz hc.v.diff
  have uu := (hu.dir i (1,0)).close i hw hz hc.v.diff; have ut := (hu.dir i (0,1)).close i hw hz hc.v.diff
  have tu := (ht.dir i (1,0)).close i hw hz hc.v.diff; have tt := (ht.dir i (0,1)).close i hw hz hc.v.diff
  have cu := (uu.mul hc.d).add ut
  exact ⟨h.close i hw hz hc.v.diff,(bu.mul hc.d).add bt,
    ((cu.mul hc.d).add (bu.mul hc.e)).add ((tu.mul hc.d).add tt)⟩
theorem pert_close (h : U S f) (k : Tail S g) : Close S (fun x t => f x t + g x t) f :=
  ⟨h.add k.bounded,h,k.congr (by intros; ring)⟩
theorem timeOnly (f : ℝ → ℝ) (h : ContDiff ℝ 2 f)
    (hb : ∀ n : ℕ, n ≤ 2 → ∃ C, 0 ≤ C ∧ ∀ t, |iteratedDeriv n f t| ≤ C) :
    Jets (U S) (J.ofCD (S := S) (fun _ => f) (fun _ _ => h)) := by
  have H (n : ℕ) (hn : n ≤ 2) : U S (fun _ t => iteratedDeriv n f t) := by
    obtain ⟨C,hC,b⟩ := hb n hn; exact ⟨C,hC,fun _ _ t => by simpa using b t⟩
  refine ⟨?_,?_,?_⟩
  · simpa only [iteratedDeriv_zero,J.ofCD] using H 0 (by decide)
  · simpa only [iteratedDeriv_one,J.ofCD] using H 1 (by decide)
  · simpa only [iteratedDeriv_two_eq,J.ofCD] using H 2 (by decide)
theorem layer_jets (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    Jets (Tail (layerDomain side)) (J.ofCD (qT P φm φp p₀ side) (fun _ hx => qT_contDiff_two i side hx)) ∧
    Jets (Tail (layerDomain side)) (J.ofCD (psiT P φm φp p₀ side) (fun _ hx => psiT_contDiff_two i side hx)) := by
  obtain ⟨q,q',_,_,hq,hq',hgap,_,_,_,_⟩ := exists_layer_tail_data i
  obtain ⟨C,k,hC,hk,h0⟩ := exists_Q0cand_tail i hq hq' hgap
  obtain ⟨B,l,hB,hl,hp⟩ := exists_Q0cand_deriv_tail i hq hq' hgap
  have hz t : |p₀ t-p₀ t| < min (q/2) (q'/2) := by simp [hq,hq']
  constructor
  · refine ⟨⟨k,hk,C,hC.le,fun x hx t => h0 side t x _ hx (hz t)⟩,?_,?_⟩
    · obtain ⟨c,m,hc,hm,H⟩ := exists_QcandField_t_tail i
      exact ⟨m,hm,c,hc.le,fun x hx t => H side x t hx⟩
    · obtain ⟨c,m,hc,hm,H⟩ := exists_QcandField_tt_tail i
      refine ⟨m,hm,c,hc.le,fun x hx t => ?_⟩
      simpa only [V2fun_eq_iterated i side hx, J.ofCD,qT] using H side x t hx
  · refine ⟨⟨l,hl,B,hB.le,fun x hx t => ?_⟩,?_,?_⟩
    · change |derivWithin _ _ x| ≤ _
      rw [derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff side hx) (Q0slice_xi_hasDerivAt i side hx (i.tr.in_interval t))]
      exact hp side t x _ hx (hz t)
    · obtain ⟨c,m,hc,hm,H⟩ := exists_familyXi_Q0cand_t_tail i
      exact ⟨m,hm,c,hc.le,fun x hx t => H side x t hx⟩
    · obtain ⟨c,m,hc,hm,H⟩ := exists_familyXi_Q0cand_tt_tail i
      exact ⟨m,hm,c,hc.le,fun x hx t => H side x t hx⟩
noncomputable def axisField (P : EquationData) (E : ℝ) (side : Side) (v : BoxPoint) : Coeff :=
  fun u x t e => boxJet P E side ((u,x,t),e) v
theorem axis_sp (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (v : BoxPoint) :
    SP P 2 (Function.uncurry (phiA P (axisField P E side v))) := by
  let A := axisField P E side v
  have hcd : ContDiffOn ℝ 3 (full A) (boxSet P E side) :=
    (boxJet_contDiffOn i side).clm_apply contDiffOn_const
  have hpA := sideA_periodicData i side
  have hp : PeriodicData A P.stateLo P.stateHi E P.T (sideDomain P side) := by
    intro z hz
    have p : ∀ z ∈ boxSet P E side, full (sideA P side) (z + ((0,0,P.T),0)) = full (sideA P side) z := by
      intro y hy; simpa [full] using hpA y hy
    have hh := direction_box_periodic (sideDomain_shift (x0_periodic i) side) p v z hz
    have et : z + ((0,0,P.T),0) = ((z.1.1,z.1.2.1,z.1.2.2 + P.T),z.2) := by ext <;> simp
    rw [et] at hh
    exact hh
  exact ⟨(phiA_contDiffOn i side hcd).of_le (by norm_num), fun z hz => by
    simpa [Function.uncurry] using phiA_periodic i side hp hz.1 z.2⟩
def J.coord (S : Set ℝ) : J S := ⟨fun x _ => x,fun _ _ => 0,fun _ _ => 0,
  fun x _ t => hasDerivAt_const t x,fun _ _ t => hasDerivAt_const t 0⟩
theorem coord_lin : Jets (Lin S) (J.coord S) := by
  have z : Lin S (fun _ _ => 0) := ⟨0,le_rfl,by simp⟩
  exact ⟨⟨1,zero_le_one, fun x _ _ => by simp [J.coord]⟩,z,z⟩
theorem jet_realize {a : J S} {G : Field} {pred : Field → Prop} (h : Jets pred a)
    (hcong : ∀ {f g : Field}, pred f → (∀ x ∈ S, ∀ t, f x t = g x t) → pred g)
    (hv : ∀ x ∈ S, ∀ t, a.v x t = G x t) : pred G ∧ pred (fun x => deriv (G x)) ∧ pred (fun x => deriv (deriv (G x))) := by
  have h0 x (hx : x ∈ S) : a.v x = G x := funext (hv x hx)
  have h1 x (hx : x ∈ S) : a.d x = deriv (G x) := by
    rw [← h0 x hx]; exact funext fun t => (a.hd x hx t).deriv.symm
  exact ⟨hcong h.v hv,hcong h.d (fun x hx => congrFun (h1 x hx)),hcong h.e fun x hx t => by
    rw [← h1 x hx]; exact (a.he x hx t).deriv.symm⟩
theorem source_jets (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (corr : ℝ → ℝ)
    (hc : ContDiff ℝ 2 corr) (hb : ∀ n : ℕ, n ≤ 2 → ∃ C, 0 ≤ C ∧ ∀ t, |iteratedDeriv n corr t| ≤ C) :
    let S := layerDomain side
    let W := Wfun P φm φp p₀ E side corr
    let D : Field := fun x t => Kreg P φm φp side (uT P φm φp p₀ side x t) t - Kreg P φm φp side (outerT P φm φp side t) t
    let H := HmReg P φm φp p₀ E side corr
    (Lin S W ∧ Lin S (fun x => deriv (W x)) ∧ Lin S (fun x => deriv (deriv (W x)))) ∧
    (Tail S D ∧ Tail S (fun x => deriv (D x)) ∧ Tail S (fun x => deriv (deriv (D x)))) ∧
    (Tail S H ∧ Tail S (fun x => deriv (H x)) ∧ Tail S (fun x => deriv (deriv (H x)))) := by
  let S := layerDomain side
  let o := outerT P φm φp side
  let e : J S := J.ofCD (fun _ => o) (fun _ _ => (outerT_contDiff i side).of_le (by norm_num))
  let q : J S := J.ofCD (qT P φm φp p₀ side) (fun _ hx => qT_contDiff_two i side hx)
  let ψ : J S := J.ofCD (psiT P φm φp p₀ side) (fun _ hx => psiT_contDiff_two i side hx)
  let u := e.add q
  have hE : Jets (U S) e := timeOnly o _ (outerT_deriv_bound i side)
  have ⟨hq,hψ⟩ := layer_jets i side
  have hU : Jets (U S) u := hE.add (hq.mono Tail.bounded) Bd.add
  have hC : CJ u e := ⟨pert_close hE.v hq.v, pert_close hE.d hq.d, pert_close hE.e hq.e⟩
  have me : ∀ x ∈ S, ∀ t, e.v x t ∈ Icc P.stateLo P.stateHi := fun _ _ t => outerT_mem i side t
  have mu : ∀ x ∈ S, ∀ t, u.v x t ∈ Icc P.stateLo P.stateHi := fun _ hx t =>
    Ioo_subset_Icc_self (Q0cand_amp_mem i (i.tr.in_interval t).1 (i.tr.in_interval t).2 hx)
  let K := Kfun P φm φp side
  have hK : SP P 3 K := ⟨Kreg_contDiffOn i side, fun z hz => by simpa [K,Kfun,Function.uncurry] using Kreg_periodic i side hz.1 z.2⟩
  have H := comp_close i hK mu me hC
  let d := (J.comp i K (hK.of_le (by decide)) u mu).add (J.comp i K (hK.of_le (by decide)) e me).neg
  have hD : Jets (Tail S) d := ⟨H.v.diff.congr (by intros; simp [d,J.add,J.neg,sub_eq_add_neg]),
    H.d.diff.congr (by intros; simp [d,J.add,J.neg,sub_eq_add_neg]),H.e.diff.congr (by intros; simp [d,J.add,J.neg,sub_eq_add_neg])⟩
  let axis (v : BoxPoint) := J.comp i _ (axis_sp i side v) u mu
  have ax (v : BoxPoint) : Jets (U S) (axis v) := comp_ub i (axis_sp i side v) mu hU
  let sl : J S := J.ofCD (fun _ => slopeT P φm φp side) (fun _ _ => slopeT_contDiff_two i side)
  let co : J S := J.ofCD (fun _ => corr) (fun _ _ => hc)
  let sp : J S := J.ofCD (fun _ => speedT P) (fun _ _ => speedT_contDiff_two i)
  have hs : Jets (U S) sl := timeOnly _ _ (slopeT_deriv_bound i side)
  have hco : Jets (U S) co := timeOnly _ _ hb
  have hsp : Jets (U S) sp := timeOnly _ _ (speedT_deriv_bound i)
  have ul {f : Field} (h : U S f) : Lin S f := h.weak fun x => by linarith [abs_nonneg x]
  let X := J.coord S
  let s1 := (axis ((1,0,0),0)).mul ((X.mul sl).add co)
  let W := ((s1.add ((axis ((0,1,0),0)).mul X)).add (axis ((0,0,0),1))).add sp.neg
  have hw : Jets (Lin S) W := by
    have xl : Jets (Lin S) X := coord_lin
    have l := (xl.mul hs Bd.mulu Bd.add).add (hco.mono ul) Bd.add
    have ns : Jets (U S) sp.neg := ⟨hsp.v.neg,hsp.d.neg,hsp.e.neg⟩
    have h1 : Jets (Lin S) s1 := (ax _).mul l Bd.umul Bd.add
    have h2 := h1.add ((ax ((0,1,0),0)).mul xl Bd.umul Bd.add) Bd.add
    exact (h2.add ((ax _).mono ul) Bd.add).add (ns.mono ul) Bd.add
  have wEq x t : W.v x t = Wfun P φm φp p₀ E side corr x t := rfl
  have dEq x t : d.v x t = Kreg P φm φp side (uT P φm φp p₀ side x t) t - Kreg P φm φp side (outerT P φm φp side t) t := rfl
  refine ⟨jet_realize hw Bd.congr (fun x _ => wEq x),jet_realize hD Tail.congr (fun x _ => dEq x),?_⟩
  apply jet_realize ((hw.mul hψ Tail.mul_lin Tail.add).add hD Tail.add) Tail.congr
  exact fun x _ t => (HmReg_split i side corr x t).symm
end MassBounds
private structure MassData (H : Field) (S : Set ℝ) where
  k : ℝ
  C : ℕ → ℝ
  hk : 0 < k
  m0 : ∀ t, AEStronglyMeasurable (fun x => H x t) (volume.restrict S)
  m1 : ∀ t, AEStronglyMeasurable (fun x => iteratedFDeriv ℝ 1 (H x) t) (volume.restrict S)
  m2 : ∀ t, AEStronglyMeasurable (fun x => iteratedFDeriv ℝ 2 (H x) t) (volume.restrict S)
  b0 : ∀ x ∈ S, ∀ t, |H x t| ≤ C 0 * Real.exp (-k * |x|)
  cd : ∀ x ∈ S, ∀ t, ContDiffAt ℝ 2 (H x) t
  b1 : ∀ x ∈ S, ∀ t, |deriv (H x) t| ≤ C 1 * Real.exp (-k * |x|)
  b2 : ∀ x ∈ S, ∀ t, |deriv (deriv (H x)) t| ≤ C 2 * Real.exp (-k * |x|)
private theorem massData_exists (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (corr : ℝ → ℝ)
    (hc : ContDiff ℝ 2 corr) (hb : ∀ n : ℕ, n ≤ 2 → ∃ C, 0 ≤ C ∧ ∀ t, |iteratedDeriv n corr t| ≤ C)
    {S : Set ℝ} (hS : MeasurableSet S) (hs : S ⊆ layerDomain side) :
    Nonempty (MassData (HmReg P φm φp p₀ E side corr) S) := by
  obtain ⟨_,_,⟨a,ha,h0⟩,⟨b,hb,h1⟩,c,hc',h2⟩ := MassBounds.source_jets i side corr hc hb
  let k := min a (min b c)
  obtain ⟨C0,_,b0⟩ := MassBounds.Tail.rate h0 (min_le_left a (min b c))
  obtain ⟨C1,_,b1⟩ := MassBounds.Tail.rate h1 ((min_le_right a (min b c)).trans (min_le_left _ _))
  obtain ⟨C2,_,b2⟩ := MassBounds.Tail.rate h2 ((min_le_right a (min b c)).trans (min_le_right _ _))
  let C : ℕ → ℝ := fun n => if n = 0 then C0 else if n = 1 then C1 else C2
  have m := HmReg_meas_time_jets i side hc hS hs
  exact ⟨⟨k,C,lt_min ha (lt_min hb hc'),fun t => (m t).1,fun t => (m t).2.1,fun t => (m t).2.2,
    fun x hx => b0 x (hs hx),fun _ hx _ => (HmReg_contDiff_two i side (hs hx) hc).contDiffAt,
    fun x hx => b1 x (hs hx),fun x hx => b2 x (hs hx)⟩⟩
private theorem massData_m (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) : Nonempty (MassData (HmReg P φm φp p₀ E .minus (Vm P E φm)) (Iio 0)) :=
  massData_exists i .minus _ (Vm_contDiff_two i) (Vm_deriv_bound i q) measurableSet_Iio (show Iio (0:ℝ) ⊆ Iic 0 from Iio_subset_Iic_self)
private theorem massData_p (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field}
    (q : Fixed P φm φp p₀ Qm Qp) : Nonempty (MassData (HmReg P φm φp p₀ E .plus (Vp P E φp)) (Ioi 0)) :=
  massData_exists i .plus _ (Vp_contDiff_two i) (Vp_deriv_bound i q) measurableSet_Ioi (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
theorem massM_c2 (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field} (q : Fixed P φm φp p₀ Qm Qp) :
    ContDiff ℝ 2 (fun t => massM (Hm P E φm Qm) t) := by
  obtain ⟨m⟩ := massData_m i q
  exact massM_c2_of_reg i q m.hk m.m0 m.m1 m.m2 m.b0 m.cd m.b1 m.b2
theorem massP_c2 (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field} (q : Fixed P φm φp p₀ Qm Qp) :
    ContDiff ℝ 2 (fun t => massP (Hp P E φp Qp) t) := by
  obtain ⟨p⟩ := massData_p i q
  exact massP_c2_of_reg i q p.hk p.m0 p.m1 p.m2 p.b0 p.cd p.b1 p.b2
theorem p1_c2 (i : SecondBarrierInputsSimple P φm φp p₀ E) {Qm Qp : Field} (q : Fixed P φm φp p₀ Qm Qp) :
    ContDiff ℝ 2 (p1 P φm φp Qm Qp E) := by
  obtain ⟨m⟩ := massData_m i q; obtain ⟨p⟩ := massData_p i q
  exact p1_c2_of_reg i q m.hk p.hk m.m0 m.m1 m.m2 m.b0 m.cd m.b1 m.b2 p.m0 p.m1 p.m2 p.b0 p.cd p.b1 p.b2
end Rev128SecondOrderBarrier
