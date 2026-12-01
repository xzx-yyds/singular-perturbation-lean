import SingularPerturbation.SecondOrder.Rev128SecQ1FreeJets

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20
namespace FreeQ1
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
local notation "qq" => (Q1cand P φm φp T.q T.q' E s)
local notation "bo" => (b P φm φp s)
local notation "G" => (fluxX (F P φm φp E s))
local notation "Y" => (responseX bo G (fun t => -corr P φm φp E s t))
local notation "L" => (fun z : X => bo z * Y z + G z)
include i
private theorem Lcd : Germ T 2 L := fun z hz => (((b_cd T i s hz.1 hz.2).of_le (m := 2) (by norm_num)).mul (Y_cd T i s hz.1 hz.2)).add (flux_cd T i s hz.1 hz.2)
private theorem Ldec : Decay T L := ((value_decay T i s).um (coef_bounds T i s .time .time).1).add (flux_tails T i s .time .time).1
private theorem Lpdec (a : Par) : Decay T (jpar a L) := by
  have b0 : Germ T 2 bo := fun _ h => (b_cd T i s h.1 h.2).of_le (by norm_num)
  have y0 : Germ T 2 Y := fun _ h => Y_cd T i s h.1 h.2
  have g0 : Germ T 2 G := fun _ h => flux_cd T i s h.1 h.2
  exact ((((value_decay T i s).um (coef_bounds T i s a a).2.1).add ((first_decay T i s a).um (coef_bounds T i s a a).1)).add (flux_tails T i s a a).2.1).congr (fun _ hz => (Germ.prodDir a b0 y0 g0 hz).symm)
private theorem sx0 (z : X) (hz : z ∈ ODom T) : reflF s (sx s qq 0) z = Y z := by
  simpa only [reflF,reflX,sx,iteratedDerivWithin_zero] using actual_response T i s hz.1 hz.2
private theorem sx1 (z : X) (hz : z ∈ ODom T) : reflF s (sx s qq 1) z = orient s 1 * L z := by
  have dx := (Y_volterra T i s).dx T (fun _ hv => (Lcd T i s).slice T hv) hz.1 hz.2
  have eq (u : ℝ) (hu : u ∈ layerDomain s) : qq u z.2.1 z.2.2 = Y (orient s u,z.2) := by
    have h := actual_response T i s (orient_nn s hu) hz.2; rwa [orient_twice] at h
  have hx := orient_mem s (x := z.1) hz.1
  simp only [reflF,reflX,sx,iteratedDerivWithin_one]
  cases s with
  | plus => exact (dx.congr eq (eq _ hx)).derivWithin (layerDomain_uniqueDiff .plus hx) |>.trans (one_mul _).symm
  | minus =>
    have H := hasDerivWithinAt_neg_comp_neg (a := -z.1) (by rw [neg_neg]; exact dx)
    have HH := (H.congr eq (eq _ hx)).derivWithin (layerDomain_uniqueDiff .minus hx)
    simpa only [layerDomain,orient,neg_one_mul,Prod.mk.eta] using HH
private theorem lift_par {f h : X → ℝ} {c : ℝ} {n : ℕ} (a : Par) (hc : Germ T (n+1) h)
    (e : ∀ z ∈ ODom T, reflF s f z = c*h z) (z : X) (hz : z ∈ ODom T) :
    reflF s (along a f) z = c*jpar a h z := by
  have ev : (fun u => reflF s f (a.line z u)) =ᶠ[𝓝 (a.val z)] fun u => c*h (a.line z u) := (near_out T i a hz).mono fun u hu => e _ hu
  have H := ev.deriv_eq.trans (((hc.along a z hz).const_mul c).deriv)
  cases a <;> exact H
omit i in
private theorem Decay.factor {f h : X → ℝ} {c : ℝ} (d : Decay T h) (e : ∀ z ∈ ODom T, f z = c*h z) : Decay T f :=
  (d.um (show OutBound T (fun _ => c) from ⟨|c|,abs_nonneg _,fun _ _ => le_rfl⟩)).congr (fun z hz => (e z hz).symm)
private theorem second_x : Decay T (reflF s (sx s qq 2)) := by
  let A := reflF s (pack (Rev128SecondOrderBarrier.layerA P φm φp s))
  let AX := reflF s (pack (layerAx P φm φp s))
  have aB : OutBound T A := by
    obtain ⟨B,hB,H⟩ := co_ub T i s (B_sp i s)
    exact ⟨B,hB,fun z hz => (H _ _ _ ⟨orient_mem s hz.1,hz.2⟩).trans_eq (mul_one _)⟩
  have axB : OutBound T AX := by
    obtain ⟨C,hC,H⟩ := exists_coef_deriv_bound i s
    obtain ⟨B,hB,φ⟩ := (phi_first T i s .time).1.ub i
    refine ⟨C*B,mul_nonneg hC hB,fun z hz => ?_⟩
    have h : OK T s (orient s z.1) z.2.1 z.2.2 := ⟨orient_mem s hz.1,hz.2⟩
    exact (abs_mul _ _).le.trans (mul_le_mul (H _ _ (st_mem T i s h)) ((φ _ _ _ h).trans_eq (mul_one _)) (abs_nonneg _) hC)
  let D : Pieces := ⟨fun _ => 0,Q0cand P φm φp,Q1cand P φm φp T.q T.q' E,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ => 0,0,0⟩
  have b0 := ((value_decay T i s).congr (f := Y) (g := reflF s (pack qq)) (fun z hz => (actual_response T i s hz.1 hz.2).symm)).um axB
  have b1 := (Decay.factor T (Ldec T i s) (sx1 T i s)).um aB
  apply ((b1.add b0).add (src_out_decay T i s)).congr
  intro z hz
  have h := Q1cand_equation i T.hq T.hq' T.gap T.phase D (fun _ => rfl) s (orient s z.1) z.2.1 z.2.2 (orient_mem s hz.1) hz.2
  rw [actual_eq T i s ⟨orient_mem s hz.1,hz.2⟩] at h
  change familyXiXi _ qq _ _ _ - A z * familyXi _ qq _ _ _ - AX z * qq _ _ _ = F P φm φp E s z at h
  simp only [sx,iteratedDerivWithin_succ,iteratedDerivWithin_zero,reflF,reflX,pack]; change A z * familyXi _ qq _ _ _ + AX z * qq _ _ _ + F P φm φp E s z = familyXiXi _ qq _ _ _
  linarith only [h]
private theorem per_jet {a b c : ℕ} (habc : a+b+c ≤ 2) : Decay T (reflF s (Nine.jet s qq a b c)) := by
  have Yreg : Germ T 2 Y := fun z hz => Y_cd T i s hz.1 hz.2
  have reduce (a b c : ℕ) (hbc : b+c ≤ 2) (k : ℝ) (h : X → ℝ) (H : Germ T 2 h) (e : ∀ z ∈ ODom T, reflF s (sx s qq a) z = k*h z)
      (b0 : Decay T h) (bt : ∀ θ, Decay T (jpar θ h)) (b2 : b+c = 2 → ∀ θ η, Decay T (jpar η (jpar θ h))) : Decay T (reflF s (Nine.jet s qq a b c)) := by
    have H1 (θ : Par) := lift_par T i s θ H e
    have H2 (θ η : Par) := lift_par T i s η (H.dir θ.vec) (H1 θ)
    have hb : b ≤ 2 := by omega
    have hc : c ≤ 2 := by omega
    interval_cases b <;> interval_cases c <;> try omega
    all_goals first
      | apply Decay.factor T (c := k) b0; intro z hz; simpa only [Nine.jet,familyJet,iteratedDeriv_zero,sx,reflF,reflX] using e z hz
      | apply Decay.factor T (c := k) (bt .time); intro z hz; simpa only [Nine.jet,familyJet,iteratedDeriv_zero,iteratedDeriv_one,sx,along,Par.line,Par.val,reflF,reflX] using H1 .time z hz
      | apply Decay.factor T (c := k) (bt .level); intro z hz; simpa only [Nine.jet,familyJet,iteratedDeriv_zero,iteratedDeriv_one,sx,along,Par.line,Par.val,reflF,reflX] using H1 .level z hz
      | apply Decay.factor T (c := k) (b2 (by decide) .time .time); intro z hz; simpa only [Nine.jet,familyJet,iteratedDeriv_succ,iteratedDeriv_zero,sx,along,Par.line,Par.val,reflF,reflX] using H2 .time .time z hz
      | apply Decay.factor T (c := k) (b2 (by decide) .time .level); intro z hz; simpa only [Nine.jet,familyJet,iteratedDeriv_succ,iteratedDeriv_zero,sx,along,Par.line,Par.val,reflF,reflX] using H2 .time .level z hz
      | apply Decay.factor T (c := k) (b2 (by decide) .level .level); intro z hz; simpa only [Nine.jet,familyJet,iteratedDeriv_succ,iteratedDeriv_zero,sx,along,Par.line,Par.val,reflF,reflX] using H2 .level .level z hz
  have ha : a ≤ 2 := by omega
  interval_cases a
  · exact reduce 0 b c (by omega) 1 _ Yreg (fun z hz => (sx0 T i s z hz).trans (one_mul _).symm) (value_decay T i s) (first_decay T i s) (fun _ => second_decay T i s)
  · exact reduce 1 b c (by omega) (orient s 1) _ (Lcd T i s) (sx1 T i s) (Ldec T i s) (Lpdec T i s) (by omega)
  · obtain rfl : b = 0 := by omega
    obtain rfl : c = 0 := by omega
    exact (second_x T i s).congr (by intro z _; simp [Nine.jet,sx,familyJet,reflF])
private theorem common_side : ∃ C k, 0 ≤ C ∧ 0 < k ∧ ∀ x t p, x ∈ layerDomain s → |p-p₀ t| < T.rad →
    ∀ a b c : ℕ, a+b+c ≤ 2 → |familyJet (layerDomain s) qq a b c x t p| ≤ C*Real.exp (-k*|x|) := by
  classical
  let J := {j : Fin 3 × Fin 3 × Fin 3 // j.1.val+j.2.1.val+j.2.2.val ≤ 2}
  have H (j : J) := per_jet T i s j.property
  choose C k hC hk bd using H
  have nonempty : (univ : Set J).Nonempty := ⟨⟨(0,0,0),by decide⟩,mem_univ _⟩
  obtain ⟨j,_,low⟩ := Set.exists_min_image (univ : Set J) k Set.finite_univ nonempty
  refine ⟨∑ m : J, C m,k j,Finset.sum_nonneg (fun m _ => hC m),hk j,?_⟩
  intro x t p hx hp a b c h
  let m : J := ⟨(⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩),h⟩
  have hn : 0 ≤ orient s x := orient_nn s hx
  have hab : orient s x = |x| := by cases s <;> first | exact (abs_of_nonpos hx).symm | exact (abs_of_nonneg hx).symm
  have e := bd m (orient s x,t,p) ⟨hn,hp⟩
  simp only [reflF,reflX,orient_twice,Nine.jet] at e; rw [hab] at e
  exact (exp_bound_rate (low m (mem_univ _)) (hC m) x e).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun m _ => hC m) (Finset.mem_univ m)) (Real.exp_pos _).le)
end FreeQ1
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem exists_Q1cand_tail_all (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t) (hd : 0 < d)
    (htube : ∀ t p, |p-p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hPhi : ∀ s t p, |p-p₀ t| < r → d ≤ layerPhi P φm φp s 0 t p) :
    ∃ C₁ κ₁ : ℝ, 0 < C₁ ∧ 0 < κ₁ ∧ ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side → |p-p₀ t| < min r (min (q/2) (q'/2)) →
      ∀ a b c : ℕ, a+b+c ≤ 2 → |familyJet (layerDomain side) (Q1cand P φm φp q q' E side) a b c ξ t p| ≤ C₁ * Real.exp (-κ₁ * |ξ|) := by
  let T : Nine.Tube P φm φp p₀ := ⟨q,q',d,r,hq,hq',hd,hgap,htube,hPhi⟩
  obtain ⟨A,l,hA,hl,ha⟩ := FreeQ1.common_side T i .minus
  obtain ⟨B,m,hB,hm,hb⟩ := FreeQ1.common_side T i .plus
  have hCA : A ≤ 1+max A B := by linarith [le_max_left A B]
  have hCB : B ≤ 1+max A B := by linarith [le_max_right A B]
  refine ⟨1+max A B,min l m,by linarith [le_max_left A B],lt_min hl hm,?_⟩
  intro side x t p hx hp a b c h
  cases side with
  | minus => exact (exp_bound_rate (min_le_left l m) hA x (ha x t p hx hp a b c h)).trans (mul_le_mul_of_nonneg_right hCA (Real.exp_pos _).le)
  | plus => exact (exp_bound_rate (min_le_right l m) hB x (hb x t p hx hp a b c h)).trans (mul_le_mul_of_nonneg_right hCB (Real.exp_pos _).le)
end Rev128SecondOrderBarrier
