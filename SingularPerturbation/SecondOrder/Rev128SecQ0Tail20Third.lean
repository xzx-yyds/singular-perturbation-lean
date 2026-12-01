import SingularPerturbation.SecondOrder.Rev128SecQ0Tail20Time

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
local notation "W" => (timeQ P φm φp s 1)
local notation "U" => (timeQ P φm φp s 2)
local notation "U₃" => (timeQ P φm φp s 3)
local notation "R₂" => (Rtwo P φm φp s)
local notation "Ht" => (fun z => A z * W z + Rone P φm φp s z)
local notation "eJ" => (edge P φm φp s)
def PB (T : Tube P φm φp p₀) (s : Side) (n : ℕ) := Bound T s (fun z => (1+|z.1|)^n)
noncomputable def atZero (f : X → ℝ) (z : X) := f (0,z.2)
noncomputable def intX (f : X → ℝ) (z : X) := ∫ y in (0:ℝ)..z.1, f (y,z.2)
namespace PB
variable {T s} {f h : X → ℝ} {n k : ℕ}
include i in
theorem quotient (b : RB T s n f) : PB T s n (fun z => f z / H z) := by
  obtain ⟨C,hC,b⟩ := b
  refine ⟨C,hC,fun x t p ok => ?_⟩; rw [abs_div]; apply (div_le_iff₀ (abs_pos.mpr (show H (x,t,p) ≠ 0 from (phi_pos T i s ok).ne'))).mpr
  simpa only [wt,pack,mul_assoc] using b x t p ok
omit i in
theorem timesPhi (b : PB T s n f) : RB T s n (fun z => H z * f z) := by
  obtain ⟨C,hC,b⟩ := b; refine ⟨C,hC,fun x t p ok => ?_⟩
  rw [abs_mul,mul_comm]; exact (mul_le_mul_of_nonneg_right (b x t p ok) (abs_nonneg _)).trans_eq (by simp only [wt,pack,mul_assoc])
omit i in
theorem lift (b : PB T s n f) (hn : n ≤ k) : PB T s k f := by
  obtain ⟨C,hC,b⟩ := b; exact ⟨C,hC,fun x t p ok => (b x t p ok).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hn) hC)⟩
omit i in
theorem prod (b : PB T s n f) (a : PB T s k h) : PB T s (n+k) (fun z => f z*h z) := by simpa only [PB,pow_add] using b.mul a
omit i in
theorem base (b : PB T s n f) : UB T s (atZero f) := by
  obtain ⟨C,hC,b⟩ := b; exact ⟨C,hC,fun _ t p ok => by simpa only [atZero,abs_zero,add_zero,one_pow] using b 0 t p ⟨layerDomain_zero s,ok.2⟩⟩
omit i in
theorem integral (b : PB T s n f) : PB T s (n+1) (intX f) := by
  obtain ⟨C,hC,b⟩ := b
  refine ⟨C,hC,fun x t p ok => ?_⟩
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := x) (f := fun y => f (y,t,p)) (C := C*(1+|x|)^n) (fun y hy => by
    have hh : y ∈ uIcc 0 x := Ioc_subset_Icc_self hy
    have ha : |y| ≤ |x| := by rcases mem_uIcc.mp hh with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self x,neg_abs_le x]
    exact (b y t p ⟨layerPath_sub s ok.1 hh,ok.2⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right ha 1) _) hC))
  rw [Real.norm_eq_abs,sub_zero] at hI
  exact hI.trans (by dsimp only; rw [pow_succ,← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
end PB
variable {T s} {f g : X → ℝ}
theorem has_zero {θ : Par} (h : Has θ T s f g) : Has θ T s (atZero f) (atZero g) := by
  intro _ t p hp; cases θ <;> exact h 0 t p ⟨layerDomain_zero s,hp.2⟩
theorem atZero_ub (b : UB T s f) : UB T s (atZero f) := by
  obtain ⟨C,hC,b⟩ := b; exact ⟨C,hC,fun _ t p ok => b 0 t p ⟨layerDomain_zero s,ok.2⟩⟩
variable (T s)
include i
omit i in
theorem invD_ub : UB T s (fun z => (atZero H z)⁻¹) := by
  refine ⟨T.d⁻¹,(inv_pos.mpr T.hd).le,fun _ t p ok => ?_⟩
  have b := T.phi0 s t p (ok.2.trans_le (min_le_left _ _))
  simpa only [atZero,pack,abs_inv,abs_of_pos (T.hd.trans_le b),mul_one] using (inv_anti₀ T.hd b)
theorem third_time_bound : RB T s 5 U₃ := by
  obtain ⟨dR,hR,dRb,dRc⟩ := (rtwo_one T i s).deriv
  let rat := fun z : X => R₂ z / H z
  let dRat := fun z : X => dR z / H z - rat z * (Ht z / H z)
  have ratB : PB T s 2 rat := PB.quotient i (rtwo_bound T i s)
  have hHB : PB T s 1 (fun z : X => Ht z / H z) := PB.quotient i (ht_bound T i s)
  have drB : PB T s 3 dRat := ((PB.quotient i dRb).add (ratB.prod hHB).neg).congr (by intros; ring)
  have hcH : Slice T s H := fun t p hp x hx => (phi_ode T i s ⟨hx,hp⟩).continuousWithinAt
  have cHt : Slice T s Ht := ((co_slice T i s (B_sp i s)).mul (time_slice T i s 1 (by decide))).add
    (((delta_slice T i s (B_sp i s)).mul (edge_slice T s 1)).add (delta_slice T i s (prim_sp i ((B_sp i s).dir i (0,1)))))
  have cRat : Slice T s rat := fun t p hp => (rtwo_slice T i s t p hp).div (hcH t p hp) (fun _ hy => (phi_pos T i s ⟨hy,hp⟩).ne')
  have cdRat : Slice T s dRat := fun t p hp =>
    ((dRc t p hp).div (hcH t p hp) (fun _ hy => (phi_pos T i s ⟨hy,hp⟩).ne')).sub ((cRat t p hp).mul ((cHt t p hp).div (hcH t p hp) (fun _ hy => (phi_pos T i s ⟨hy,hp⟩).ne')))
  have hdRat : Has .time T s rat dRat := by
    intro x t p ok; have hn : H (x,t,p) ≠ 0 := (phi_pos T i s ok).ne'
    apply ((hR x t p ok).div (phi_time T i s x t p ok) hn).congr_deriv
    dsimp only [rat,dRat,Par.line,Par.val]; field_simp [hn]
  let c := fun z : X => -(eJ 2 z / atZero H z)
  let dc := fun z : X => -(eJ 3 z * (atZero H z)⁻¹ - (eJ 2 z * (atZero H z)⁻¹) * atZero (fun v => Ht v / H v) z)
  have hdc : Has .time T s c dc := by
    intro x t p ok; have hn : atZero H (x,t,p) ≠ 0 := (phi_pos T i s ⟨layerDomain_zero s,ok.2⟩).ne'
    apply (((edge_has T i s 2 (by decide) x t p ok).div (has_zero (phi_time T i s) x t p ok) hn).neg).congr_deriv
    dsimp only [dc,atZero,Par.line,Par.val]; change -( _ / (H (0,t,p))^2) = _
    have hn' : H (0,t,p) ≠ 0 := hn
    field_simp [hn']
  have inv := invD_ub T s
  have dcb : UB T s dc := (((edge_bound T i s 3 (by decide)).um inv).add ((((edge_bound T i s 2 (by decide)).um inv).um hHB.base).neg)).neg.congr (by intros; dsimp only [dc]; ring)
  have hI : Has .time T s (intX rat) (intX dRat) := by
    intro x t p ok
    let S := {v : ℝ | |p-p₀ v| < T.rad}
    have hS : S ∈ 𝓝 t := (isOpen_lt (continuous_const.sub (contDiff_p0 i).continuous |>.abs) continuous_const).mem_nhds ok.2
    obtain ⟨K,hK,bK⟩ := drB
    apply segment_hasDerivAt hS
    · exact fun v hv => (cRat v p hv).mono (layerPath_sub s ok.1)
    · exact (cdRat t p ok.2).mono (layerPath_sub s ok.1)
    · intro v hv y hy
      have ha : |y| ≤ |x| := by rcases mem_uIcc.mp hy with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self x,neg_abs_le x]
      exact (bK y v p ⟨layerPath_sub s ok.1 hy,hv⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right ha 1) _) hK)
    · exact fun v hv y hy => hdRat y v p ⟨layerPath_sub s ok.1 hy,hv⟩
  have dc0 : PB T s 0 dc := by simpa only [PB,pow_zero] using dcb
  have last := PB.timesPhi ((PB.lift dc0 (by decide : 0 ≤ 4)).add (PB.integral drB))
  have first := PB.timesPhi (PB.prod hHB (PB.quotient i (u_bound T i s)))
  refine ((first.add last).lift (by decide : 4 ≤ 5)).congr ?_
  intro x t p ok
  have hv := u_variation T i s ok
  have hn : H (x,t,p) ≠ 0 := (phi_pos T i s ok).ne'
  have hf : HasDerivAt (fun v => U (x,v,p)) (Ht (x,t,p) * (c (x,t,p)+intX rat (x,t,p)) + H (x,t,p) * (dc (x,t,p)+intX dRat (x,t,p))) t := by
    apply ((phi_time T i s x t p ok).mul ((hdc x t p ok).add (hI x t p ok))).congr_of_eventuallyEq
    filter_upwards [near_line T i s .time ok] with v hv'
    simpa only [Pi.mul_apply,Pi.add_apply,intX,c,atZero,rat,neg_div,edge,Par.line,Par.val] using u_variation T i s (x := x) (t := v) (p := p) hv'
  have eq := hf.unique (timeQ_has T i s 2 (by decide) x t p ok)
  have hv' : U (x,t,p) / H (x,t,p) = c (x,t,p) + intX rat (x,t,p) := by
    apply (div_eq_iff hn).mpr
    simpa only [c,atZero,edge,intX,rat,neg_div,mul_comm] using hv
  rw [← eq,hv']; generalize c (x,t,p) + intX rat (x,t,p) = K
  change H (x,t,p) * (Ht (x,t,p) / H (x,t,p) * K) + _ = Ht (x,t,p)*K + _
  congr 1
  field_simp [hn]
end Rev128SecondOrderBarrier.Tail20
