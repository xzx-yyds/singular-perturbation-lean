import SingularPerturbation.Archive.Equations
import SingularPerturbation.MathlibBridge
import SingularPerturbation.Physical
import SingularPerturbation.Range

open Set Classical MeasureTheory
open scoped Topology intervalIntegral
namespace Diplom

end Diplom
open Diplom
set_option linter.unusedVariables false
namespace DiplomCounterexample
open Diplom
set_option linter.unusedVariables false
end DiplomCounterexample

namespace Diplom
theorem q0_right_exists (A : ℝ → ℝ) (φ q0 : ℝ)
    (hA : Continuous A) (hq0 : 0 < q0)
    (hAneg : ∀ u ∈ Icc φ (φ + q0), A u < 0) :
    ∃ Q : ℝ → ℝ,
      Q 0 = q0 ∧
      (∀ ξ, 0 ≤ ξ → HasDerivAt Q (∫ s in φ..(φ + Q ξ), A s) ξ) ∧
      (∀ ξ, 0 ≤ ξ → 0 < Q ξ ∧ Q ξ ≤ q0) ∧
      Filter.Tendsto Q Filter.atTop (𝓝 0) ∧
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ ξ, 0 ≤ ξ → |Q ξ| ≤ C * Real.exp (-(κ * ξ)) := by
  have hA' : Continuous (fun u => -A u) := hA.neg
  have hA'pos : ∀ u ∈ Icc φ (φ + q0), 0 < -A u := fun u hu => neg_pos.mpr (hAneg u hu)
  obtain ⟨Ql, h0, hd, hpos, hdec, C, κ, hC, hκ, hb⟩ :=
    q0_left_exists (fun u => -A u) φ q0 hA' hq0 hA'pos
  refine ⟨fun ξ => Ql (-ξ), by simpa using h0, ?_, ?_, ?_, C, κ, hC, hκ, ?_⟩
  · intro ξ hξ
    have hξ' : -ξ ≤ 0 := by linarith
    have h1 : HasDerivAt (fun y => Ql (-y)) (-(∫ s in φ..(φ + Ql (-ξ)), -A s)) ξ := by
      have hinner : HasDerivAt (fun y : ℝ => -y) (-1) ξ := hasDerivAt_neg ξ
      have hcomp := (hd (-ξ) hξ').comp ξ hinner
      simpa [Function.comp_def, mul_comm] using hcomp
    have hsub : Ql (-ξ) = Ql (-ξ) := rfl
    rw [intervalIntegral.integral_neg] at h1
    simpa using h1
  · intro ξ hξ
    exact hpos (-ξ) (by linarith)
  · have hneg : Filter.Tendsto (fun y : ℝ => -y) Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      filter_upwards [Filter.eventually_ge_atTop (-b)] with y hy
      linarith
    exact hdec.comp hneg
  · intro ξ hξ
    have hξ' : -ξ ≤ 0 := by linarith
    have h := hb (-ξ) hξ'
    have : Real.exp (κ * -ξ) = Real.exp (-(κ * ξ)) := by ring_nf
    simpa [this] using h
end Diplom
namespace Diplom
noncomputable def InnerR (Qh : ℝ → ℝ) (s : ℝ) : ℝ := ∫ z in Set.Ici s, Qh z
noncomputable def IfunR (Φ Qh : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, (1 / Φ s) * InnerR Qh s
noncomputable def QpartR (Φ Qh : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Φ ξ * ∫ s in (0 : ℝ)..ξ, (1 / Φ s) * InnerR Qh s
lemma QpartR_eq (Φ Qh : ℝ → ℝ) : QpartR Φ Qh = fun ξ => Φ ξ * IfunR Φ Qh ξ := rfl
lemma InnerR_eq_sub_interval (Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume) (t : ℝ) :
    InnerR Qh t = (∫ z in Set.Ici (0 : ℝ), Qh z) - ∫ z in (0 : ℝ)..t, Qh z := by
  rcases lt_or_ge (0 : ℝ) t with ht | ht
  · have hIt : IntegrableOn Qh (Set.Ici t) volume := hInt.mono_set (Set.Ici_subset_Ici.2 ht.le)
    have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := Qh) (a := (0 : ℝ))
      (b := t) hInt hIt
    rw [InnerR]
    linarith
  · rcases lt_or_eq_of_le ht with hlt | heq
    ·
      have hIoc : IntegrableOn Qh (Set.Ioc t (0 : ℝ)) volume := (hQh.intervalIntegrable t 0).1
      have hun : IntegrableOn Qh (Set.Ioi t) volume := by
        have h := hIoc.union hInt
        rwa [Set.Ioc_union_Ici_eq_Ioi hlt] at h
      have hIt : IntegrableOn Qh (Set.Ici t) volume := by
        rwa [integrableOn_Ici_iff_integrableOn_Ioi]
      have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := Qh) (a := t)
        (b := (0 : ℝ)) hIt hInt
      rw [InnerR, intervalIntegral.integral_symm]
      linarith
    · subst heq
      simp [InnerR]
lemma InnerR_continuous (Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume) : Continuous (InnerR Qh) := by
  have hfun : InnerR Qh = fun t => (∫ z in Set.Ici (0 : ℝ), Qh z) - ∫ z in (0 : ℝ)..t, Qh z :=
    funext fun t => InnerR_eq_sub_interval Qh hQh hInt t
  rw [hfun]
  exact continuous_const.sub
    (intervalIntegral.continuous_primitive (μ := volume) (f := Qh)
      (fun a b => hQh.intervalIntegrable a b) 0)
lemma InnerR_hasDerivAt_all (Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume) (s : ℝ) :
    HasDerivAt (InnerR Qh) (-(Qh s)) s := by
  have hfun : InnerR Qh = fun t => (∫ z in Set.Ici (0 : ℝ), Qh z) - ∫ z in (0 : ℝ)..t, Qh z :=
    funext fun t => InnerR_eq_sub_interval Qh hQh hInt t
  rw [hfun]
  have h := intervalIntegral.integral_hasDerivAt_right (hQh.intervalIntegrable 0 s)
    (hQh.stronglyMeasurableAtFilter volume (𝓝 s)) hQh.continuousAt
  simpa using h.const_sub (∫ z in Set.Ici (0 : ℝ), Qh z)
theorem InnerR_hasDerivAt (Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume) :
    ∀ s, 0 ≤ s → HasDerivAt (InnerR Qh) (-(Qh s)) s :=
  fun s _ => InnerR_hasDerivAt_all Qh hQh hInt s
lemma QpartR_zero (Φ Qh : ℝ → ℝ) : QpartR Φ Qh 0 = 0 := by
  simp [QpartR]
lemma uIcc_zero_subset_Ioi {ξ δ : ℝ} (hξ : 0 ≤ ξ) (hδ : 0 < δ) :
    Set.uIcc (0 : ℝ) ξ ⊆ Set.Ioi (-δ) := by
  intro x hx
  rcases Set.mem_uIcc.mp hx with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact lt_of_lt_of_le (by linarith) h1
  · exact lt_of_lt_of_le (by linarith) (le_trans hξ h1)
lemma pos_of_neg_lt {Φ : ℝ → ℝ} {δ y : ℝ}
    (hΦpos : ∀ ξ, 0 ≤ ξ → 0 < Φ ξ) (hδball : ∀ y, |y| < δ → 0 < Φ y) (hy : -δ < y) :
    0 < Φ y := by
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact hδball y (by rw [abs_lt]; constructor <;> linarith)
  · exact hΦpos y hy0
lemma integrandR_continuousOn_pos (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ) :
    ContinuousOn (fun s : ℝ => (1 / Φ s) * InnerR Qh s) {y : ℝ | Φ y ≠ 0} := by
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr fun y => (hΦdiff y).continuousAt
  have hInner : Continuous (InnerR Qh) := InnerR_continuous Qh hQh hInt
  exact (continuousOn_const.div hΦcont.continuousOn (fun y hy => hy)).mul hInner.continuousOn
lemma integrandR_continuousOn_Ioi (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hΦpos : ∀ ξ, 0 ≤ ξ → 0 < Φ ξ) (hδball : ∀ y, |y| < δ → 0 < Φ y) :
    ContinuousOn (fun s : ℝ => (1 / Φ s) * InnerR Qh s) (Set.Ioi (-δ)) :=
  (integrandR_continuousOn_pos Φ Qh hQh hInt hΦdiff).mono
    (fun _ hy => ne_of_gt (pos_of_neg_lt hΦpos hδball hy))
lemma integrandR_continuousOn_ball (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδball : ∀ y, |y| < δ → 0 < Φ y) :
    ContinuousOn (fun s : ℝ => (1 / Φ s) * InnerR Qh s) (Metric.ball (0 : ℝ) δ) :=
  (integrandR_continuousOn_pos Φ Qh hQh hInt hΦdiff).mono
    (fun y hy => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      exact ne_of_gt (hδball y hy))
lemma IfunR_hasDerivAt_of_open (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (ξ : ℝ) (hΦξ : Φ ξ ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hsub : Set.uIcc 0 ξ ⊆ U)
    (hcont : ContinuousOn (fun s : ℝ => (1 / Φ s) * InnerR Qh s) U) :
    HasDerivAt (IfunR Φ Qh) ((1 / Φ ξ) * InnerR Qh ξ) ξ := by
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr fun y => (hΦdiff y).continuousAt
  have hInner : Continuous (InnerR Qh) := InnerR_continuous Qh hQh hInt
  have hci : ContinuousAt (fun s : ℝ => (1 / Φ s) * InnerR Qh s) ξ :=
    (continuousAt_const.div hΦcont.continuousAt hΦξ).mul hInner.continuousAt
  have hξU : ξ ∈ U := hsub Set.right_mem_uIcc
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => (1 / Φ s) * InnerR Qh s) (𝓝 ξ) volume :=
    hcont.stronglyMeasurableAtFilter hU ξ hξU
  have hii : IntervalIntegrable (fun s : ℝ => (1 / Φ s) * InnerR Qh s) volume 0 ξ :=
    (hcont.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hii hmeas hci
lemma QpartR_hasDerivAt_of_open (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (ξ : ℝ) (hΦξ : Φ ξ ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hsub : Set.uIcc 0 ξ ⊆ U)
    (hcont : ContinuousOn (fun s : ℝ => (1 / Φ s) * InnerR Qh s) U) :
    HasDerivAt (QpartR Φ Qh) (deriv Φ ξ * IfunR Φ Qh ξ + InnerR Qh ξ) ξ := by
  have hI := IfunR_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff ξ hΦξ U hU hsub hcont
  have hmul := (hΦdiff ξ).mul hI
  rw [QpartR_eq]
  convert hmul using 1
  field_simp
lemma QpartR_hasDerivAt_of_gt (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, 0 ≤ ξ → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδ : 0 < δ) (hδball : ∀ y, |y| < δ → 0 < Φ y)
    (ξ : ℝ) (hξ : 0 < ξ) :
    HasDerivAt (QpartR Φ Qh) (deriv Φ ξ * IfunR Φ Qh ξ + InnerR Qh ξ) ξ :=
  QpartR_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff ξ (ne_of_gt (hΦpos ξ hξ.le))
    (Set.Ioi (-δ)) isOpen_Ioi (uIcc_zero_subset_Ioi hξ.le hδ)
    (integrandR_continuousOn_Ioi Φ Qh hQh hInt hΦdiff δ hΦpos hδball)
lemma QpartR_hasDerivAt_of_abs_lt (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδball : ∀ y, |y| < δ → 0 < Φ y)
    (ξ : ℝ) (hξ : |ξ| < δ) :
    HasDerivAt (QpartR Φ Qh) (deriv Φ ξ * IfunR Φ Qh ξ + InnerR Qh ξ) ξ :=
  QpartR_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff ξ (ne_of_gt (hδball ξ hξ))
    (Metric.ball (0 : ℝ) δ) Metric.isOpen_ball (uIcc_zero_subset_ball hξ)
    (integrandR_continuousOn_ball Φ Qh hQh hInt hΦdiff δ hδball)
lemma deriv_QpartR_of_abs_lt (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδball : ∀ y, |y| < δ → 0 < Φ y)
    (ξ : ℝ) (hξ : |ξ| < δ) :
    deriv (QpartR Φ Qh) ξ = deriv Φ ξ * IfunR Φ Qh ξ + InnerR Qh ξ :=
  (QpartR_hasDerivAt_of_abs_lt Φ Qh hQh hInt hΦdiff δ hδball ξ hξ).deriv
lemma deriv_QpartR_eventually (Φ Qh : ℝ → ℝ) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, 0 ≤ ξ → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (δ : ℝ) (hδ : 0 < δ) (hδball : ∀ y, |y| < δ → 0 < Φ y) :
    ∀ ξ, 0 ≤ ξ →
      deriv (QpartR Φ Qh) =ᶠ[𝓝 ξ] fun y => deriv Φ y * IfunR Φ Qh y + InnerR Qh y := by
  intro ξ hξ
  rcases lt_or_eq_of_le hξ with hlt | heq
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds ξ hlt) ?_
    intro y hy
    have hy' : 0 < y := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      linarith [hy.1]
    exact (QpartR_hasDerivAt_of_gt Φ Qh hQh hInt hΦpos hΦdiff δ hδ hδball y hy').deriv
  · rw [← heq]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) ?_
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    exact deriv_QpartR_of_abs_lt Φ Qh hQh hInt hΦdiff δ hδball y hy
theorem QpartR_deriv_deriv (p q Qh Φ : ℝ → ℝ)
    (hQh : Continuous Qh) (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, 0 ≤ ξ → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ)
    (ξ : ℝ) (hξ : 0 ≤ ξ) :
    HasDerivAt (deriv (QpartR Φ Qh))
      (p ξ * deriv (QpartR Φ Qh) ξ + q ξ * QpartR Φ Qh ξ - Qh ξ
        + InnerR Qh ξ * (deriv Φ ξ / Φ ξ - p ξ)) ξ := by
  obtain ⟨δ, hδ, hδball⟩ := exists_pos_ball Φ hΦdiff (hΦpos 0 le_rfl)
  have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ hξ)
  have hI : HasDerivAt (IfunR Φ Qh) ((1 / Φ ξ) * InnerR Qh ξ) ξ := by
    rcases lt_or_eq_of_le hξ with hlt | heq
    · exact IfunR_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff ξ hΦne (Set.Ioi (-δ)) isOpen_Ioi
        (uIcc_zero_subset_Ioi hξ hδ)
        (integrandR_continuousOn_Ioi Φ Qh hQh hInt hΦdiff δ hΦpos hδball)
    · subst heq
      exact IfunR_hasDerivAt_of_open Φ Qh hQh hInt hΦdiff 0 hΦne (Metric.ball (0 : ℝ) δ)
        Metric.isOpen_ball (uIcc_zero_subset_ball (by simpa using hδ))
        (integrandR_continuousOn_ball Φ Qh hQh hInt hΦdiff δ hδball)
  have hInner := InnerR_hasDerivAt_all Qh hQh hInt ξ
  have hsecond : HasDerivAt
      (fun y => deriv Φ y * IfunR Φ Qh y + InnerR Qh y)
      ((p ξ * deriv Φ ξ + q ξ * Φ ξ) * IfunR Φ Qh ξ
        + deriv Φ ξ * ((1 / Φ ξ) * InnerR Qh ξ) + -(Qh ξ)) ξ :=
    ((hΦ ξ).mul hI).add hInner
  have hev := deriv_QpartR_eventually Φ Qh hQh hInt hΦpos hΦdiff δ hδ hδball ξ hξ
  have hmain := hsecond.congr_of_eventuallyEq hev
  have hderiv : deriv (QpartR Φ Qh) ξ = deriv Φ ξ * IfunR Φ Qh ξ + InnerR Qh ξ :=
    hev.eq_of_nhds
  convert hmain using 1
  rw [hderiv, QpartR_eq]
  set I := IfunR Φ Qh ξ
  set H := InnerR Qh ξ
  field_simp
  ring
theorem QpartR_solves (p q Qh Φ : ℝ → ℝ)
    (_hp : Continuous p) (hQh : Continuous Qh)
    (hInt : IntegrableOn Qh (Set.Ici (0 : ℝ)) volume)
    (hΦpos : ∀ ξ, 0 ≤ ξ → 0 < Φ ξ)
    (hΦdiff : ∀ ξ, HasDerivAt Φ (deriv Φ ξ) ξ)
    (hΦ : ∀ ξ, HasDerivAt (deriv Φ) (p ξ * deriv Φ ξ + q ξ * Φ ξ) ξ)
    (hΦp : ∀ ξ, HasDerivAt Φ (p ξ * Φ ξ) ξ) :
    QpartR Φ Qh 0 = 0 ∧
      ∀ ξ, 0 ≤ ξ → HasDerivAt (deriv (QpartR Φ Qh))
        (p ξ * deriv (QpartR Φ Qh) ξ + q ξ * QpartR Φ Qh ξ - Qh ξ) ξ := by
  refine ⟨QpartR_zero Φ Qh, fun ξ hξ => ?_⟩
  have hΦne : Φ ξ ≠ 0 := ne_of_gt (hΦpos ξ hξ)
  have hzero : InnerR Qh ξ * (deriv Φ ξ / Φ ξ - p ξ) = 0 := by
    have hd : deriv Φ ξ = p ξ * Φ ξ := (hΦp ξ).deriv
    rw [hd]
    field_simp
    ring
  have h := QpartR_deriv_deriv p q Qh Φ hQh hInt hΦpos hΦdiff hΦ ξ hξ
  rw [hzero, add_zero] at h
  exact h
theorem QpartR_solves_plus_false :
    ¬ (∀ ξ, 0 ≤ ξ →
        HasDerivAt (deriv (QpartR (fun _ => 1) (fun z => Real.exp (-z))))
          (0 * deriv (QpartR (fun _ => 1) (fun z => Real.exp (-z))) ξ
            + 0 * QpartR (fun _ => 1) (fun z => Real.exp (-z)) ξ + Real.exp (-ξ)) ξ) := by
  intro hclaim
  have hQh : Continuous (fun z : ℝ => Real.exp (-z)) :=
    Real.continuous_exp.comp continuous_neg
  have hInt0 : IntegrableOn (fun z : ℝ => Real.exp (-z)) (Set.Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hInt : IntegrableOn (fun z : ℝ => Real.exp (-z)) (Set.Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hInt0
  have hΦpos : ∀ ξ, 0 ≤ ξ → 0 < (fun _ : ℝ => (1 : ℝ)) ξ := fun _ _ => one_pos
  have hΦdiff : ∀ ξ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) (deriv (fun _ : ℝ => (1 : ℝ)) ξ) ξ := by
    intro ξ
    have hd : deriv (fun _ : ℝ => (1 : ℝ)) ξ = 0 := deriv_const ξ 1
    rw [hd]
    exact hasDerivAt_const ξ 1
  have hΦ : ∀ ξ, HasDerivAt (deriv (fun _ : ℝ => (1 : ℝ)))
      ((fun _ : ℝ => (0 : ℝ)) ξ * deriv (fun _ : ℝ => (1 : ℝ)) ξ
        + (fun _ : ℝ => (0 : ℝ)) ξ * (fun _ : ℝ => (1 : ℝ)) ξ) ξ := by
    intro ξ
    have hd : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
      funext y
      exact deriv_const y 1
    rw [hd]
    simpa using hasDerivAt_const (x := ξ) (c := (0 : ℝ))
  have hmine : HasDerivAt (deriv (QpartR (fun _ : ℝ => 1) (fun z : ℝ => Real.exp (-z))))
      (-(Real.exp (-(0 : ℝ)))) 0 := by
    have h := QpartR_deriv_deriv (fun _ : ℝ => 0) (fun _ : ℝ => 0)
      (fun z : ℝ => Real.exp (-z)) (fun _ : ℝ => 1) hQh hInt hΦpos hΦdiff hΦ 0 le_rfl
    simpa using h
  have hclaim0 := hclaim 0 le_rfl
  have huniq := hmine.unique hclaim0
  norm_num at huniq
lemma integral_exp_neg_mul_Ici {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ z in Set.Ici s, Real.exp (-(c * z)) = Real.exp (-(c * s)) / c := by
  rw [integral_Ici_eq_integral_Ioi]
  rw [show (fun z : ℝ => Real.exp (-(c * z))) = fun z => Real.exp ((-c) * z) by
    funext z
    rw [neg_mul]]
  rw [integral_exp_mul_Ioi (a := -c) (by linarith) s]
  rw [show (-c) * s = -(c * s) by ring]
  field_simp
lemma integrableOn_exp_neg_mul_Ici {c : ℝ} (hc : 0 < c) (s : ℝ) :
    IntegrableOn (fun z : ℝ => Real.exp (-(c * z))) (Set.Ici s) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  rw [show (fun z : ℝ => Real.exp (-(c * z))) = fun z => Real.exp ((-c) * z) by
    funext z
    rw [neg_mul]]
  exact integrableOn_exp_mul_Ioi (a := -c) (by linarith) s
theorem QpartR_decay (Φ Qh : ℝ → ℝ) (κ lam c1 c2 Ch : ℝ)
    (hκ : 0 < κ) (hκlam : κ < lam) (hc1 : 0 < c1) (hc2 : 0 < c2) (hCh : 0 < Ch)
    (hΦlower : ∀ ξ, 0 ≤ ξ → c1 * Real.exp (-(κ * ξ)) ≤ Φ ξ)
    (hΦupper : ∀ ξ, 0 ≤ ξ → Φ ξ ≤ c2 * Real.exp (-(κ * ξ)))
    (hQh : ∀ z, 0 ≤ z → |Qh z| ≤ Ch * Real.exp (-(lam * z))) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, 0 ≤ ξ → |QpartR Φ Qh ξ| ≤ C * Real.exp (-(κ * ξ)) := by
  have hlam : 0 < lam := lt_trans hκ hκlam
  have hc : 0 < lam - κ := by linarith
  have hΦpos : ∀ ξ, 0 ≤ ξ → 0 < Φ ξ := fun ξ hξ =>
    lt_of_lt_of_le (by positivity) (hΦlower ξ hξ)

  have hInner : ∀ s, 0 ≤ s → |InnerR Qh s| ≤ Ch / lam * Real.exp (-(lam * s)) := by
    intro s hs
    have hExpInt : IntegrableOn (fun z => Ch * Real.exp (-(lam * z))) (Set.Ici s) volume :=
      (integrableOn_exp_neg_mul_Ici hlam s).const_mul Ch
    have hb : ∀ᵐ z ∂(volume.restrict (Set.Ici s)), ‖Qh z‖ ≤ Ch * Real.exp (-(lam * z)) := by
      rw [ae_restrict_iff' measurableSet_Ici]
      exact Filter.Eventually.of_forall fun z hz => by
        rw [Real.norm_eq_abs]
        exact hQh z (le_trans hs hz)
    have h1 : |InnerR Qh s| ≤ ∫ z in Set.Ici s, Ch * Real.exp (-(lam * z)) := by
      have h := MeasureTheory.norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ici s))
        (f := Qh) (g := fun z => Ch * Real.exp (-(lam * z))) hExpInt hb
      simpa [InnerR, Real.norm_eq_abs] using h
    rw [integral_const_mul, integral_exp_neg_mul_Ici hlam s] at h1
    calc |InnerR Qh s| ≤ Ch * (Real.exp (-(lam * s)) / lam) := h1
      _ = Ch / lam * Real.exp (-(lam * s)) := by ring

  have hOuter : ∀ ξ, 0 ≤ ξ → |∫ s in (0 : ℝ)..ξ, (1 / Φ s) * InnerR Qh s|
      ≤ Ch / (lam * c1 * (lam - κ)) := by
    intro ξ hξ
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) ξ, ‖(1 / Φ s) * InnerR Qh s‖
        ≤ Ch / (lam * c1) * Real.exp ((κ - lam) * s) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hΦs : 0 < Φ s := hΦpos s hs0
      have hcpos : 0 < c1 * Real.exp (-(κ * s)) := by positivity
      have hle1 : 1 / Φ s ≤ 1 / (c1 * Real.exp (-(κ * s))) :=
        one_div_le_one_div_of_le hcpos (hΦlower s hs0)
      have h2 : |InnerR Qh s| ≤ Ch / lam * Real.exp (-(lam * s)) := hInner s hs0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Φ s)]
      calc 1 / Φ s * |InnerR Qh s|
          ≤ (1 / (c1 * Real.exp (-(κ * s)))) * (Ch / lam * Real.exp (-(lam * s))) :=
            mul_le_mul hle1 h2 (abs_nonneg _) (by positivity)
        _ = Ch / (lam * c1) * Real.exp ((κ - lam) * s) := by
            rw [show (κ - lam) * s = -(lam * s) - (-(κ * s)) by ring, Real.exp_sub]
            field_simp
    have hintg : IntervalIntegrable (fun s : ℝ => Ch / (lam * c1) * Real.exp ((κ - lam) * s))
        volume 0 ξ :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hres := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun s : ℝ => (1 / Φ s) * InnerR Qh s)
      (g := fun s : ℝ => Ch / (lam * c1) * Real.exp ((κ - lam) * s)) hξ
      (Filter.Eventually.of_forall fun s hs => hpt s hs) hintg
    rw [Real.norm_eq_abs] at hres
    refine hres.trans ?_
    have hval : (∫ s in (0 : ℝ)..ξ, Ch / (lam * c1) * Real.exp ((κ - lam) * s))
        = Ch / (lam * c1) * ((Real.exp ((κ - lam) * ξ) - 1) / (κ - lam)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_exp_mul_real (by linarith : κ - lam ≠ 0) 0 ξ]
      norm_num
    rw [hval]
    have hconv : (Real.exp ((κ - lam) * ξ) - 1) / (κ - lam)
        = (1 - Real.exp ((κ - lam) * ξ)) / (lam - κ) := by
      have h1 : κ - lam ≠ 0 := by linarith
      have h2 : lam - κ ≠ 0 := by linarith
      field_simp
      ring
    rw [hconv]
    have hle : (1 - Real.exp ((κ - lam) * ξ)) / (lam - κ) ≤ 1 / (lam - κ) := by
      rw [sub_div]
      exact sub_le_self _ (by positivity)
    calc Ch / (lam * c1) * ((1 - Real.exp ((κ - lam) * ξ)) / (lam - κ))
        ≤ Ch / (lam * c1) * (1 / (lam - κ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Ch / (lam * c1 * (lam - κ)) := by
          field_simp

  refine ⟨c2 * Ch / (lam * c1 * (lam - κ)), by positivity, ?_⟩
  intro ξ hξ
  have hΦξ : 0 < Φ ξ := hΦpos ξ hξ
  have hout := hOuter ξ hξ
  calc |QpartR Φ Qh ξ| = Φ ξ * |∫ s in (0 : ℝ)..ξ, (1 / Φ s) * InnerR Qh s| := by
        rw [QpartR, abs_mul, abs_of_pos hΦξ]
    _ ≤ (c2 * Real.exp (-(κ * ξ))) * (Ch / (lam * c1 * (lam - κ))) :=
        mul_le_mul (hΦupper ξ hξ) hout (abs_nonneg _) (by positivity)
    _ = c2 * Ch / (lam * c1 * (lam - κ)) * Real.exp (-(κ * ξ)) := by ring
theorem QpartR_decay_tendsto (Φ Qh : ℝ → ℝ) (κ lam c1 c2 Ch : ℝ)
    (hκ : 0 < κ) (hκlam : κ < lam) (hc1 : 0 < c1) (hc2 : 0 < c2) (hCh : 0 < Ch)
    (hΦlower : ∀ ξ, 0 ≤ ξ → c1 * Real.exp (-(κ * ξ)) ≤ Φ ξ)
    (hΦupper : ∀ ξ, 0 ≤ ξ → Φ ξ ≤ c2 * Real.exp (-(κ * ξ)))
    (hQh : ∀ z, 0 ≤ z → |Qh z| ≤ Ch * Real.exp (-(lam * z))) :
    Filter.Tendsto (QpartR Φ Qh) Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := QpartR_decay Φ Qh κ lam c1 c2 Ch hκ hκlam hc1 hc2 hCh
    hΦlower hΦupper hQh
  have hexp : Filter.Tendsto (fun ξ : ℝ => Real.exp (-(κ * ξ))) Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun ξ : ℝ => -(κ * ξ)) Filter.atTop Filter.atBot := by
      have h := (Filter.tendsto_const_mul_atBot_of_neg (show -κ < 0 by linarith)).mpr
        (Filter.tendsto_id : Filter.Tendsto (fun ξ : ℝ => ξ) Filter.atTop Filter.atTop)
      simpa [neg_mul] using h
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp hmul
  have hlim : Filter.Tendsto (fun ξ : ℝ => C * Real.exp (-(κ * ξ))) Filter.atTop (𝓝 0) := by
    simpa using hexp.const_mul C
  have habs : Filter.Tendsto (fun ξ : ℝ => |QpartR Φ Qh ξ|) Filter.atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun ξ => abs_nonneg _)
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun ξ hξ => hbound ξ hξ) hlim
  have hnorm : Filter.Tendsto (fun ξ : ℝ => ‖QpartR Φ Qh ξ‖) Filter.atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using habs
  rwa [tendsto_zero_iff_norm_tendsto_zero]
end Diplom
