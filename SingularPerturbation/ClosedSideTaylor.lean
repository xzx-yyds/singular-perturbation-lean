import SingularPerturbation.Physical
set_option autoImplicit false
open Set Filter DiplomPhysical DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet DiplomPhysical.Pullback.RegularData
open scoped Topology ContDiff
open MeasureTheory
open scoped Interval intervalIntegral
namespace Rev127ReviewPlanSecondOrder
abbrev Field := ℝ → ℝ → ℝ
abbrev Family := ℝ → ℝ → ℝ → ℝ
abbrev ScaledFamily := ℝ → ℝ → ℝ → ℝ → ℝ

abbrev Kminus (P : EquationData) (E : ℝ) :=
  box P.stateLo P.stateHi E (leftClosed P.x0)
abbrev Kplus (P : EquationData) (E : ℝ) :=
  box P.stateLo P.stateHi E (rightClosed P.x0)

structure SecondBarrierInputsSimple (P : EquationData) (φm φp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) : Prop extends Inputs P φm φp p₀ E where
  hAm4 : ContDiffOn ℝ 4 (full P.Am) (Kminus P E)
  hfm3 : ContDiffOn ℝ 3 (full P.fm) (Kminus P E)
  hAp4 : ContDiffOn ℝ 4 (full P.Ap) (Kplus P E)
  hfp3 : ContDiffOn ℝ 3 (full P.fp) (Kplus P E)

inductive Side where
  | minus
  | plus
def sideInterval (P : EquationData) (side : Side) (t : ℝ) : Set ℝ :=
  match side with
  | .minus => Icc (-1) (P.x0 t)
  | .plus => Icc (P.x0 t) 1
end Rev127ReviewPlanSecondOrder
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure SecondBarrierInputsC4 (P : EquationData) (φm φp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) : Prop extends Inputs P φm φp p₀ E where
  hAm4 : ContDiffOn ℝ 4 (full P.Am) (Kminus P E)
  hfm4 : ContDiffOn ℝ 4 (full P.fm) (Kminus P E)
  hAp4 : ContDiffOn ℝ 4 (full P.Ap) (Kplus P E)
  hfp4 : ContDiffOn ℝ 4 (full P.fp) (Kplus P E)

theorem SecondBarrierInputsC4.toSimple {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) : SecondBarrierInputsSimple P φm φp p₀ E where
  toInputs := i4.toInputs
  hAm4 := i4.hAm4
  hfm3 := i4.hfm4.of_le (by norm_num)
  hAp4 := i4.hAp4
  hfp3 := i4.hfp4.of_le (by norm_num)

theorem SecondBarrierInputsC4.toSimple_toInputs {P : EquationData} {φm φp : Field}
    {p₀ : ℝ → ℝ} {E : ℝ} (i4 : SecondBarrierInputsC4 P φm φp p₀ E) :
    i4.toSimple.toInputs = i4.toInputs := Subsingleton.elim _ _

theorem SecondBarrierInputsC4.toSimple_hE {P : EquationData} {φm φp : Field}
    {p₀ : ℝ → ℝ} {E : ℝ} (i4 : SecondBarrierInputsC4 P φm φp p₀ E) :
    i4.toSimple.toInputs.hE = i4.toInputs.hE := Subsingleton.elim _ _

theorem x0_mem_sideInterval {P : EquationData} {side : Side} {t : ℝ}
    (h : P.x0 t ∈ Ioo (-1 : ℝ) 1) : P.x0 t ∈ sideInterval P side t := by
  cases side with
  | minus => exact ⟨h.1.le, le_rfl⟩
  | plus => exact ⟨le_rfl, h.2.le⟩
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem sideInterval_convex (side : Side) (t : ℝ) : Convex ℝ (sideInterval P side t) := by
  cases side with
  | minus => exact convex_Icc _ _
  | plus => exact convex_Icc _ _
theorem hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {f g : ℝ → ℝ} {α β : ℝ}
    (hαβ : α < β) (hf : ContinuousOn f (Icc α β))
    (hfg : ∀ x ∈ Ioo α β, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc α β)) :
    ∀ x ∈ Icc α β, HasDerivWithinAt f (g x) (Icc α β) x := by
  have hleft : ∀ u ∈ Icc α β, f u = f α + ∫ z in α..u, g z := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · simp
    · have hIcc : Icc α u ⊆ Icc α β := fun z hz => ⟨hz.1, hz.2.trans hu.2⟩
      have hIoo : Ioo α u ⊆ Ioo α β := fun z hz => ⟨hz.1, hz.2.trans_le hu.2⟩
      have hI : IntervalIntegrable g volume α u :=
        (hg.mono hIcc).intervalIntegrable_of_Icc hlt.le
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
        (hf.mono hIcc) (fun z hz => hfg z (hIoo hz)) hI
      linarith [h]
  have hright : ∀ u ∈ Icc α β, f u = f β + ∫ z in β..u, g z := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · simp
    · have hIcc : Icc u β ⊆ Icc α β := fun z hz => ⟨hu.1.trans hz.1, hz.2⟩
      have hIoo : Ioo u β ⊆ Ioo α β := fun z hz => ⟨hu.1.trans_lt hz.1, hz.2⟩
      have hI : IntervalIntegrable g volume u β :=
        (hg.mono hIcc).intervalIntegrable_of_Icc hlt.le
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
        (hf.mono hIcc) (fun z hz => hfg z (hIoo hz)) hI
      rw [intervalIntegral.integral_symm]
      linarith [h]
  have hAtLeft : HasDerivWithinAt f (g α) (Icc α β) α := by
    have hgIci : ContinuousWithinAt g (Ici α) α := by
      have h : Tendsto g (𝓝[Icc α β] α) (𝓝 (g α)) :=
        hg.continuousWithinAt (left_mem_Icc.mpr hαβ.le)
      rw [nhdsWithin_Icc_eq_nhdsGE hαβ] at h
      exact h
    have hmeasIcc : StronglyMeasurableAtFilter g (𝓝[Icc α β] α) volume :=
      hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc α
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Ioi α] α) volume := by
      rw [nhdsWithin_Icc_eq_nhdsGE hαβ] at hmeasIcc
      exact hmeasIcc.filter_mono
        (nhdsWithin_mono α (fun z (hz : z ∈ Ioi α) =>
          show z ∈ Ici α from le_of_lt (show α < z from hz)))
    have hcont : ContinuousWithinAt g (Ioi α) α :=
      hgIci.mono (fun z (hz : z ∈ Ioi α) =>
        show z ∈ Ici α from le_of_lt (show α < z from hz))
    have hint' : IntervalIntegrable g volume α α := IntervalIntegrable.refl
    have hderiv := intervalIntegral.integral_hasDerivWithinAt_right (a := α) (b := α)
      (s := Ici α) (t := Ioi α) hint' hmeas hcont
    have hconst : HasDerivWithinAt (fun u => f α + ∫ z in α..u, g z) (g α) (Ici α) α :=
      hderiv.const_add (f α)
    have hmono := hconst.mono (fun z (hz : z ∈ Icc α β) => hz.1)
    refine hmono.congr ?_ ?_
    · intro u hu
      exact hleft u hu
    · exact hleft α (left_mem_Icc.mpr hαβ.le)
  have hAtRight : HasDerivWithinAt f (g β) (Icc α β) β := by
    have hgIic : ContinuousWithinAt g (Iic β) β := by
      have h : Tendsto g (𝓝[Icc α β] β) (𝓝 (g β)) :=
        hg.continuousWithinAt (right_mem_Icc.mpr hαβ.le)
      rw [nhdsWithin_Icc_eq_nhdsLE hαβ] at h
      exact h
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Iic β] β) volume := by
      have h := hg.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc β
      rwa [nhdsWithin_Icc_eq_nhdsLE hαβ] at h
    have hint' : IntervalIntegrable g volume β β := IntervalIntegrable.refl
    have hderiv := intervalIntegral.integral_hasDerivWithinAt_right (a := β) (b := β)
      (s := Iic β) (t := Iic β) hint' hmeas hgIic
    have hconst : HasDerivWithinAt (fun u => f β + ∫ z in β..u, g z) (g β) (Iic β) β :=
      hderiv.const_add (f β)
    have hmono := hconst.mono (fun z (hz : z ∈ Icc α β) => hz.2)
    refine hmono.congr ?_ ?_
    · intro u hu
      exact hright u hu
    · exact hright β (right_mem_Icc.mpr hαβ.le)
  intro x hx
  rcases lt_trichotomy x α with hxα | hxα | hxα
  · exact absurd hx.1 (not_le.mpr hxα)
  · rw [hxα]; exact hAtLeft
  · rcases lt_trichotomy x β with hxβ | hxβ | hxβ
    · exact (hfg x ⟨hxα, hxβ⟩).hasDerivWithinAt
    · rw [hxβ]; exact hAtRight
    · exact absurd hx.2 (not_le.mpr hxβ)

theorem taylor_lagrange_abs_bound {f : ℝ → ℝ} {p q C : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f (uIcc p q))
    (hC : ∀ y ∈ uIoo p q, |iteratedDeriv (n + 1) f y| ≤ C) :
    |f q - taylorWithinEval f n (uIcc p q) p q| ≤
      C * |q - p| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases h : p = q
  · subst q
    simp
  · obtain ⟨y, hy, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h hf
    rw [heq, abs_div, abs_mul, abs_pow, abs_sub_comm]
    have hC' := hC y hy
    have hfact : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have hpow : 0 ≤ |q - p| ^ (n + 1) := by positivity
    have habs : |((n + 1).factorial : ℝ)| = ((n + 1).factorial : ℝ) := abs_of_pos hfact
    rw [habs]
    gcongr

theorem taylor_two_eval {f : ℝ → ℝ} {s : Set ℝ} {x y : ℝ} :
    taylorWithinEval f 2 s x y = f x + (y - x) * iteratedDerivWithin 1 f s x
      + ((y - x) ^ 2 / 2) * iteratedDerivWithin 2 f s x := by
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
    iteratedDerivWithin_zero, pow_zero, mul_one, Nat.factorial]
  norm_num1
  ring

theorem taylor_one_eval {f : ℝ → ℝ} {S : Set ℝ} {a b : ℝ} :
    taylorWithinEval f 1 S a b = f a + (b - a) * iteratedDerivWithin 1 f S a := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval]
  simp

theorem taylor_three_eval {f : ℝ → ℝ} {S : Set ℝ} {a b : ℝ} :
    taylorWithinEval f 3 S a b = f a + (b - a) * iteratedDerivWithin 1 f S a +
      (b - a) ^ 2 / 2 * iteratedDerivWithin 2 f S a +
      (b - a) ^ 3 / 6 * iteratedDerivWithin 3 f S a := by
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
    iteratedDerivWithin_zero, pow_zero, mul_one, Nat.factorial]
  norm_num1
  ring

set_option linter.unusedVariables false in
theorem finalContDiffOn_succ_of_hasDerivWithinAt
    {f f' : ℝ → ℝ} {I : Set ℝ} {n : ℕ} (hu : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ n f I)
    (hder : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hf' : ContDiffOn ℝ n f' I) : ContDiffOn ℝ (n + 1) f I := by
  apply (contDiffOn_succ_iff_derivWithin (n := n) hu).mpr
  refine ⟨fun x hx => (hder x hx).differentiableWithinAt, by simp, ?_⟩
  exact hf'.congr (fun x hx => (hder x hx).derivWithin (hu x hx))

theorem finalSide_taylor3_bound
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {side : Side}
    {F₀ F₁ F₂ F₃ F₄ : Field} {t s ξ C : ℝ}
    (h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t))
    (h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t))
    (h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t))
    (h3c : ContinuousOn (fun x => F₃ x t) (sideInterval P side t))
    (h4c : ContinuousOn (fun x => F₄ x t) (sideInterval P side t))
    (h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x)
    (h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x)
    (h23 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₂ y t) (F₃ x t) x)
    (h34 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₃ y t) (F₄ x t) x)
    (hC : ∀ x ∈ sideInterval P side t, |F₄ x t| ≤ C)
    (hq : P.x0 t + s * ξ ∈ sideInterval P side t) :
    |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + (s * ξ) * F₁ (P.x0 t) t +
      (s * ξ) ^ 2 / 2 * F₂ (P.x0 t) t + (s * ξ) ^ 3 / 6 * F₃ (P.x0 t) t)| ≤
      C * |s * ξ| ^ 4 / 24 := by
  let p := P.x0 t
  let q := P.x0 t + s * ξ
  let I := uIcc p q
  have hp : p ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hsub : I ⊆ sideInterval P side t := by
    have h := (sideInterval_convex (P := P) side t).segment_subset hp hq
    simpa only [I, segment_eq_uIcc] using h
  by_cases hpq : p = q
  · have hz : s * ξ = 0 := by dsimp [q] at hpq; linarith
    simp [hz]
  let f₀ := fun x => F₀ x t
  let f₁ := fun x => F₁ x t
  let f₂ := fun x => F₂ x t
  let f₃ := fun x => F₃ x t
  let f₄ := fun x => F₄ x t
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_uIcc hpq
  have hmin : min p q < max p q := min_lt_max.mpr hpq
  have h0cI : ContinuousOn f₀ I := h0c.mono hsub
  have h1cI : ContinuousOn f₁ I := h1c.mono hsub
  have h2cI : ContinuousOn f₂ I := h2c.mono hsub
  have h3cI : ContinuousOn f₃ I := h3c.mono hsub
  have h4cI : ContinuousOn f₄ I := h4c.mono hsub
  have hD01 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₀ (f₁ x) x := by
    intro x hx
    apply h01 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD12 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₁ (f₂ x) x := by
    intro x hx
    apply h12 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD23 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₂ (f₃ x) x := by
    intro x hx
    apply h23 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD34 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₃ (f₄ x) x := by
    intro x hx
    apply h34 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD0all : ∀ x ∈ I, HasDerivWithinAt f₀ (f₁ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h0cI hD01 h1cI
  have hD1all : ∀ x ∈ I, HasDerivWithinAt f₁ (f₂ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h1cI hD12 h2cI
  have hD2all : ∀ x ∈ I, HasDerivWithinAt f₂ (f₃ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h2cI hD23 h3cI
  have hD3all : ∀ x ∈ I, HasDerivWithinAt f₃ (f₄ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h3cI hD34 h4cI
  have hC0₀ : ContDiffOn ℝ 0 f₀ I := contDiffOn_zero.mpr h0cI
  have hC0₁ : ContDiffOn ℝ 0 f₁ I := contDiffOn_zero.mpr h1cI
  have hC0₂ : ContDiffOn ℝ 0 f₂ I := contDiffOn_zero.mpr h2cI
  have hC0₃ : ContDiffOn ℝ 0 f₃ I := contDiffOn_zero.mpr h3cI
  have hC0₄ : ContDiffOn ℝ 0 f₄ I := contDiffOn_zero.mpr h4cI
  have hC1₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₀ hD0all hC0₁
  have hC1₁ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₁ hD1all hC0₂
  have hC1₂ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₂ hD2all hC0₃
  have hC1₃ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₃ hD3all hC0₄
  have hC2₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC1₀ hD0all hC1₁
  have hC2₁ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC1₁ hD1all hC1₂
  have hC2₂ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC1₂ hD2all hC1₃
  have hC3₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC2₀ hD0all hC2₁
  have hC3₁ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC2₁ hD1all hC2₂
  have hC4₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC3₀ hD0all hC3₁
  have he1 : ∀ x ∈ I, iteratedDerivWithin 1 f₀ I x = f₁ x := by
    intro x hx
    rw [iteratedDerivWithin_one]
    exact (hD0all x hx).derivWithin (hu x hx)
  have he2 : ∀ x ∈ I, iteratedDerivWithin 2 f₀ I x = f₂ x := by
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr he1 (he1 x hx)]
    exact (hD1all x hx).derivWithin (hu x hx)
  have he3 : ∀ x ∈ I, iteratedDerivWithin 3 f₀ I x = f₃ x := by
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr he2 (he2 x hx)]
    exact (hD2all x hx).derivWithin (hu x hx)
  have he4 : ∀ x ∈ I, iteratedDerivWithin 4 f₀ I x = f₄ x := by
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr he3 (he3 x hx)]
    exact (hD3all x hx).derivWithin (hu x hx)
  have hderiv : ∀ y ∈ uIoo p q, |iteratedDeriv 4 f₀ y| ≤ C := by
    intro y hy
    have hyI : y ∈ I := uIoo_subset_uIcc_self hy
    have hyInt : y ∈ interior I := by
      change y ∈ interior (Icc (min p q) (max p q))
      rwa [interior_Icc]
    have hAt : ContDiffAt ℝ 4 f₀ y := hC4₀.contDiffAt (mem_interior_iff_mem_nhds.mp hyInt)
    rw [← iteratedDerivWithin_eq_iteratedDeriv hu hAt hyI, he4 y hyI]
    exact hC y (hsub hyI)
  have hbound := taylor_lagrange_abs_bound (n := 3) hC4₀ hderiv
  rw [taylor_three_eval, he1 p left_mem_uIcc, he2 p left_mem_uIcc, he3 p left_mem_uIcc] at hbound
  norm_num only [Nat.factorial] at hbound
  simp only [f₀, f₁, f₂, f₃, p, q] at hbound ⊢
  convert hbound using 1 <;> ring

theorem finalSide_taylor2_direct
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {side : Side}
    {F₀ F₁ F₂ F₃ : Field} {t s ξ C : ℝ}
    (h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t))
    (h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t))
    (h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t))
    (h3c : ContinuousOn (fun x => F₃ x t) (sideInterval P side t))
    (h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x)
    (h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x)
    (h23 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₂ y t) (F₃ x t) x)
    (hC : ∀ x ∈ sideInterval P side t, |F₃ x t| ≤ C)
    (hq : P.x0 t + s * ξ ∈ sideInterval P side t) :
    |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + (s * ξ) * F₁ (P.x0 t) t +
      (s * ξ) ^ 2 / 2 * F₂ (P.x0 t) t)| ≤ C * |s * ξ| ^ 3 / 6 := by
  let p := P.x0 t
  let q := P.x0 t + s * ξ
  let I := uIcc p q
  have hp : p ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hsub : I ⊆ sideInterval P side t := by
    have h := (sideInterval_convex (P := P) side t).segment_subset hp hq
    simpa only [I, segment_eq_uIcc] using h
  by_cases hpq : p = q
  · have hz : s * ξ = 0 := by dsimp [q] at hpq; linarith
    simp [hz]
  let f₀ := fun x => F₀ x t
  let f₁ := fun x => F₁ x t
  let f₂ := fun x => F₂ x t
  let f₃ := fun x => F₃ x t
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_uIcc hpq
  have hmin : min p q < max p q := min_lt_max.mpr hpq
  have h0cI : ContinuousOn f₀ I := h0c.mono hsub
  have h1cI : ContinuousOn f₁ I := h1c.mono hsub
  have h2cI : ContinuousOn f₂ I := h2c.mono hsub
  have h3cI : ContinuousOn f₃ I := h3c.mono hsub
  have hD01 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₀ (f₁ x) x := by
    intro x hx
    apply h01 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD12 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₁ (f₂ x) x := by
    intro x hx
    apply h12 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD23 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₂ (f₃ x) x := by
    intro x hx
    apply h23 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD0all : ∀ x ∈ I, HasDerivWithinAt f₀ (f₁ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h0cI hD01 h1cI
  have hD1all : ∀ x ∈ I, HasDerivWithinAt f₁ (f₂ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h1cI hD12 h2cI
  have hD2all : ∀ x ∈ I, HasDerivWithinAt f₂ (f₃ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h2cI hD23 h3cI
  have hC0₀ : ContDiffOn ℝ 0 f₀ I := contDiffOn_zero.mpr h0cI
  have hC0₁ : ContDiffOn ℝ 0 f₁ I := contDiffOn_zero.mpr h1cI
  have hC0₂ : ContDiffOn ℝ 0 f₂ I := contDiffOn_zero.mpr h2cI
  have hC0₃ : ContDiffOn ℝ 0 f₃ I := contDiffOn_zero.mpr h3cI
  have hC1₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₀ hD0all hC0₁
  have hC1₁ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₁ hD1all hC0₂
  have hC1₂ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₂ hD2all hC0₃
  have hC2₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC1₀ hD0all hC1₁
  have hC2₁ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC1₁ hD1all hC1₂
  have hC3₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC2₀ hD0all hC2₁
  have he1 : ∀ x ∈ I, iteratedDerivWithin 1 f₀ I x = f₁ x := by
    intro x hx
    rw [iteratedDerivWithin_one]
    exact (hD0all x hx).derivWithin (hu x hx)
  have he2 : ∀ x ∈ I, iteratedDerivWithin 2 f₀ I x = f₂ x := by
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr he1 (he1 x hx)]
    exact (hD1all x hx).derivWithin (hu x hx)
  have he3 : ∀ x ∈ I, iteratedDerivWithin 3 f₀ I x = f₃ x := by
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr he2 (he2 x hx)]
    exact (hD2all x hx).derivWithin (hu x hx)
  have hderiv : ∀ y ∈ uIoo p q, |iteratedDeriv 3 f₀ y| ≤ C := by
    intro y hy
    have hyI : y ∈ I := uIoo_subset_uIcc_self hy
    have hyInt : y ∈ interior I := by
      change y ∈ interior (Icc (min p q) (max p q))
      rwa [interior_Icc]
    have hAt : ContDiffAt ℝ 3 f₀ y := hC3₀.contDiffAt (mem_interior_iff_mem_nhds.mp hyInt)
    rw [← iteratedDerivWithin_eq_iteratedDeriv hu hAt hyI, he3 y hyI]
    exact hC y (hsub hyI)
  have hbound := taylor_lagrange_abs_bound (n := 2) hC3₀ hderiv
  rw [taylor_two_eval, he1 p left_mem_uIcc, he2 p left_mem_uIcc] at hbound
  norm_num only [Nat.factorial] at hbound
  simp only [f₀, f₁, f₂, p, q] at hbound ⊢
  convert hbound using 1 <;> ring

theorem finalSide_taylor1_primitive
    (i4 : SecondBarrierInputsC4 P φm φp p₀ E) {side : Side}
    {F₀ F₁ F₂ : Field} {t s ξ C : ℝ}
    (h0c : ContinuousOn (fun x => F₀ x t) (sideInterval P side t))
    (h1c : ContinuousOn (fun x => F₁ x t) (sideInterval P side t))
    (h2c : ContinuousOn (fun x => F₂ x t) (sideInterval P side t))
    (h01 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₀ y t) (F₁ x t) x)
    (h12 : ∀ x ∈ interior (sideInterval P side t),
      HasDerivAt (fun y => F₁ y t) (F₂ x t) x)
    (hC : ∀ x ∈ sideInterval P side t, |F₂ x t| ≤ C)
    (hq : P.x0 t + s * ξ ∈ sideInterval P side t) :
    |F₀ (P.x0 t + s * ξ) t - (F₀ (P.x0 t) t + (s * ξ) * F₁ (P.x0 t) t)| ≤
      C * |s * ξ| ^ 2 / 2 := by
  let p := P.x0 t
  let q := P.x0 t + s * ξ
  let I := uIcc p q
  have hp : p ∈ sideInterval P side t :=
    x0_mem_sideInterval (i4.toInputs.h.geometry.interface_inside t)
  have hsub : I ⊆ sideInterval P side t := by
    have h := (sideInterval_convex (P := P) side t).segment_subset hp hq
    simpa only [I, segment_eq_uIcc] using h
  by_cases hpq : p = q
  · have hz : s * ξ = 0 := by dsimp [q] at hpq; linarith
    simp [hz]
  let f₀ := fun x => F₀ x t
  let f₁ := fun x => F₁ x t
  let f₂ := fun x => F₂ x t
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_uIcc hpq
  have hmin : min p q < max p q := min_lt_max.mpr hpq
  have h0cI : ContinuousOn f₀ I := h0c.mono hsub
  have h1cI : ContinuousOn f₁ I := h1c.mono hsub
  have h2cI : ContinuousOn f₂ I := h2c.mono hsub
  have hD01 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₀ (f₁ x) x := by
    intro x hx
    apply h01 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD12 : ∀ x ∈ Ioo (min p q) (max p q), HasDerivAt f₁ (f₂ x) x := by
    intro x hx
    apply h12 x
    apply interior_mono hsub
    change x ∈ interior (Icc (min p q) (max p q))
    rwa [interior_Icc]
  have hD0all : ∀ x ∈ I, HasDerivWithinAt f₀ (f₁ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h0cI hD01 h1cI
  have hD1all : ∀ x ∈ I, HasDerivWithinAt f₁ (f₂ x) I x :=
    hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hmin h1cI hD12 h2cI
  have hC0₀ : ContDiffOn ℝ 0 f₀ I := contDiffOn_zero.mpr h0cI
  have hC0₁ : ContDiffOn ℝ 0 f₁ I := contDiffOn_zero.mpr h1cI
  have hC0₂ : ContDiffOn ℝ 0 f₂ I := contDiffOn_zero.mpr h2cI
  have hC1₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₀ hD0all hC0₁
  have hC1₁ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC0₁ hD1all hC0₂
  have hC2₀ := finalContDiffOn_succ_of_hasDerivWithinAt hu hC1₀ hD0all hC1₁
  have he1 : ∀ x ∈ I, iteratedDerivWithin 1 f₀ I x = f₁ x := by
    intro x hx
    rw [iteratedDerivWithin_one]
    exact (hD0all x hx).derivWithin (hu x hx)
  have he2 : ∀ x ∈ I, iteratedDerivWithin 2 f₀ I x = f₂ x := by
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr he1 (he1 x hx)]
    exact (hD1all x hx).derivWithin (hu x hx)
  have hderiv : ∀ y ∈ uIoo p q, |iteratedDeriv 2 f₀ y| ≤ C := by
    intro y hy
    have hyI : y ∈ I := uIoo_subset_uIcc_self hy
    have hyInt : y ∈ interior I := by
      change y ∈ interior (Icc (min p q) (max p q))
      rwa [interior_Icc]
    have hAt : ContDiffAt ℝ 2 f₀ y := hC2₀.contDiffAt (mem_interior_iff_mem_nhds.mp hyInt)
    rw [← iteratedDerivWithin_eq_iteratedDeriv hu hAt hyI, he2 y hyI]
    exact hC y (hsub hyI)
  have hbound := taylor_lagrange_abs_bound (n := 1) hC2₀ hderiv
  rw [taylor_one_eval, he1 p left_mem_uIcc] at hbound
  norm_num only [Nat.factorial] at hbound
  simp only [f₀, f₁, p, q] at hbound ⊢
  convert hbound using 1 <;> ring

end Rev128SecondOrderBarrier
