/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Nagumo.FunctionBarriers
import SingularPerturbation.Nagumo.JumpComparison

/-! 由分段微分不等式和导跳条件构造解算子的上下障碍。 -/

open Real MeasureTheory Filter Set
open scoped Topology intervalIntegral

namespace DiplomTbvpCriterion

noncomputable def bvpSolDeriv (q : ℝ → ℝ) (u0 u1 : ℝ) (x : ℝ) : ℝ :=
  (u1 - u0) + (∫ s in (0 : ℝ)..x, q s) - (∫ s in (0 : ℝ)..1, (1 - s) * q s)

theorem bvpSolDeriv_continuous (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 : ℝ) :
    Continuous (bvpSolDeriv q u0 u1) := by
  unfold bvpSolDeriv
  have h1 : Continuous (fun x : ℝ => ∫ s in (0 : ℝ)..x, q s) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hq.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  exact (continuous_const.add h1).sub continuous_const

theorem bvpSol_hasDerivAt_deriv (q : ℝ → ℝ) (hq : ContinuousOn q (Set.Icc (0:ℝ) 1))
    (u0 u1 : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (DiplomP2q.bvpSol q u0 u1) (bvpSolDeriv q u0 u1 x) x :=
  DiplomP2sec.bvpSol_deriv_on q hq u0 u1 x hx

theorem bvpSolDeriv_hasDerivAt (q : ℝ → ℝ) (hq : Continuous q) (u0 u1 : ℝ) (x : ℝ) :
    HasDerivAt (bvpSolDeriv q u0 u1) (q x) x := by
  unfold bvpSolDeriv
  have h1 : HasDerivAt (fun y : ℝ => ∫ s in (0 : ℝ)..y, q s) (q x) x :=
    (hq.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hconst : HasDerivAt (fun _ : ℝ => (∫ s in (0 : ℝ)..1, (1 - s) * q s)) 0 x :=
    hasDerivAt_const _ _
  have h := ((hasDerivAt_const (x := x) (c := u1 - u0)).add h1).sub hconst
  convert h using 1
  ring

theorem lower_solution_le_Tbvp
    (q α : ℝ → ℝ) (hq : Continuous q) (hα : Continuous α)
    (u0 u1 : ℝ) (αL αL2 αR αR2 : ℝ → ℝ) (t₀ : ℝ)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hα0 : α 0 ≤ u0) (hα1 : α 1 ≤ u1)
    (hαL : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt α (αL x) x)
    (hαL2 : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt αL (αL2 x) x)
    (hαR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt α (αR x) x)
    (hαR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt αR (αR2 x) x)
    (hineqL : ∀ x ∈ Set.Ioo 0 t₀, q (α x) ≤ αL2 x)
    (hineqR : ∀ x ∈ Set.Ioo t₀ 1, q (α x) ≤ αR2 x)
    (hαcontL : ContinuousOn αL (Set.Icc 0 t₀))
    (hαcontR : ContinuousOn αR (Set.Icc t₀ 1))
    (hαLt : HasDerivWithinAt α (αL t₀) (Set.Iio t₀) t₀)
    (hαRt : HasDerivWithinAt α (αR t₀) (Set.Ioi t₀) t₀)
    (hjump : αL t₀ ≤ αR t₀) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x := by
  have hsrc : Continuous (DiplomP2iter.src q α) := hq.comp hα
  have hyfun : DiplomP2iter.Tbvp q u0 u1 α
      = fun x => DiplomP2q.bvpSol (DiplomP2iter.src q α) u0 u1 x := rfl
  have hy0 : DiplomP2iter.Tbvp q u0 u1 α 0 = u0 := by
    rw [hyfun]
    exact DiplomP2q.bvpSol_zero (DiplomP2iter.src q α) u0 u1
  have hy1 : DiplomP2iter.Tbvp q u0 u1 α 1 = u1 := by
    rw [hyfun]
    exact DiplomP2sec.bvpSol_one_on (DiplomP2iter.src q α) hsrc.continuousOn u0 u1
  have hderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (DiplomP2iter.Tbvp q u0 u1 α)
        (bvpSolDeriv (DiplomP2iter.src q α) u0 u1 x) x := by
    intro x hx
    rw [hyfun]
    exact bvpSol_hasDerivAt_deriv (DiplomP2iter.src q α) hsrc.continuousOn u0 u1 x hx
  exact DiplomPiecewiseBarrier.lower_solution_le_solution
    q (DiplomP2iter.Tbvp q u0 u1 α) α αL αL2 αR αR2
    (bvpSolDeriv (DiplomP2iter.src q α) u0 u1)
    (bvpSolDeriv (DiplomP2iter.src q α) u0 u1)
    t₀ ht₀0 ht₀1
    ((DiplomP2iter.Tbvp_continuous q hq u0 u1 α hα).continuousOn)
    hα.continuousOn
    (by rw [hy0]; exact hα0)
    (by rw [hy1]; exact hα1)
    (fun x hx => hderiv x ⟨hx.1, hx.2.trans ht₀1⟩)
    (fun x _ => by
      simpa [DiplomP2iter.src] using
        (bvpSolDeriv_hasDerivAt (DiplomP2iter.src q α) hsrc u0 u1 x))
    (fun x hx => hderiv x ⟨ht₀0.trans hx.1, hx.2⟩)
    (fun x _ => by
      simpa [DiplomP2iter.src] using
        (bvpSolDeriv_hasDerivAt (DiplomP2iter.src q α) hsrc u0 u1 x))
    hαL hαL2 hαR hαR2
    (fun x hx => by simpa [DiplomP2iter.src] using hineqL x hx)
    (fun x hx => by simpa [DiplomP2iter.src] using hineqR x hx)
    ((bvpSolDeriv_continuous (DiplomP2iter.src q α) hsrc u0 u1).continuousOn)
    ((bvpSolDeriv_continuous (DiplomP2iter.src q α) hsrc u0 u1).continuousOn)
    hαcontL hαcontR
    ((hderiv t₀ ⟨ht₀0, ht₀1⟩).hasDerivWithinAt)
    ((hderiv t₀ ⟨ht₀0, ht₀1⟩).hasDerivWithinAt)
    hαLt hαRt
    (sub_le_sub_left hjump _)

theorem upper_solution_ge_Tbvp
    (q β : ℝ → ℝ) (hq : Continuous q) (hβ : Continuous β)
    (u0 u1 : ℝ) (βL βL2 βR βR2 : ℝ → ℝ) (t₀ : ℝ)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hu0 : u0 ≤ β 0) (hu1 : u1 ≤ β 1)
    (hβL : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt β (βL x) x)
    (hβL2 : ∀ x ∈ Set.Ioo 0 t₀, HasDerivAt βL (βL2 x) x)
    (hβR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt β (βR x) x)
    (hβR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt βR (βR2 x) x)
    (hineqL : ∀ x ∈ Set.Ioo 0 t₀, βL2 x ≤ q (β x))
    (hineqR : ∀ x ∈ Set.Ioo t₀ 1, βR2 x ≤ q (β x))
    (hβcontL : ContinuousOn βL (Set.Icc 0 t₀))
    (hβcontR : ContinuousOn βR (Set.Icc t₀ 1))
    (hβLt : HasDerivWithinAt β (βL t₀) (Set.Iio t₀) t₀)
    (hβRt : HasDerivWithinAt β (βR t₀) (Set.Ioi t₀) t₀)
    (hjump : βR t₀ ≤ βL t₀) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x := by
  have hsrc : Continuous (DiplomP2iter.src q β) := hq.comp hβ
  have hyfun : DiplomP2iter.Tbvp q u0 u1 β
      = fun x => DiplomP2q.bvpSol (DiplomP2iter.src q β) u0 u1 x := rfl
  have hy0 : DiplomP2iter.Tbvp q u0 u1 β 0 = u0 := by
    rw [hyfun]
    exact DiplomP2q.bvpSol_zero (DiplomP2iter.src q β) u0 u1
  have hy1 : DiplomP2iter.Tbvp q u0 u1 β 1 = u1 := by
    rw [hyfun]
    exact DiplomP2sec.bvpSol_one_on (DiplomP2iter.src q β) hsrc.continuousOn u0 u1
  have hderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (DiplomP2iter.Tbvp q u0 u1 β)
        (bvpSolDeriv (DiplomP2iter.src q β) u0 u1 x) x := by
    intro x hx
    rw [hyfun]
    exact bvpSol_hasDerivAt_deriv (DiplomP2iter.src q β) hsrc.continuousOn u0 u1 x hx
  exact DiplomPiecewiseBarrier.upper_solution_ge_solution
    q (DiplomP2iter.Tbvp q u0 u1 β) β βL βL2 βR βR2
    (bvpSolDeriv (DiplomP2iter.src q β) u0 u1)
    (bvpSolDeriv (DiplomP2iter.src q β) u0 u1)
    t₀ ht₀0 ht₀1
    ((DiplomP2iter.Tbvp_continuous q hq u0 u1 β hβ).continuousOn)
    hβ.continuousOn
    (by rw [hy0]; exact hu0)
    (by rw [hy1]; exact hu1)
    (fun x hx => hderiv x ⟨hx.1, hx.2.trans ht₀1⟩)
    (fun x _ => by
      simpa [DiplomP2iter.src] using
        (bvpSolDeriv_hasDerivAt (DiplomP2iter.src q β) hsrc u0 u1 x))
    (fun x hx => hderiv x ⟨ht₀0.trans hx.1, hx.2⟩)
    (fun x _ => by
      simpa [DiplomP2iter.src] using
        (bvpSolDeriv_hasDerivAt (DiplomP2iter.src q β) hsrc u0 u1 x))
    hβL hβL2 hβR hβR2
    (fun x hx => by simpa [DiplomP2iter.src] using hineqL x hx)
    (fun x hx => by simpa [DiplomP2iter.src] using hineqR x hx)
    ((bvpSolDeriv_continuous (DiplomP2iter.src q β) hsrc u0 u1).continuousOn)
    ((bvpSolDeriv_continuous (DiplomP2iter.src q β) hsrc u0 u1).continuousOn)
    hβcontL hβcontR
    ((hderiv t₀ ⟨ht₀0, ht₀1⟩).hasDerivWithinAt)
    ((hderiv t₀ ⟨ht₀0, ht₀1⟩).hasDerivWithinAt)
    hβLt hβRt
    (sub_le_sub_right hjump _)

end DiplomTbvpCriterion

namespace DiplomJumpNagumo

theorem nagumo_jump_end_to_end
    (q α β : ℝ → ℝ) (hq : Continuous q) (hanti : Antitone q)
    (u0 u1 a b M t₀ : ℝ)
    (αL αL2 αR αR2 βL βL2 βR βR2 : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hab : a ≤ b)
    (hαa : ∀ y ∈ Set.Icc (0:ℝ) 1, a ≤ α y)
    (hβb : ∀ y ∈ Set.Icc (0:ℝ) 1, β y ≤ b)
    (hMb : ∀ z ∈ Set.Icc a b, |q z| ≤ M)
    (hαβ : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ β x)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hα0 : α 0 ≤ u0) (hα1 : α 1 ≤ u1)
    (hαL : ∀ x ∈ Set.Ioo (0:ℝ) t₀, HasDerivAt α (αL x) x)
    (hαL2 : ∀ x ∈ Set.Ioo (0:ℝ) t₀, HasDerivAt αL (αL2 x) x)
    (hαR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt α (αR x) x)
    (hαR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt αR (αR2 x) x)
    (hαineqL : ∀ x ∈ Set.Ioo (0:ℝ) t₀, q (α x) ≤ αL2 x)
    (hαineqR : ∀ x ∈ Set.Ioo t₀ 1, q (α x) ≤ αR2 x)
    (hαcontL : ContinuousOn αL (Set.Icc 0 t₀))
    (hαcontR : ContinuousOn αR (Set.Icc t₀ 1))
    (hαLt : HasDerivWithinAt α (αL t₀) (Set.Iio t₀) t₀)
    (hαRt : HasDerivWithinAt α (αR t₀) (Set.Ioi t₀) t₀)
    (hαjump : αL t₀ ≤ αR t₀)
    (hu0 : u0 ≤ β 0) (hu1 : u1 ≤ β 1)
    (hβL : ∀ x ∈ Set.Ioo (0:ℝ) t₀, HasDerivAt β (βL x) x)
    (hβL2 : ∀ x ∈ Set.Ioo (0:ℝ) t₀, HasDerivAt βL (βL2 x) x)
    (hβR : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt β (βR x) x)
    (hβR2 : ∀ x ∈ Set.Ioo t₀ 1, HasDerivAt βR (βR2 x) x)
    (hβineqL : ∀ x ∈ Set.Ioo (0:ℝ) t₀, βL2 x ≤ q (β x))
    (hβineqR : ∀ x ∈ Set.Ioo t₀ 1, βR2 x ≤ q (β x))
    (hβcontL : ContinuousOn βL (Set.Icc 0 t₀))
    (hβcontR : ContinuousOn βR (Set.Icc t₀ 1))
    (hβLt : HasDerivWithinAt β (βL t₀) (Set.Iio t₀) t₀)
    (hβRt : HasDerivWithinAt β (βR t₀) (Set.Ioi t₀) t₀)
    (hβjump : βR t₀ ≤ βL t₀) :
    ∃ u : ℝ → ℝ, u 0 = u0 ∧ u 1 = u1 ∧
      ContinuousOn u (Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (deriv u) (q (u x)) x) := by
  have hsub : ∀ x ∈ Set.Icc (0:ℝ) 1, α x ≤ DiplomP2iter.Tbvp q u0 u1 α x :=
    DiplomTbvpCriterion.lower_solution_le_Tbvp q α hq hα u0 u1
      αL αL2 αR αR2 t₀ ht₀0 ht₀1 hα0 hα1
      hαL hαL2 hαR hαR2 hαineqL hαineqR hαcontL hαcontR hαLt hαRt hαjump
  have hsup : ∀ x ∈ Set.Icc (0:ℝ) 1, DiplomP2iter.Tbvp q u0 u1 β x ≤ β x :=
    DiplomTbvpCriterion.upper_solution_ge_Tbvp q β hq hβ u0 u1
      βL βL2 βR βR2 t₀ ht₀0 ht₀1 hu0 hu1
      hβL hβL2 hβR hβR2 hβineqL hβineqR hβcontL hβcontR hβLt hβRt hβjump
  exact DiplomP2monoFun.nagumo_monotone_end_to_end_fun q hq hanti u0 u1 a b M α β
    hα hβ hab hαa hβb hMb hsub hsup hαβ

end DiplomJumpNagumo
