import SingularPerturbation.Archive.Equations
import SingularPerturbation.Branches.ClosedMaximum
import SingularPerturbation.MathlibBridge
import SingularPerturbation.Physical

open Set Classical MeasureTheory
open scoped Topology intervalIntegral

namespace Diplom
open scoped Interval
noncomputable def rootPotential (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x u : ℝ) : ℝ :=
  ∫ s in (φ x)..u, f s x 0
theorem rootPotential_self (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    rootPotential f φ x (φ x) = 0 :=
  intervalIntegral.integral_same
theorem rootPotential_hasDerivAt (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x u : ℝ)
    (hf : Continuous (fun s => f s x 0)) :
    HasDerivAt (rootPotential f φ x) (f u x 0) u := by
  unfold rootPotential
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (φ x) u)
    (hf.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 u))
    hf.continuousAt
theorem root_of_potential_nonneg (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ)
    (hf : Continuous (fun s => f s x 0))
    (hnn : ∀ u, 0 ≤ rootPotential f φ x u) :
    f (φ x) x 0 = 0 := by
  have hmin : IsLocalMin (rootPotential f φ x) (φ x) := by
    refine Filter.Eventually.of_forall ?_
    intro u
    rw [rootPotential_self]
    exact hnn u
  have hderiv := rootPotential_hasDerivAt f φ x (φ x) hf
  exact IsLocalMin.hasDerivAt_eq_zero hmin hderiv
theorem root_of_potential_pos (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ)
    (hf : Continuous (fun s => f s x 0))
    (hpos : ∀ u, u ≠ φ x → 0 < rootPotential f φ x u) :
    f (φ x) x 0 = 0 :=
  root_of_potential_nonneg f φ x hf (fun u => by
    by_cases h : u = φ x
    · subst h; rw [rootPotential_self]
    · exact le_of_lt (hpos u h))
theorem layer_energy_identity (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) (y y' : ℝ → ℝ)
    (hf : ∀ u, HasDerivAt (rootPotential f φ x) (f u x 0) u)
    (hy : ∀ ξ, HasDerivAt y (y' ξ) ξ)
    (hy' : ∀ ξ, HasDerivAt y' (f (y ξ) x 0) ξ) :
    ∀ ξ, HasDerivAt (fun ξ => (1 / 2) * (y' ξ) ^ 2 - rootPotential f φ x (y ξ)) 0 ξ := by
  intro ξ
  have h1 : HasDerivAt (fun ξ => (y' ξ) ^ 2) (2 * y' ξ ^ (2 - 1) * f (y ξ) x 0) ξ :=
    (hy' ξ).pow 2
  have h2 : HasDerivAt (fun ξ => (1 / 2) * (y' ξ) ^ 2)
      ((1 / 2) * (2 * y' ξ ^ (2 - 1) * f (y ξ) x 0)) ξ :=
    h1.const_mul (1 / 2)
  have h3 : HasDerivAt (fun ξ => rootPotential f φ x (y ξ)) (f (y ξ) x 0 * y' ξ) ξ :=
    (hf (y ξ)).comp ξ (hy ξ)
  have h := h2.sub h3
  convert h using 1
  ring
end Diplom
namespace Diplom
open scoped Topology
open Filter
noncomputable def expDecaySolution (y₀ μ t : ℝ) : ℝ :=
  y₀ * Real.exp (-(μ * t))
theorem eq_solution_of_hasDerivAt (y : ℝ → ℝ) (μ : ℝ)
    (hy : ∀ t, HasDerivAt y (-(μ * y t)) t) :
    ∀ t, y t = y 0 * Real.exp (-(μ * t)) := by
  set g : ℝ → ℝ := fun t => y t * Real.exp (μ * t) with hg
  have hgderiv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt y (-(μ * y t)) t := hy t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      have h := (Real.hasDerivAt_exp (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)
      have hfun : (Real.exp ∘ fun s : ℝ => μ * s) = fun s => Real.exp (μ * s) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    have h := h1.mul h2
    convert h using 1
    ring
  have hconst : ∀ a b, g a = g b :=
    is_const_of_deriv_eq_zero (fun t => (hgderiv t).differentiableAt)
      (fun t => (hgderiv t).deriv)
  intro t
  have h := hconst t 0
  have hg0 : g 0 = y 0 := by
    simp [hg]
  have hgt : y t * Real.exp (μ * t) = y 0 := by
    rw [← hg0]
    exact h
  have hne : Real.exp (μ * t) ≠ 0 := Real.exp_ne_zero _
  have ht : y t = y 0 / Real.exp (μ * t) := by
    rw [eq_div_iff hne]
    exact hgt
  rw [ht, Real.exp_neg]
  ring
theorem exp_decay_bound (y : ℝ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hy : ∀ t, HasDerivAt y (-(μ * y t)) t) {t : ℝ} (ht : 0 ≤ t) :
    |y t| ≤ |y 0| := by
  rw [eq_solution_of_hasDerivAt y μ hy t, abs_mul]
  rw [abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (-(μ * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc |y 0| * Real.exp (-(μ * t)) ≤ |y 0| * 1 := by
        apply mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
    _ = |y 0| := mul_one _
theorem lyapunov_stable (μ : ℝ) (hμ : 0 < μ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (y : ℝ → ℝ), |y 0| < δ →
      (∀ t, HasDerivAt y (-(μ * y t)) t) → ∀ t, 0 ≤ t → |y t| < ε := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy0 hy t ht
  exact lt_of_le_of_lt (exp_decay_bound y μ hμ hy ht) hy0
theorem asymptotic_stable_of_mu_pos (y : ℝ → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hy : ∀ t, HasDerivAt y (-(μ * y t)) t) :
    Tendsto y atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => -(μ * t)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (-b / μ)] with t ht
    have h1 : -b ≤ t * μ := (div_le_iff₀ hμ).mp ht
    nlinarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(μ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hfun : y = fun t => y 0 * Real.exp (-(μ * t)) := by
    funext t
    exact eq_solution_of_hasDerivAt y μ hy t
  rw [hfun]
  simpa using hexp.const_mul (y 0)
end Diplom
namespace Diplom
open scoped Topology
open Filter
theorem layer_energy_zero (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) (y y' : ℝ → ℝ)
    (hF : ∀ u, HasDerivAt (rootPotential f φ x) (f u x 0) u)
    (hy : ∀ ξ, HasDerivAt y (y' ξ) ξ)
    (hy' : ∀ ξ, HasDerivAt y' (f (y ξ) x 0) ξ)
    (hy_lim : Tendsto y atTop (𝓝 (φ x)))
    (hy'_lim : Tendsto y' atTop (𝓝 0))
    (hFcont : ContinuousAt (rootPotential f φ x) (φ x)) :
    ∀ ξ, (1 / 2) * (y' ξ) ^ 2 - rootPotential f φ x (y ξ)
      = - rootPotential f φ x (φ x) := by
  have hE := layer_energy_identity f φ x y y' hF hy hy'
  have hconst : ∀ a b, (1 / 2) * (y' a) ^ 2 - rootPotential f φ x (y a)
      = (1 / 2) * (y' b) ^ 2 - rootPotential f φ x (y b) :=
    is_const_of_deriv_eq_zero (fun ξ => (hE ξ).differentiableAt) (fun ξ => (hE ξ).deriv)
  intro ξ
  have h1 : Tendsto (fun ξ => (1 / 2) * (y' ξ) ^ 2) atTop (𝓝 ((1 / 2) * (0 : ℝ) ^ 2)) :=
    (hy'_lim.pow 2).const_mul (1 / 2)
  have h2 : Tendsto (fun ξ => rootPotential f φ x (y ξ)) atTop
      (𝓝 (rootPotential f φ x (φ x))) :=
    hFcont.tendsto.comp hy_lim
  have hlim : Tendsto (fun ξ => (1 / 2) * (y' ξ) ^ 2 - rootPotential f φ x (y ξ)) atTop
      (𝓝 ((1 / 2) * (0 : ℝ) ^ 2 - rootPotential f φ x (φ x))) :=
    h1.sub h2
  have hEconst : (fun s : ℝ => (1 / 2) * (y' s) ^ 2 - rootPotential f φ x (y s))
      = fun _ => ((1 / 2) * (y' ξ) ^ 2 - rootPotential f φ x (y ξ)) := by
    funext s
    exact hconst s ξ
  have huniq := tendsto_nhds_unique (by rw [hEconst]; exact tendsto_const_nhds) hlim
  rw [huniq]
  ring
theorem layer_exponential_decay (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ)
    (p p' : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hp : ∀ ξ, HasDerivAt p (p' ξ) ξ)
    (henergy : ∀ ξ, (1 / 2) * (p' ξ) ^ 2
      = rootPotential f φ x (φ x + p ξ) - rootPotential f φ x (φ x))
    (hquad : ∀ u, φ x ≤ u →
      rootPotential f φ x (φ x) + c * (u - φ x) ^ 2 ≤ rootPotential f φ x u)
    (hpos : ∀ ξ, 0 ≤ ξ → 0 ≤ p ξ)
    (hsign : ∀ ξ, 0 ≤ ξ → p' ξ ≤ 0) :
    ∀ ξ, 0 ≤ ξ → p ξ ≤ p 0 * Real.exp (-(Real.sqrt (2 * c) * ξ)) := by
  set μ : ℝ := Real.sqrt (2 * c) with hμ
  have hμpos : 0 < μ := by
    rw [hμ]
    exact Real.sqrt_pos.mpr (by linarith)

  have hsq : ∀ ξ, 0 ≤ ξ → (p' ξ) ^ 2 ≥ 2 * c * (p ξ) ^ 2 := by
    intro ξ hξ
    have h1 := henergy ξ
    have h2 := hquad (φ x + p ξ) (by linarith [hpos ξ hξ])
    nlinarith

  have hp'le : ∀ ξ, 0 ≤ ξ → μ * p ξ ≤ -p' ξ := by
    intro ξ hξ
    have h1 := hsq ξ hξ
    have hp0 := hpos ξ hξ
    have h3 : Real.sqrt (2 * c) * p ξ ≤ |p' ξ| := by
      have hnonneg : 0 ≤ Real.sqrt (2 * c) * p ξ :=
        mul_nonneg (Real.sqrt_nonneg _) hp0
      have hsq' : (Real.sqrt (2 * c) * p ξ) ^ 2 ≤ (p' ξ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * c by linarith)]
        nlinarith [h1]
      have h := (sq_le_sq.mp hsq')
      rwa [abs_of_nonneg hnonneg] at h
    have h4 : |p' ξ| = -p' ξ := abs_of_nonpos (hsign ξ hξ)
    calc μ * p ξ = Real.sqrt (2 * c) * p ξ := by rw [hμ]
      _ ≤ |p' ξ| := h3
      _ = -p' ξ := h4

  have hqderiv : ∀ ξ, HasDerivAt (fun ξ => p ξ * Real.exp (μ * ξ))
      ((p' ξ + μ * p ξ) * Real.exp (μ * ξ)) ξ := by
    intro ξ
    have h1 := hp ξ
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (μ * s)) (μ * Real.exp (μ * ξ)) ξ := by
      have h := (Real.hasDerivAt_exp (μ * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul μ)
      have hfun : (Real.exp ∘ fun s : ℝ => μ * s) = fun s => Real.exp (μ * s) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    have h := h1.mul h2
    convert h using 1
    ring
  have hmono : ∀ ξ, 0 ≤ ξ → p ξ * Real.exp (μ * ξ) ≤ p 0 := by
    intro t ht
    have hanti : AntitoneOn (fun u => p u * Real.exp (μ * u)) (Set.Ici (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      · intro u hu
        exact (hqderiv u).continuousAt.continuousWithinAt
      · intro u hu
        exact (hqderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : (0 : ℝ) < u := by
          rw [interior_Ici] at hu
          exact hu
        have hder := (hqderiv u).deriv
        rw [hder]
        have : p' u + μ * p u ≤ 0 := by linarith [hp'le u (le_of_lt hu')]
        exact mul_nonpos_of_nonpos_of_nonneg this (le_of_lt (Real.exp_pos _))
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have h0 : p 0 * Real.exp (μ * 0) = p 0 := by simp
    calc p t * Real.exp (μ * t) ≤ p 0 * Real.exp (μ * 0) := h
      _ = p 0 := h0
  intro ξ hξ
  have h1 := hmono ξ hξ
  have hexp : 0 < Real.exp (μ * ξ) := Real.exp_pos _

  have h2 : p ξ ≤ p 0 * Real.exp (-(μ * ξ)) := by
    have h3 : p ξ ≤ p 0 / Real.exp (μ * ξ) := by
      rw [le_div_iff₀ hexp]
      exact h1
    calc p ξ ≤ p 0 / Real.exp (μ * ξ) := h3
      _ = p 0 * Real.exp (-(μ * ξ)) := by
          rw [Real.exp_neg]
          field_simp
  rw [hμ] at h2
  exact h2
end Diplom
namespace Diplom
open scoped Topology
open Filter
noncomputable def compositeApprox (φ : ℝ → ℝ) (Pl Pr : ℝ → ℝ) (a b ε x : ℝ) : ℝ :=
  φ x + Pl ((x - a) / ε) + Pr ((b - x) / ε)
theorem compositeApprox_apply (φ : ℝ → ℝ) (Pl Pr : ℝ → ℝ) (a b ε x : ℝ) :
    compositeApprox φ Pl Pr a b ε x = φ x + Pl ((x - a) / ε) + Pr ((b - x) / ε) := rfl
theorem compositeApprox_left (φ : ℝ → ℝ) (Pl Pr : ℝ → ℝ) (a b ε : ℝ) (_hε : ε ≠ 0) :
    compositeApprox φ Pl Pr a b ε a = φ a + Pl 0 + Pr ((b - a) / ε) := by
  unfold compositeApprox
  rw [sub_self, zero_div]
theorem compositeApprox_right (φ : ℝ → ℝ) (Pl Pr : ℝ → ℝ) (a b ε : ℝ) (_hε : ε ≠ 0) :
    compositeApprox φ Pl Pr a b ε b = φ b + Pl ((b - a) / ε) + Pr 0 := by
  unfold compositeApprox
  rw [sub_self, zero_div]
theorem compositeApprox_left_error (φ : ℝ → ℝ) (Pl Pr : ℝ → ℝ) (a b ε K lam ya : ℝ)
    (hε : 0 < ε) (hab : a ≤ b) (hPl0 : Pl 0 = ya - φ a)
    (hPr : ∀ ξ, 0 ≤ ξ → |Pr ξ| ≤ K * Real.exp (-(lam * ξ))) :
    |compositeApprox φ Pl Pr a b ε a - ya| ≤ K * Real.exp (-(lam * ((b - a) / ε))) := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  rw [compositeApprox_left φ Pl Pr a b ε hεne, hPl0]
  have hξ : 0 ≤ (b - a) / ε := div_nonneg (by linarith) hε.le
  have h := hPr ((b - a) / ε) hξ
  have heq : φ a + (ya - φ a) + Pr ((b - a) / ε) - ya = Pr ((b - a) / ε) := by ring
  rw [heq]
  exact h
theorem compositeApprox_right_error (φ : ℝ → ℝ) (Pl Pr : ℝ → ℝ) (a b ε K lam yb : ℝ)
    (hε : 0 < ε) (hab : a ≤ b) (hPr0 : Pr 0 = yb - φ b)
    (hPl : ∀ ξ, 0 ≤ ξ → |Pl ξ| ≤ K * Real.exp (-(lam * ξ))) :
    |compositeApprox φ Pl Pr a b ε b - yb| ≤ K * Real.exp (-(lam * ((b - a) / ε))) := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  rw [compositeApprox_right φ Pl Pr a b ε hεne, hPr0]
  have hξ : 0 ≤ (b - a) / ε := div_nonneg (by linarith) hε.le
  have h := hPl ((b - a) / ε) hξ
  have heq : φ b + Pl ((b - a) / ε) + (yb - φ b) - yb = Pl ((b - a) / ε) := by ring
  rw [heq]
  exact h
theorem layer_hasDerivAt (P P' : ℝ → ℝ) (a ε x : ℝ) (_hε : ε ≠ 0)
    (hP : ∀ ξ, HasDerivAt P (P' ξ) ξ) :
    HasDerivAt (fun z => P ((z - a) / ε)) (P' ((x - a) / ε) * (1 / ε)) x := by
  have hlin : HasDerivAt (fun z : ℝ => (z - a) / ε) (1 / ε) x := by
    have h1 : HasDerivAt (fun z : ℝ => z - a) 1 x := (hasDerivAt_id x).sub_const a
    simpa using h1.div_const ε
  exact (hP ((x - a) / ε)).comp x hlin
theorem layer_second_deriv (P P' P'' : ℝ → ℝ) (a ε x : ℝ) (hε : ε ≠ 0)
    (hP : ∀ ξ, HasDerivAt P (P' ξ) ξ) (hP' : ∀ ξ, HasDerivAt P' (P'' ξ) ξ) :
    deriv (fun y => deriv (fun z => P ((z - a) / ε)) y) x
      = P'' ((x - a) / ε) / ε ^ 2 := by
  have hderiv1 : (fun y => deriv (fun z => P ((z - a) / ε)) y)
      = fun y => P' ((y - a) / ε) * (1 / ε) := by
    funext y
    exact (layer_hasDerivAt P P' a ε y hε hP).deriv
  rw [hderiv1]
  have h2 : HasDerivAt (fun y => P' ((y - a) / ε) * (1 / ε))
      ((1 / ε) * (P'' ((x - a) / ε) * (1 / ε))) x := by
    have h := (layer_hasDerivAt P' P'' a ε x hε hP').const_mul (1 / ε)
    have hfun : (fun y => 1 / ε * P' ((y - a) / ε))
        = fun y => P' ((y - a) / ε) * (1 / ε) := by
      funext y
      ring
    rw [hfun] at h
    exact h
  rw [h2.deriv]
  field_simp
end Diplom
namespace Diplom
open scoped Topology
theorem hasDerivAt_quad (μ φ y : ℝ) :
    HasDerivAt (fun u : ℝ => (μ / 4) * (u - φ) ^ 2) ((μ / 2) * (y - φ)) y := by
  have hd : DifferentiableAt ℝ (fun u : ℝ => (μ / 4) * (u - φ) ^ 2) y := by
    fun_prop
  refine (hd.hasDerivAt).congr_deriv ?_
  have h1 : deriv (fun u : ℝ => (u - φ) ^ 2) y = 2 * (y - φ) := by
    rw [deriv_fun_pow (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s - φ) y)]
    norm_num
  have h2 : deriv (fun u : ℝ => (μ / 4) * (u - φ) ^ 2) y
      = (μ / 4) * deriv (fun u : ℝ => (u - φ) ^ 2) y :=
    deriv_const_mul (μ / 4) (by fun_prop : DifferentiableAt ℝ (fun u : ℝ => (u - φ) ^ 2) y)
  rw [h2, h1]
  ring
theorem rootPotential_quad_lower_right (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x μ δ : ℝ)
    (hfcont : Continuous (fun s => f s x 0))
    (hslope : ∀ v, φ x ≤ v → v ≤ φ x + δ → (μ / 2) * (v - φ x) ≤ f v x 0)
    {u : ℝ} (hu1 : φ x ≤ u) (hu2 : u ≤ φ x + δ) :
    (μ / 4) * (u - φ x) ^ 2 ≤ rootPotential f φ x u := by
  set G : ℝ → ℝ := fun v => rootPotential f φ x v - (μ / 4) * (v - φ x) ^ 2 with hG
  have hGderiv : ∀ v ∈ Set.Ioi (φ x), deriv G v = f v x 0 - (μ / 2) * (v - φ x) := by
    intro v _
    have h1 : HasDerivAt (fun u => rootPotential f φ x u) (f v x 0) v :=
      rootPotential_hasDerivAt f φ x v hfcont
    have h2 : HasDerivAt (fun u : ℝ => (μ / 4) * (u - φ x) ^ 2) ((μ / 2) * (v - φ x)) v :=
      hasDerivAt_quad μ (φ x) v
    exact (h1.sub h2).deriv
  have hmono : MonotoneOn G (Set.Icc (φ x) u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (φ x) u)
    · intro v hv
      have h1 : HasDerivAt (fun u => rootPotential f φ x u) (f v x 0) v :=
        rootPotential_hasDerivAt f φ x v hfcont
      have h2 : HasDerivAt (fun u : ℝ => (μ / 4) * (u - φ x) ^ 2) ((μ / 2) * (v - φ x)) v :=
        hasDerivAt_quad μ (φ x) v
      exact (h1.sub h2).differentiableAt.continuousAt.continuousWithinAt
    · intro v hv
      have h1 : HasDerivAt (fun u => rootPotential f φ x u) (f v x 0) v :=
        rootPotential_hasDerivAt f φ x v hfcont
      have h2 : HasDerivAt (fun u : ℝ => (μ / 4) * (u - φ x) ^ 2) ((μ / 2) * (v - φ x)) v :=
        hasDerivAt_quad μ (φ x) v
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [hGderiv v hv.1]
      have hs := hslope v (le_of_lt hv.1) (by linarith [hv.2, hu2])
      linarith
  have h := hmono (Set.left_mem_Icc.mpr hu1) (Set.right_mem_Icc.mpr hu1) hu1
  have hG0 : G (φ x) = 0 := by
    simp [hG, rootPotential_self, sub_self]
  rw [hG0] at h
  have h2 : 0 ≤ rootPotential f φ x u - (μ / 4) * (u - φ x) ^ 2 := by
    simpa [hG] using h
  linarith
theorem rootPotential_quad_lower_left (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x μ δ : ℝ)
    (hfcont : Continuous (fun s => f s x 0))
    (hslope : ∀ v, φ x - δ ≤ v → v ≤ φ x → f v x 0 ≤ (μ / 2) * (v - φ x))
    {u : ℝ} (hu1 : φ x - δ ≤ u) (hu2 : u ≤ φ x) :
    (μ / 4) * (u - φ x) ^ 2 ≤ rootPotential f φ x u := by
  set G : ℝ → ℝ := fun v => rootPotential f φ x v - (μ / 4) * (v - φ x) ^ 2 with hG
  have hGderiv : ∀ v ∈ Set.Ioi u, deriv G v = f v x 0 - (μ / 2) * (v - φ x) := by
    intro v _
    have h1 : HasDerivAt (fun u => rootPotential f φ x u) (f v x 0) v :=
      rootPotential_hasDerivAt f φ x v hfcont
    have h2 : HasDerivAt (fun u : ℝ => (μ / 4) * (u - φ x) ^ 2) ((μ / 2) * (v - φ x)) v :=
      hasDerivAt_quad μ (φ x) v
    exact (h1.sub h2).deriv
  have hanti : AntitoneOn G (Set.Icc u (φ x)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u (φ x))
    · intro v hv
      have h1 : HasDerivAt (fun u => rootPotential f φ x u) (f v x 0) v :=
        rootPotential_hasDerivAt f φ x v hfcont
      have h2 : HasDerivAt (fun u : ℝ => (μ / 4) * (u - φ x) ^ 2) ((μ / 2) * (v - φ x)) v :=
        hasDerivAt_quad μ (φ x) v
      exact (h1.sub h2).differentiableAt.continuousAt.continuousWithinAt
    · intro v hv
      have h1 : HasDerivAt (fun u => rootPotential f φ x u) (f v x 0) v :=
        rootPotential_hasDerivAt f φ x v hfcont
      have h2 : HasDerivAt (fun u : ℝ => (μ / 4) * (u - φ x) ^ 2) ((μ / 2) * (v - φ x)) v :=
        hasDerivAt_quad μ (φ x) v
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [hGderiv v hv.1]
      have hs := hslope v (by linarith [hu1, hv.1]) (le_of_lt hv.2)
      linarith
  have h := hanti (Set.left_mem_Icc.mpr hu2) (Set.right_mem_Icc.mpr hu2) hu2
  have hG0 : G (φ x) = 0 := by
    simp [hG, rootPotential_self, sub_self]
  rw [hG0] at h
  have h2 : 0 ≤ rootPotential f φ x u - (μ / 4) * (u - φ x) ^ 2 := by
    simpa [hG] using h
  linarith
end Diplom
namespace Diplom
open scoped Topology
theorem deriv_half_bound (g : ℝ → ℝ) (a μ : ℝ) (hμ : 0 < μ)
    (hg : HasDerivAt g μ a)
    (hgc : ContinuousAt (fun u => deriv g u) a) :
    ∃ δ > 0, ∀ u, |u - a| ≤ δ → μ / 2 ≤ deriv g u := by
  have hga : deriv g a = μ := hg.deriv
  have hε : 0 < μ / 2 := by linarith
  rw [Metric.continuousAt_iff] at hgc
  obtain ⟨δ, hδ, hball⟩ := hgc (μ / 2) hε
  refine ⟨δ / 2, by positivity, ?_⟩
  intro u hu
  have hu' : |u - a| < δ := lt_of_le_of_lt hu (by linarith)
  have hd : dist (deriv g u) (deriv g a) < μ / 2 := by
    apply hball
    rw [Real.dist_eq]
    exact hu'
  rw [Real.dist_eq, hga] at hd
  have h2 := abs_lt.mp hd
  linarith [h2.1]
theorem slope_lower_right (g : ℝ → ℝ) (a μ δ : ℝ)
    (hgc : ContinuousOn g (Set.Icc a (a + δ)))
    (hgd : ∀ u ∈ Set.Ioo a (a + δ), DifferentiableAt ℝ g u)
    (hslope : ∀ u, a ≤ u → u ≤ a + δ → μ / 2 ≤ deriv g u) :
    ∀ v, a ≤ v → v ≤ a + δ → (μ / 2) * (v - a) ≤ g v - g a := by
  intro v hv1 hv2
  rcases lt_or_eq_of_le hv1 with hlt | heq
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hlt
      (hgc.mono (Set.Icc_subset_Icc le_rfl hv2))
      (fun u hu => (hgd u ⟨hu.1, lt_of_lt_of_le hu.2 hv2⟩).differentiableWithinAt)
    have hc_slope : μ / 2 ≤ deriv g c :=
      hslope c (le_of_lt hc_mem.1) (by linarith [hc_mem.2, hv2])
    have hden : 0 < v - a := by linarith
    rw [hc_eq] at hc_slope
    rw [le_div_iff₀ hden] at hc_slope
    linarith
  · subst heq
    simp
theorem slope_upper_left (g : ℝ → ℝ) (a μ δ : ℝ)
    (hgc : ContinuousOn g (Set.Icc (a - δ) a))
    (hgd : ∀ u ∈ Set.Ioo (a - δ) a, DifferentiableAt ℝ g u)
    (hslope : ∀ u, a - δ ≤ u → u ≤ a → μ / 2 ≤ deriv g u) :
    ∀ v, a - δ ≤ v → v ≤ a → g v - g a ≤ (μ / 2) * (v - a) := by
  intro v hv1 hv2
  rcases lt_or_eq_of_le hv2 with hlt | heq
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hlt
      (hgc.mono (Set.Icc_subset_Icc hv1 le_rfl))
      (fun u hu => (hgd u ⟨by linarith [hv1, hu.1], hu.2⟩).differentiableWithinAt)
    have hc_slope : μ / 2 ≤ deriv g c :=
      hslope c (by linarith [hc_mem.1, hv1]) (le_of_lt hc_mem.2)
    have hden : 0 < a - v := by linarith
    rw [hc_eq] at hc_slope
    rw [le_div_iff₀ hden] at hc_slope
    linarith
  · subst heq
    simp
end Diplom
namespace Diplom
open scoped Topology
theorem hasDerivAt_sq (y : ℝ → ℝ) (y' : ℝ → ℝ) (t : ℝ)
    (hy : HasDerivAt y (y' t) t) :
    HasDerivAt (fun s => (y s) ^ 2) (2 * y t * y' t) t := by
  have := hy.pow 2
  convert this using 1
  ring
theorem gronwall_decay (E : ℝ → ℝ) (μ : ℝ) (_hμ : 0 < μ)
    (hEderiv : ∀ t, HasDerivAt E (deriv E t) t)
    (hineq : ∀ t, 0 ≤ t → deriv E t ≤ -μ * E t) :
    ∀ t, 0 ≤ t → E t ≤ E 0 * Real.exp (-(μ * t)) := by
  set F : ℝ → ℝ := fun t => E t * Real.exp (μ * t) with hF
  have hFderiv : ∀ t, HasDerivAt F (deriv E t * Real.exp (μ * t) + E t * (μ * Real.exp (μ * t))) t := by
    intro t
    have h1 : HasDerivAt E (deriv E t) t := hEderiv t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      have h := (Real.hasDerivAt_exp (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)
      have hfun : (Real.exp ∘ fun s : ℝ => μ * s) = fun s => Real.exp (μ * s) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    exact h1.mul h2
  have hFmono : ∀ t, 0 ≤ t → F t ≤ F 0 := by
    intro t ht
    have hanti : AntitoneOn F (Set.Ici (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      · intro u _
        exact (hFderiv u).continuousAt.continuousWithinAt
      · intro u _
        exact (hFderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu0 : 0 ≤ u := le_of_lt hu
        have := hFderiv u
        rw [this.deriv]
        have hneg : deriv E u + μ * E u ≤ 0 := by
          have := hineq u hu0
          linarith
        have hexp : 0 < Real.exp (μ * u) := Real.exp_pos _
        nlinarith [hneg, hexp]
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    exact h
  intro t ht
  have h := hFmono t ht
  have hexp : 0 < Real.exp (μ * t) := Real.exp_pos _
  have h2 : E t ≤ E 0 / Real.exp (μ * t) := by
    rw [le_div_iff₀ hexp]
    have h' : F t ≤ F 0 := h
    simp only [hF] at h'
    simpa using h'
  calc E t ≤ E 0 / Real.exp (μ * t) := h2
    _ = E 0 * Real.exp (-(μ * t)) := by
        rw [Real.exp_neg]
        field_simp
theorem linearization_ineq (y g : ℝ → ℝ) (y' : ℝ → ℝ) (μ C : ℝ)
    (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hsmall : ∀ t, |y t| ≤ μ / (2 * C))
    (t : ℝ) :
    deriv (fun s => (y s) ^ 2) t ≤ -μ * (y t) ^ 2 := by
  have hderiv : HasDerivAt (fun s => (y s) ^ 2) (2 * y t * y' t) t := hasDerivAt_sq y y' t (hy t)
  rw [hderiv.deriv]
  rw [hode t]
  have hgu : |g (y t)| ≤ C * (y t) ^ 2 := hg (y t)
  have hyu : |y t| ≤ μ / (2 * C) := hsmall t
  have hkey : |2 * y t * g (y t)| ≤ μ * (y t) ^ 2 := by
    rw [abs_mul]
    have h2 : |2 * y t| = 2 * |y t| := by
      rw [abs_mul]
      norm_num
    rw [h2]
    have h1 : 0 ≤ |y t| := abs_nonneg _
    calc 2 * |y t| * |g (y t)| ≤ 2 * |y t| * (C * (y t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hgu (by positivity)
      _ = 2 * C * (|y t| * (y t) ^ 2) := by ring
      _ ≤ 2 * C * ((μ / (2 * C)) * (y t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hyu (sq_nonneg _)
      _ = μ * (y t) ^ 2 := by
          field_simp
  have h2 : 2 * y t * g (y t) ≤ μ * (y t) ^ 2 :=
    le_trans (le_abs_self _) hkey
  nlinarith [h2]
end Diplom
namespace Diplom
open scoped Topology
open Filter
theorem a1_exp_decay (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hbdd : ∀ t, |y t| ≤ μ / (2 * C)) :
    ∀ t, 0 ≤ t → |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := by
  have hineq : ∀ t, 0 ≤ t → deriv (fun s => (y s) ^ 2) t ≤ -μ * (y t) ^ 2 := by
    intro t _
    have h := linearization_ineq y g y' μ C hμ hC hy hode hg hbdd t
    have hderiv : deriv (fun s => (y s) ^ 2) t = 2 * y t * y' t :=
      (hasDerivAt_sq y y' t (hy t)).deriv
    simpa [hderiv] using h
  have hEderiv : ∀ t, HasDerivAt (fun s => (y s) ^ 2) (deriv (fun s => (y s) ^ 2) t) t := by
    intro t
    exact (hasDerivAt_sq y y' t (hy t)).differentiableAt.hasDerivAt
  intro t ht
  have hdec := gronwall_decay (fun s => (y s) ^ 2) μ hμ hEderiv hineq t ht
  have h1 : (|y t|) ^ 2 ≤ (|y 0|) ^ 2 * Real.exp (-(μ * t)) := by
    have hsq : (|y t|) ^ 2 = (y t) ^ 2 := by rw [sq_abs]
    have hsq0 : (|y 0|) ^ 2 = (y 0) ^ 2 := by rw [sq_abs]
    rw [hsq, hsq0]
    simpa using hdec
  have hexp_sq : (Real.exp (-(μ / 2 * t))) ^ 2 = Real.exp (-(μ * t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2 : (|y t|) ^ 2 ≤ (|y 0| * Real.exp (-(μ / 2 * t))) ^ 2 := by
    calc (|y t|) ^ 2 ≤ (|y 0|) ^ 2 * Real.exp (-(μ * t)) := h1
      _ = (|y 0| * Real.exp (-(μ / 2 * t))) ^ 2 := by
          rw [mul_pow, hexp_sq]
  have h3 : |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := by
    have h4 := sq_le_sq.mp h2
    have h5 : |(|y 0| * Real.exp (-(μ / 2 * t)))| = |y 0| * Real.exp (-(μ / 2 * t)) := by
      rw [abs_of_nonneg]
      positivity
    rw [abs_abs, h5] at h4
    exact h4
  exact h3
theorem a1_lyapunov_stable (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hbdd : ∀ t, |y t| ≤ μ / (2 * C)) :
    ∀ ε > 0, |y 0| < ε → ∀ t, 0 ≤ t → |y t| < ε := by
  intro ε hε hy0 t ht
  have hdec := a1_exp_decay y g y' μ C hμ hC hy hode hg hbdd t ht
  have hexp : Real.exp (-(μ / 2 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hμ, ht]
  calc |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := hdec
    _ ≤ |y 0| * 1 := by
        apply mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ = |y 0| := mul_one _
    _ < ε := hy0
theorem a1_tendsto_zero (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hbdd : ∀ t, |y t| ≤ μ / (2 * C)) :
    Tendsto y atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => -(μ / 2 * t)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (-b / (μ / 2))] with t ht
    have h1 : -b ≤ t * (μ / 2) := (div_le_iff₀ (by linarith : (0:ℝ) < μ / 2)).mp ht
    nlinarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(μ / 2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hbound : ∀ t, 0 ≤ t → |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) :=
    a1_exp_decay y g y' μ C hμ hC hy hode hg hbdd
  rw [tendsto_zero_iff_abs_tendsto_zero y]
  have hlim : Tendsto (fun t : ℝ => |y 0| * Real.exp (-(μ / 2 * t))) atTop (𝓝 0) := by
    have := hexp.const_mul (|y 0|)
    simpa using this
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards with t
    show b < |y t|
    have := abs_nonneg (y t)
    linarith
  · intro b hb
    have hsmall : ∀ᶠ t : ℝ in atTop, |y 0| * Real.exp (-(μ / 2 * t)) < b :=
      hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < b from hb))
    filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t hsmall_t ht0
    show |y t| < b
    exact lt_of_le_of_lt (hbound t ht0) hsmall_t
end Diplom
namespace Diplom
open scoped Topology
theorem rootPotential_quad_lower (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x μ δ c : ℝ)
    (hfcont : Continuous (fun s => f s x 0))
    (hslopeR : ∀ v, φ x ≤ v → v ≤ φ x + δ → (μ / 2) * (v - φ x) ≤ f v x 0)
    (hslopeL : ∀ v, φ x - δ ≤ v → v ≤ φ x → f v x 0 ≤ (μ / 2) * (v - φ x))
    (hc : c ≤ μ / 4) (_hcpos : 0 < c)
    {u : ℝ} (hu : |u - φ x| ≤ δ) :
    c * (u - φ x) ^ 2 ≤ rootPotential f φ x u := by
  have hsq : 0 ≤ (u - φ x) ^ 2 := sq_nonneg _
  have hmain : (μ / 4) * (u - φ x) ^ 2 ≤ rootPotential f φ x u := by
    rcases le_total u (φ x) with h | h
    · exact rootPotential_quad_lower_left f φ x μ δ hfcont hslopeL (by
        rw [abs_le] at hu; linarith [hu.1]) h
    · exact rootPotential_quad_lower_right f φ x μ δ hfcont hslopeR h (by
        rw [abs_le] at hu; linarith [hu.2])
  calc c * (u - φ x) ^ 2 ≤ (μ / 4) * (u - φ x) ^ 2 := by
        apply mul_le_mul_of_nonneg_right hc hsq
    _ ≤ rootPotential f φ x u := hmain
theorem rootPotential_quad_lower_exists (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x μ δ : ℝ)
    (hfcont : Continuous (fun s => f s x 0)) (hμ : 0 < μ) (_hδ : 0 < δ)
    (hslopeR : ∀ v, φ x ≤ v → v ≤ φ x + δ → (μ / 2) * (v - φ x) ≤ f v x 0)
    (hslopeL : ∀ v, φ x - δ ≤ v → v ≤ φ x → f v x 0 ≤ (μ / 2) * (v - φ x)) :
    ∃ c > 0, ∀ u, |u - φ x| ≤ δ → c * (u - φ x) ^ 2 ≤ rootPotential f φ x u := by
  refine ⟨μ / 8, by positivity, ?_⟩
  intro u hu
  exact rootPotential_quad_lower f φ x μ δ (μ / 8) hfcont hslopeR hslopeL
    (by linarith) (by positivity) hu
end Diplom
namespace Diplom
open scoped Topology
open Filter
theorem gronwall_decay_on (E : ℝ → ℝ) (μ T : ℝ) (hT : 0 ≤ T) (_hμ : 0 < μ)
    (hcont : ContinuousOn E (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (deriv E t) t)
    (hineq : ∀ t ∈ Set.Ioo 0 T, deriv E t ≤ -μ * E t) :
    ∀ t, 0 ≤ t → t ≤ T → E t ≤ E 0 * Real.exp (-(μ * t)) := by
  set F : ℝ → ℝ := fun t => E t * Real.exp (μ * t) with hF
  have hFcont : ContinuousOn F (Set.Icc 0 T) := by
    have hexpcont : Continuous fun t : ℝ => Real.exp (μ * t) :=
      Real.continuous_exp.comp (continuous_id.const_mul μ)
    exact hcont.mul hexpcont.continuousOn
  have hFderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt F (deriv E t * Real.exp (μ * t)
      + E t * (μ * Real.exp (μ * t))) t := by
    intro t ht
    have h1 : HasDerivAt E (deriv E t) t := hderiv t ht
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      have h := (Real.hasDerivAt_exp (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)
      have hfun : (Real.exp ∘ fun s : ℝ => μ * s) = fun s => Real.exp (μ * s) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    exact h1.mul h2
  have hanti : AntitoneOn F (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) T)
    · exact hFcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hFderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hFderiv t ht).deriv]
      have hneg : deriv E t + μ * E t ≤ 0 := by
        have := hineq t ht
        linarith
      have hexp : 0 < Real.exp (μ * t) := Real.exp_pos _
      nlinarith [hneg, hexp]
  intro t ht0 htT
  have htmem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht0, htT⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have h : F t ≤ F 0 := hanti h0mem htmem ht0
  have hexp : 0 < Real.exp (μ * t) := Real.exp_pos _
  have h2 : E t * Real.exp (μ * t) ≤ E 0 := by
    simpa [hF] using h
  have h3 : E t = (E t * Real.exp (μ * t)) / Real.exp (μ * t) := by
    field_simp
  calc E t = (E t * Real.exp (μ * t)) / Real.exp (μ * t) := h3
    _ ≤ E 0 / Real.exp (μ * t) := by gcongr
    _ = E 0 * Real.exp (-(μ * t)) := by
        rw [Real.exp_neg]
        field_simp
end Diplom
namespace Diplom
open scoped Topology
open Filter
theorem linearization_ineq_at (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2) {t : ℝ} (hyu : |y t| ≤ μ / (2 * C)) :
    deriv (fun s => (y s) ^ 2) t ≤ -μ * (y t) ^ 2 := by
  have hderiv : HasDerivAt (fun s => (y s) ^ 2) (2 * y t * y' t) t := hasDerivAt_sq y y' t (hy t)
  rw [hderiv.deriv]
  rw [hode t]
  have hgu : |g (y t)| ≤ C * (y t) ^ 2 := hg (y t)
  have hkey : |2 * y t * g (y t)| ≤ μ * (y t) ^ 2 := by
    rw [abs_mul]
    have h2 : |2 * y t| = 2 * |y t| := by
      rw [abs_mul]
      norm_num
    rw [h2]
    have h1 : 0 ≤ |y t| := abs_nonneg _
    calc 2 * |y t| * |g (y t)| ≤ 2 * |y t| * (C * (y t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hgu (by positivity)
      _ = 2 * C * (|y t| * (y t) ^ 2) := by ring
      _ ≤ 2 * C * ((μ / (2 * C)) * (y t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hyu (sq_nonneg _)
      _ = μ * (y t) ^ 2 := by
          field_simp
  have h2 : 2 * y t * g (y t) ≤ μ * (y t) ^ 2 := le_trans (le_abs_self _) hkey
  nlinarith [h2]
theorem a1_global_bound (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hy0 : |y 0| < μ / (2 * C)) :
    ∀ t, 0 ≤ t → |y t| < μ / (2 * C) := by
  set θ : ℝ := μ / (2 * C) with hθ
  set S : Set ℝ := {t | 0 ≤ t ∧ ∀ s, 0 ≤ s → s ≤ t → |y s| < θ} with hS
  have hS0 : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, ?_⟩
    intro s hs0 hsle
    have hs : s = 0 := le_antisymm hsle hs0
    subst hs
    exact hy0
  have hSdown : ∀ ⦃t s : ℝ⦄, t ∈ S → 0 ≤ s → s ≤ t → s ∈ S := by
    intro t s ht hs0 hst
    refine ⟨hs0, ?_⟩
    intro u hu0 hus
    exact ht.2 u hu0 (le_trans hus hst)
  have hycont : Continuous y := Differentiable.continuous (fun t => (hy t).differentiableAt)
  rcases Classical.em (BddAbove S) with hbdd | hunbdd
  · set T : ℝ := sSup S with hT
    have hTge : 0 ≤ T := by
      rw [hT]
      exact le_csSup hbdd hS0
    have hmemT : ∀ t, 0 ≤ t → t < T → t ∈ S := by
      intro t ht0 htT
      have hne : S.Nonempty := ⟨0, hS0⟩
      have htS : t < sSup S := by
        rw [← hT]
        exact htT
      obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hne htS
      exact hSdown hsS ht0 (le_of_lt hts)
    have hbound : ∀ t, 0 ≤ t → t ≤ T → |y t| ≤ |y 0| := by
      intro t ht0 htT
      have hcont : ContinuousOn (fun s => (y s) ^ 2) (Set.Icc 0 T) :=
        (hycont.pow 2).continuousOn
      have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) T,
          HasDerivAt (fun u => (y u) ^ 2) (deriv (fun u => (y u) ^ 2) s) s := by
        intro s _
        exact ((hasDerivAt_sq y y' s (hy s)).differentiableAt).hasDerivAt
      have hineq : ∀ s ∈ Set.Ioo (0 : ℝ) T,
          deriv (fun u => (y u) ^ 2) s ≤ -μ * (fun u => (y u) ^ 2) s := by
        intro s hs
        have hsS : s ∈ S := hmemT s (le_of_lt hs.1) hs.2
        exact linearization_ineq_at y g y' μ C hμ hC hy hode hg (le_of_lt (hsS.2 s (le_of_lt hs.1) le_rfl))
      have hdec := gronwall_decay_on (fun s => (y s) ^ 2) μ T hTge hμ hcont hderiv hineq t ht0 htT
      have h1 : (|y t|) ^ 2 ≤ (|y 0|) ^ 2 := by
        have h2 : (|y t|) ^ 2 = (y t) ^ 2 := by rw [sq_abs]
        have h3 : (|y 0|) ^ 2 = (y 0) ^ 2 := by rw [sq_abs]
        rw [h2, h3]
        have hexp_le : Real.exp (-(μ * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith
        calc (y t) ^ 2 ≤ (y 0) ^ 2 * Real.exp (-(μ * t)) := hdec
          _ ≤ (y 0) ^ 2 * 1 := by
              apply mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
          _ = (y 0) ^ 2 := mul_one _
      calc |y t| = Real.sqrt ((|y t|) ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt ((|y 0|) ^ 2) := Real.sqrt_le_sqrt h1
        _ = |y 0| := Real.sqrt_sq (abs_nonneg _)
    have hlimT : |y T| ≤ |y 0| := by
      rcases eq_or_lt_of_le hTge with hT0 | hTpos
      · rw [hT0]
      · have hge : ∀ᶠ t in 𝓝[<] T, 0 ≤ t :=
          (eventually_ge_nhds (show (0 : ℝ) < T from hTpos)).filter_mono nhdsWithin_le_nhds
        have hev : ∀ᶠ t in 𝓝[<] T, |y t| ≤ |y 0| := by
          filter_upwards [self_mem_nhdsWithin, hge] with t htT' ht0
          exact hbound t ht0 (le_of_lt htT')
        have habs : Tendsto (fun t => |y t|) (𝓝[<] T) (𝓝 (|y T|)) :=
          ((hy T).continuousAt.abs).tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto habs hev
    have htheta : |y T| < θ := lt_of_le_of_lt hlimT hy0
    have hcontabs : ContinuousAt (fun s => |y s|) T := ((hy T).continuousAt).abs
    obtain ⟨ε, hε, hball⟩ :=
      Metric.continuousAt_iff.mp hcontabs (θ - |y T|) (by linarith)
    have hmem : T + ε / 2 ∈ S := by
      refine ⟨by linarith, ?_⟩
      intro s hs0 hsle
      rcases le_total s T with hsT | hsT
      · rcases lt_or_eq_of_le hsT with hlt | heq
        · have hsS : s ∈ S := hmemT s hs0 hlt
          exact hsS.2 s hs0 le_rfl
        · rw [heq]
          exact htheta
      · rcases eq_or_lt_of_le hsT with heq | hlt
        · rw [← heq]
          exact htheta
        · have hdist : dist s T < ε := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            linarith
          have hd := hball hdist
          rw [Real.dist_eq] at hd
          have h2 := abs_lt.mp hd
          linarith [h2.2]
    have hupper : T + ε / 2 ≤ sSup S := le_csSup hbdd hmem
    rw [← hT] at hupper
    linarith
  · intro t ht0
    obtain ⟨s, hsS, hts⟩ := not_bddAbove_iff.mp hunbdd t
    have htS : t ∈ S := hSdown hsS ht0 (le_of_lt hts)
    exact htS.2 t ht0 le_rfl
theorem a1_exp_decay_uncond (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hy0 : |y 0| < μ / (2 * C)) :
    ∀ t, 0 ≤ t → |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := by
  have hbdd : ∀ t, 0 ≤ t → |y t| ≤ μ / (2 * C) :=
    fun t ht => le_of_lt (a1_global_bound y g y' μ C hμ hC hy hode hg hy0 t ht)
  have hineq : ∀ t, 0 ≤ t → deriv (fun s => (y s) ^ 2) t ≤ -μ * (y t) ^ 2 := by
    intro t ht
    exact linearization_ineq_at y g y' μ C hμ hC hy hode hg (hbdd t ht)
  have hEderiv : ∀ t, HasDerivAt (fun s => (y s) ^ 2) (deriv (fun s => (y s) ^ 2) t) t := by
    intro t
    exact (hasDerivAt_sq y y' t (hy t)).differentiableAt.hasDerivAt
  intro t ht
  have hdec := gronwall_decay (fun s => (y s) ^ 2) μ hμ hEderiv hineq t ht
  have h1 : (|y t|) ^ 2 ≤ (|y 0|) ^ 2 * Real.exp (-(μ * t)) := by
    have hsq : (|y t|) ^ 2 = (y t) ^ 2 := by rw [sq_abs]
    have hsq0 : (|y 0|) ^ 2 = (y 0) ^ 2 := by rw [sq_abs]
    rw [hsq, hsq0]
    simpa using hdec
  have hexp_sq : (Real.exp (-(μ / 2 * t))) ^ 2 = Real.exp (-(μ * t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2 : (|y t|) ^ 2 ≤ (|y 0| * Real.exp (-(μ / 2 * t))) ^ 2 := by
    calc (|y t|) ^ 2 ≤ (|y 0|) ^ 2 * Real.exp (-(μ * t)) := h1
      _ = (|y 0| * Real.exp (-(μ / 2 * t))) ^ 2 := by
          rw [mul_pow, hexp_sq]
  have h4 := sq_le_sq.mp h2
  have h5 : |(|y 0| * Real.exp (-(μ / 2 * t)))| = |y 0| * Real.exp (-(μ / 2 * t)) := by
    rw [abs_of_nonneg]
    positivity
  rw [abs_abs, h5] at h4
  exact h4
theorem a1_stable_uncond (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hy0 : |y 0| < μ / (2 * C)) :
    ∀ ε > 0, |y 0| < ε → ∀ t, 0 ≤ t → |y t| < ε := by
  intro ε hε hyε t ht
  have hdec := a1_exp_decay_uncond y g y' μ C hμ hC hy hode hg hy0 t ht
  have hexp : Real.exp (-(μ / 2 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hμ, ht]
  calc |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) := hdec
    _ ≤ |y 0| * 1 := by
        apply mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ = |y 0| := mul_one _
    _ < ε := hyε
theorem a1_tendsto_zero_uncond (y g y' : ℝ → ℝ) (μ C : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (hy : ∀ t, HasDerivAt y (y' t) t)
    (hode : ∀ t, y' t = -μ * y t + g (y t))
    (hg : ∀ u, |g u| ≤ C * u ^ 2)
    (hy0 : |y 0| < μ / (2 * C)) :
    Tendsto y atTop (𝓝 0) := by
  have hbound : ∀ t, 0 ≤ t → |y t| ≤ |y 0| * Real.exp (-(μ / 2 * t)) :=
    a1_exp_decay_uncond y g y' μ C hμ hC hy hode hg hy0
  have hneg : Tendsto (fun t : ℝ => -(μ / 2 * t)) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (-b / (μ / 2))] with t ht
    have h1 : -b ≤ t * (μ / 2) := (div_le_iff₀ (by linarith : (0:ℝ) < μ / 2)).mp ht
    nlinarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(μ / 2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  rw [tendsto_zero_iff_abs_tendsto_zero y]
  have hlim : Tendsto (fun t : ℝ => |y 0| * Real.exp (-(μ / 2 * t))) atTop (𝓝 0) := by
    have := hexp.const_mul (|y 0|)
    simpa using this
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards with t
    show b < |y t|
    have := abs_nonneg (y t)
    linarith
  · intro b hb
    have hsmall : ∀ᶠ t : ℝ in atTop, |y 0| * Real.exp (-(μ / 2 * t)) < b :=
      hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < b from hb))
    filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t hsmall_t ht0
    show |y t| < b
    exact lt_of_le_of_lt (hbound t ht0) hsmall_t
end Diplom
namespace Diplom
open scoped Topology
theorem composite_eps2_second_deriv (φ P P' P'' φ'' : ℝ → ℝ) (a ε x : ℝ)
    (hε : ε ≠ 0)
    (hφ : ∀ y, HasDerivAt φ (deriv φ y) y)
    (hφ2 : ∀ y, HasDerivAt (fun y => deriv φ y) (φ'' y) y)
    (hP : ∀ ξ, HasDerivAt P (P' ξ) ξ) (hP' : ∀ ξ, HasDerivAt P' (P'' ξ) ξ) :
    ε ^ 2 * deriv (fun y => deriv (fun z => φ z + P ((z - a) / ε)) y) x
      = ε ^ 2 * φ'' x + P'' ((x - a) / ε) := by

  have hsplit1 : (fun y => deriv (fun z => φ z + P ((z - a) / ε)) y)
      = (fun y => deriv φ y) + (fun y => deriv (fun z => P ((z - a) / ε)) y) := by
    funext y
    have h : (fun z : ℝ => φ z + P ((z - a) / ε))
        = φ + (fun z : ℝ => P ((z - a) / ε)) := rfl
    rw [h]
    exact deriv_add ((hφ y).differentiableAt)
      ((layer_hasDerivAt P P' a ε y hε hP).differentiableAt)
  rw [hsplit1]

  have hderivP : (fun y => deriv (fun z => P ((z - a) / ε)) y)
      = fun y => P' ((y - a) / ε) * (1 / ε) := by
    funext y
    exact (layer_hasDerivAt P P' a ε y hε hP).deriv
  have hg : DifferentiableAt ℝ (fun y => deriv (fun z => P ((z - a) / ε)) y) x := by
    rw [hderivP]
    have hconst := (layer_hasDerivAt P' P'' a ε x hε hP').const_mul (1 / ε)
    have hfun2 : (fun y => (1 / ε) * P' ((y - a) / ε))
        = fun y => P' ((y - a) / ε) * (1 / ε) := by
      funext y
      ring
    rw [hfun2] at hconst
    exact hconst.differentiableAt
  rw [deriv_add ((hφ2 x).differentiableAt) hg]
  rw [(hφ2 x).deriv, layer_second_deriv P P' P'' a ε x hε hP hP']
  field_simp
end Diplom
namespace Diplom
open scoped Topology
theorem residual_bound_inner (f : ℝ → ℝ → ℝ → ℝ) (φ P P' P'' φ'' : ℝ → ℝ)
    (a ε M2 L : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L)
    (hφ : ∀ y, HasDerivAt φ (deriv φ y) y)
    (hφ2 : ∀ y, HasDerivAt (fun y => deriv φ y) (φ'' y) y)
    (hP : ∀ ξ, HasDerivAt P (P' ξ) ξ) (hP' : ∀ ξ, HasDerivAt P' (P'' ξ) ξ)
    (hlayer : ∀ ξ, P'' ξ = f (φ a + P ξ) a 0)
    (hM2 : ∀ x, |φ'' x| ≤ M2)
    (hres : ∀ ξ x, |f (φ a + P ξ) a 0 - f (φ x + P ξ) x ε| ≤ L * (|x - a| + ε))
    (x : ℝ) (hx : |x - a| ≤ ε) :
    |ε ^ 2 * deriv (fun y => deriv (fun z => φ z + P ((z - a) / ε)) y) x
        - f (φ x + P ((x - a) / ε)) x ε| ≤ (M2 + 2 * L) * ε := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hid := composite_eps2_second_deriv φ P P' P'' φ'' a ε x hεne hφ hφ2 hP hP'
  rw [hid]
  have hlayerx : P'' ((x - a) / ε) = f (φ a + P ((x - a) / ε)) a 0 := hlayer _
  rw [hlayerx]
  have hrearr : ε ^ 2 * φ'' x + f (φ a + P ((x - a) / ε)) a 0
      - f (φ x + P ((x - a) / ε)) x ε
      = ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0
        - f (φ x + P ((x - a) / ε)) x ε) := by ring
  rw [hrearr]
  have h1 : |ε ^ 2 * φ'' x| ≤ ε ^ 2 * M2 := by
    rw [abs_mul]
    have hε2 : |ε ^ 2| = ε ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [hε2]
    exact mul_le_mul_of_nonneg_left (hM2 x) (sq_nonneg _)
  have h2 : |f (φ a + P ((x - a) / ε)) a 0 - f (φ x + P ((x - a) / ε)) x ε|
      ≤ L * (|x - a| + ε) := hres _ x
  have h3 : |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0
      - f (φ x + P ((x - a) / ε)) x ε)|
      ≤ |ε ^ 2 * φ'' x| + |f (φ a + P ((x - a) / ε)) a 0
        - f (φ x + P ((x - a) / ε)) x ε| := abs_add_le _ _
  have hM2nonneg : 0 ≤ M2 := le_trans (abs_nonneg _) (hM2 0)
  calc |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0
        - f (φ x + P ((x - a) / ε)) x ε)|
      ≤ |ε ^ 2 * φ'' x| + |f (φ a + P ((x - a) / ε)) a 0
        - f (φ x + P ((x - a) / ε)) x ε| := h3
    _ ≤ ε ^ 2 * M2 + L * (|x - a| + ε) := add_le_add h1 h2
    _ ≤ ε * M2 + L * (ε + ε) := by
        have hε2le : ε ^ 2 ≤ ε := by nlinarith
        have habs : |x - a| + ε ≤ ε + ε := by linarith
        have h4 : ε ^ 2 * M2 ≤ ε * M2 := by
          apply mul_le_mul_of_nonneg_right hε2le hM2nonneg
        have h5 : L * (|x - a| + ε) ≤ L * (ε + ε) := by
          apply mul_le_mul_of_nonneg_left habs hL
        linarith
    _ = (M2 + 2 * L) * ε := by ring
end Diplom
namespace Diplom
open scoped Topology
theorem abs_three_le (A B C : ℝ) : |A + B + C| ≤ |A| + |B| + |C| := by
  have h1 : |A + B + C| ≤ |A + B| + |C| := abs_add_le _ _
  have h2 : |A + B| ≤ |A| + |B| := abs_add_le _ _
  linarith
theorem abs_four_le (A B C D : ℝ) : |A + B + C + D| ≤ |A| + |B| + |C| + |D| := by
  have h1 : |A + B + C + D| ≤ |A + B + C| + |D| := abs_add_le _ _
  have h2 : |A + B + C| ≤ |A| + |B| + |C| := abs_three_le _ _ _
  linarith
theorem residual_bound_outer_linear (f : ℝ → ℝ → ℝ → ℝ) (φ P P' P'' φ'' : ℝ → ℝ)
    (a ε M2 L Le : ℝ) (hε : 0 < ε) (_hL : 0 ≤ L)
    (hφ : ∀ y, HasDerivAt φ (deriv φ y) y)
    (hφ2 : ∀ y, HasDerivAt (fun y => deriv φ y) (φ'' y) y)
    (hP : ∀ ξ, HasDerivAt P (P' ξ) ξ) (hP' : ∀ ξ, HasDerivAt P' (P'' ξ) ξ)
    (hlayer : ∀ ξ, P'' ξ = f (φ a + P ξ) a 0)
    (hM2 : ∀ x, |φ'' x| ≤ M2)
    (hfx : ∀ y x1 x2, |f y x1 0 - f y x2 0| ≤ L * |x1 - x2|)
    (hfy : ∀ p q x, |f p x 0 - f q x 0| ≤ L * |p - q|)
    (hfe : ∀ y x, |f y x 0 - f y x ε| ≤ Le * ε)
    (x : ℝ) :
    |ε ^ 2 * deriv (fun y => deriv (fun z => φ z + P ((z - a) / ε)) y) x
        - f (φ x + P ((x - a) / ε)) x ε|
      ≤ M2 * ε ^ 2 + L * (|x - a| + |φ x - φ a|) + Le * ε := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hid := composite_eps2_second_deriv φ P P' P'' φ'' a ε x hεne hφ hφ2 hP hP'
  rw [hid]
  rw [hlayer ((x - a) / ε)]
  have hrearr : ε ^ 2 * φ'' x + f (φ a + P ((x - a) / ε)) a 0
      - f (φ x + P ((x - a) / ε)) x ε
      = ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0
        - f (φ a + P ((x - a) / ε)) x 0)
      + (f (φ a + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x 0)
      + (f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε) := by ring
  rw [hrearr]
  have hε2 : |ε ^ 2 * φ'' x| ≤ M2 * ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    calc ε ^ 2 * |φ'' x| ≤ ε ^ 2 * M2 := mul_le_mul_of_nonneg_left (hM2 x) (sq_nonneg ε)
      _ = M2 * ε ^ 2 := by ring
  have hA : |f (φ a + P ((x - a) / ε)) a 0 - f (φ a + P ((x - a) / ε)) x 0|
      ≤ L * |x - a| := by
    have h := hfx (φ a + P ((x - a) / ε)) a x
    rwa [abs_sub_comm a x] at h
  have hB : |f (φ a + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x 0|
      ≤ L * |φ x - φ a| := by
    have h := hfy (φ a + P ((x - a) / ε)) (φ x + P ((x - a) / ε)) x
    rw [show (φ a + P ((x - a) / ε)) - (φ x + P ((x - a) / ε)) = φ a - φ x from by ring,
        abs_sub_comm (φ a) (φ x)] at h
    exact h
  have hC : |f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε| ≤ Le * ε :=
    hfe _ x
  have htri := abs_four_le (ε ^ 2 * φ'' x)
    (f (φ a + P ((x - a) / ε)) a 0 - f (φ a + P ((x - a) / ε)) x 0)
    (f (φ a + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x 0)
    (f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε)
  linarith [htri, hε2, hA, hB, hC]
theorem residual_bound_outer_expon (f : ℝ → ℝ → ℝ → ℝ) (φ P P' P'' φ'' : ℝ → ℝ)
    (a ε M2 Ly Le K : ℝ) (hε : 0 < ε) (_hK : 0 ≤ K) (hLy : 0 ≤ Ly)
    (hφ : ∀ y, HasDerivAt φ (deriv φ y) y)
    (hφ2 : ∀ y, HasDerivAt (fun y => deriv φ y) (φ'' y) y)
    (hP : ∀ ξ, HasDerivAt P (P' ξ) ξ) (hP' : ∀ ξ, HasDerivAt P' (P'' ξ) ξ)
    (hlayer : ∀ ξ, P'' ξ = f (φ a + P ξ) a 0)
    (hM2 : ∀ x, |φ'' x| ≤ M2)
    (hPbound : ∀ ξ, |P ξ| ≤ K)
    (hf0 : ∀ x, f (φ x) x 0 = 0)
    (hfy : ∀ p q x, |f p x 0 - f q x 0| ≤ Ly * |p - q|)
    (hfe : ∀ y x, |f y x 0 - f y x ε| ≤ Le * ε)
    (x : ℝ) :
    |ε ^ 2 * deriv (fun y => deriv (fun z => φ z + P ((z - a) / ε)) y) x
        - f (φ x + P ((x - a) / ε)) x ε|
      ≤ M2 * ε ^ 2 + 2 * (Ly * K) + Le * ε := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hid := composite_eps2_second_deriv φ P P' P'' φ'' a ε x hεne hφ hφ2 hP hP'
  rw [hid]
  rw [hlayer ((x - a) / ε)]
  have hrearr : ε ^ 2 * φ'' x + f (φ a + P ((x - a) / ε)) a 0
      - f (φ x + P ((x - a) / ε)) x ε
      = ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
      + (f (φ a) a 0 - f (φ x) x 0)
      + (f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0)
      + (f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε) := by ring
  rw [hrearr]
  have hε2 : |ε ^ 2 * φ'' x| ≤ M2 * ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    calc ε ^ 2 * |φ'' x| ≤ ε ^ 2 * M2 := mul_le_mul_of_nonneg_left (hM2 x) (sq_nonneg ε)
      _ = M2 * ε ^ 2 := by ring
  have hb2 : f (φ a) a 0 - f (φ x) x 0 = 0 := by
    rw [hf0 a, hf0 x]
    ring
  have hb1 : |f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0| ≤ Ly * K := by
    have h := hfy (φ a + P ((x - a) / ε)) (φ a) a
    rw [show (φ a + P ((x - a) / ε)) - φ a = P ((x - a) / ε) from by ring] at h
    have hPbd : |P ((x - a) / ε)| ≤ K := hPbound _
    nlinarith [h, hPbd, hLy]
  have hb3 : |f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0| ≤ Ly * K := by
    have h := hfy (φ x) (φ x + P ((x - a) / ε)) x
    rw [show φ x - (φ x + P ((x - a) / ε)) = -(P ((x - a) / ε)) from by ring, abs_neg] at h
    have hPbd : |P ((x - a) / ε)| ≤ K := hPbound _
    nlinarith [h, hPbd, hLy]
  have hb4 : |f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε| ≤ Le * ε :=
    hfe _ x
  have htri : |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
      + (f (φ a) a 0 - f (φ x) x 0)
      + (f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0)
      + (f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε)|
      ≤ |ε ^ 2 * φ'' x| + |f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0|
      + |f (φ a) a 0 - f (φ x) x 0|
      + |f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0|
      + |f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε| := by
    have h1 : |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
        + (f (φ a) a 0 - f (φ x) x 0)
        + (f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0)
        + (f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε)|
        ≤ |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
          + (f (φ a) a 0 - f (φ x) x 0)
          + (f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0)|
        + |f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε| := abs_add_le _ _
    have h2 : |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
        + (f (φ a) a 0 - f (φ x) x 0)
        + (f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0)|
        ≤ |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
          + (f (φ a) a 0 - f (φ x) x 0)|
        + |f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0| := abs_add_le _ _
    have h3 : |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
        + (f (φ a) a 0 - f (φ x) x 0)|
        ≤ |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)|
        + |f (φ a) a 0 - f (φ x) x 0| := abs_add_le _ _
    have h4 : |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)|
        ≤ |ε ^ 2 * φ'' x| + |f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0| := abs_add_le _ _
    linarith
  have habs_b2 : |f (φ a) a 0 - f (φ x) x 0| = 0 := by rw [hb2, abs_zero]
  have hfin : |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
      + (f (φ a) a 0 - f (φ x) x 0)
      + (f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0)
      + (f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε)|
      ≤ M2 * ε ^ 2 + (Ly * K + Ly * K) + Le * ε := by
    linarith [htri, habs_b2, hε2, hb1, hb3, hb4]
  calc |ε ^ 2 * φ'' x + (f (φ a + P ((x - a) / ε)) a 0 - f (φ a) a 0)
      + (f (φ a) a 0 - f (φ x) x 0)
      + (f (φ x) x 0 - f (φ x + P ((x - a) / ε)) x 0)
      + (f (φ x + P ((x - a) / ε)) x 0 - f (φ x + P ((x - a) / ε)) x ε)|
      ≤ M2 * ε ^ 2 + (Ly * K + Ly * K) + Le * ε := hfin
    _ = M2 * ε ^ 2 + 2 * (Ly * K) + Le * ε := by ring
end Diplom
namespace Diplom
open scoped Topology
structure A1SpectralData where

  mu : ℝ

  C : ℝ

  y : ℝ → ℝ

  g : ℝ → ℝ

  yd : ℝ → ℝ
  mu_pos : 0 < mu
  C_pos : 0 < C
  hasDeriv : ∀ t, HasDerivAt y (yd t) t
  ode : ∀ t, yd t = -mu * y t + g (y t)
  quad : ∀ u, |g u| ≤ C * u ^ 2
  small : |y 0| < mu / (2 * C)
namespace A1SpectralData
variable (D : A1SpectralData)
theorem decay (t : ℝ) (ht : 0 ≤ t) : |D.y t| ≤ |D.y 0| * Real.exp (-(D.mu / 2 * t)) :=
  a1_exp_decay_uncond D.y D.g D.yd D.mu D.C D.mu_pos D.C_pos D.hasDeriv D.ode D.quad D.small t ht
theorem lyapunov_stable : ∀ ε > 0, |D.y 0| < ε → ∀ t, 0 ≤ t → |D.y t| < ε :=
  a1_stable_uncond D.y D.g D.yd D.mu D.C D.mu_pos D.C_pos D.hasDeriv D.ode D.quad D.small
theorem asymptotic : Filter.Tendsto D.y Filter.atTop (nhds 0) :=
  a1_tendsto_zero_uncond D.y D.g D.yd D.mu D.C D.mu_pos D.C_pos D.hasDeriv D.ode D.quad D.small
theorem global_bound (t : ℝ) (ht : 0 ≤ t) : |D.y t| < D.mu / (2 * D.C) :=
  a1_global_bound D.y D.g D.yd D.mu D.C D.mu_pos D.C_pos D.hasDeriv D.ode D.quad D.small t ht
end A1SpectralData
end Diplom
namespace Diplom
open scoped Topology
theorem exp_decay_sqrt (ε : ℝ) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∀ t, Real.sqrt ε ≤ t → Real.exp (-(t / ε)) ≤ Real.sqrt ε := by
  intro t ht
  have hsp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsp_sq : Real.sqrt ε * Real.sqrt ε = ε := by
    simpa [pow_two] using Real.sq_sqrt hε.le
  have hu_pos : 0 < 1 / Real.sqrt ε := by positivity
  have hlog_u : Real.log (1 / Real.sqrt ε) ≤ 1 / Real.sqrt ε := by
    have h := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlog_sqrt : Real.log (Real.sqrt ε) = -Real.log (1 / Real.sqrt ε) := by
    have h1 : Real.log (1 / Real.sqrt ε) = -Real.log (Real.sqrt ε) := by
      rw [one_div, Real.log_inv]
    linarith
  have h1 : -(1 / Real.sqrt ε) ≤ Real.log (Real.sqrt ε) := by
    rw [hlog_sqrt]
    linarith
  have h2 : 1 / Real.sqrt ε ≤ t / ε := by
    have h3 : Real.sqrt ε / ε ≤ t / ε := div_le_div_of_nonneg_right ht hε.le
    have h4 : 1 / Real.sqrt ε = Real.sqrt ε / ε := by
      rw [eq_div_iff (ne_of_gt hε)]
      rw [div_mul_eq_mul_div, one_mul]
      rw [div_eq_iff (ne_of_gt hsp)]
      rw [hsp_sq]
    rw [h4]
    exact h3
  have h3 : -(t / ε) ≤ Real.log (Real.sqrt ε) := by linarith
  calc Real.exp (-(t / ε)) ≤ Real.exp (Real.log (Real.sqrt ε)) := Real.exp_le_exp.mpr h3
    _ = Real.sqrt ε := Real.exp_log hsp
theorem residual_bound_uniform_sqrt (R : ℝ → ℝ) (a ε C2 C3 M2 L Le : ℝ)
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hM2 : 0 ≤ M2) (hL : 0 ≤ L) (hLe : 0 ≤ Le)
    (hlin : ∀ x, |R x| ≤ C2 * |x - a| + C3 * ε)
    (hexp : ∀ x, |R x| ≤ M2 * ε ^ 2 + L * Real.exp (-(|x - a| / ε)) + Le * ε) :
    ∀ x, |R x| ≤ (C2 + C3 + M2 + L + Le + 1) * Real.sqrt ε := by
  intro x
  have hsp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsp_sq : Real.sqrt ε * Real.sqrt ε = ε := by
    simpa [pow_two] using Real.sq_sqrt hε.le
  have hε_le_sqrt : ε ≤ Real.sqrt ε := by nlinarith
  have hsq_le : ε ^ 2 ≤ Real.sqrt ε := by nlinarith
  rcases le_total |x - a| (Real.sqrt ε) with hcase | hcase
  · have h := hlin x
    have h1 : C2 * |x - a| ≤ C2 * Real.sqrt ε := mul_le_mul_of_nonneg_left hcase hC2
    have h2 : C3 * ε ≤ C3 * Real.sqrt ε := mul_le_mul_of_nonneg_left hε_le_sqrt hC3
    nlinarith [h, h1, h2, hC2, hC3]
  · have h := hexp x
    have hdec : Real.exp (-(|x - a| / ε)) ≤ Real.sqrt ε :=
      exp_decay_sqrt ε hε hε4 _ hcase
    have hL' : L * Real.exp (-(|x - a| / ε)) ≤ L * Real.sqrt ε :=
      mul_le_mul_of_nonneg_left hdec hL
    have hM : M2 * ε ^ 2 ≤ M2 * Real.sqrt ε := mul_le_mul_of_nonneg_left hsq_le hM2
    have hLe' : Le * ε ≤ Le * Real.sqrt ε := mul_le_mul_of_nonneg_left hε_le_sqrt hLe
    nlinarith [h, hL', hM, hLe', hC2, hC3, hM2, hL, hLe]
end Diplom
