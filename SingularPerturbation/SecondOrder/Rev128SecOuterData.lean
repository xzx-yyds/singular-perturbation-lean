import SingularPerturbation.Peano
import SingularPerturbation.SecondOrder.Rev128SecOuter

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem coeff_two_eq_of_peano {f : ℝ → ℝ} {E : ℝ} (hE : 0 < E)
    (hf : ContDiffOn ℝ 2 f (Icc 0 E)) (h0 : f 0 = 0) (hd : HasDerivAt f 0 0) :
    coeff 2 f = iteratedDerivWithin 2 f (Icc 0 E) 0 / 2 :=
  coeff_eq_of_tendsto (tendsto_div_sq_of_peano hE hf h0 hd)
theorem regularTruncation_one_apply (φ u1 : ℝ → ℝ → ℝ) (x t ε : ℝ) :
    DiplomRepair.regularTruncation (fun k => if k = 0 then φ else u1) 1 x t ε
      = φ x t + ε * u1 x t := by
  rw [DiplomRepair.regularTruncation]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp
theorem residualCurve_eq_regularResidual (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (φ u1 : ℝ → ℝ → ℝ) (x t ε : ℝ) :
    physicalResidual A f ε (fun y z => φ y z + ε * u1 y z) x t
      = DiplomRepair.regularResidual A f (fun k => if k = 0 then φ else u1) x t ε := by
  simp only [physicalResidual, DiplomRepair.regularResidual, dx, dxx, dt,
    Diplom.Ux, Diplom.Uxx, Diplom.Ut, regularTruncation_one_apply]
theorem residualCurve_zero_of_reduced {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ u1 : ℝ → ℝ → ℝ} {x t : ℝ}
    (hred : A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0) :
    (fun s => physicalResidual A f s (fun y z => φ y z + s * u1 y z) x t) 0 = 0 := by
  simp only [physicalResidual, dx, zero_mul, add_zero]
  linarith
theorem regularResidual_one_value_eq {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ u1 : ℝ → ℝ → ℝ} {x t : ℝ}
    (hlin : Diplom.Abar A φ x t * deriv (fun y => u1 y t) x + Diplom.Wcoef A f φ x t * u1 x t
      = DiplomEngine.FirstOrderGeneral.regSource A f φ x t) :
    ((deriv (fun y => deriv (fun z => φ z t) y) x - deriv (fun s => φ x s) t)
        - ((deriv (fun u' => A u' x t 0) (φ x t) * u1 x t
              + deriv (fun e' => A (φ x t) x t e') 0) * deriv (fun y => φ y t) x
            + A (φ x t) x t 0 * deriv (fun y => u1 y t) x)
        - (deriv (fun u' => f u' x t 0) (φ x t) * u1 x t
            + deriv (fun e' => f (φ x t) x t e') 0)) = 0 := by
  simp only [Diplom.Abar, Diplom.Wcoef, DiplomEngine.FirstOrderGeneral.regSource] at hlin ⊢
  linarith
theorem residualCurve_hasDerivAt_zero {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ u1 : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ : ∀ y, DifferentiableAt ℝ (fun z => φ z t) y)
    (hφ2 : ∀ y, DifferentiableAt ℝ (fun z => deriv (fun w => φ w t) z) y)
    (hφt : DifferentiableAt ℝ (fun s => φ x s) t)
    (hu1 : ∀ y, DifferentiableAt ℝ (fun z => u1 z t) y)
    (hu12 : ∀ y, DifferentiableAt ℝ (fun z => deriv (fun w => u1 w t) z) y)
    (hu1t : DifferentiableAt ℝ (fun s => u1 x s) t)
    (hAfd : HasFDerivAt (fun q : ℝ × ℝ => A q.1 x t q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => A u' x t 0) (φ x t))).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => A (φ x t) x t e') 0)))
      (φ x t, 0))
    (hffd : HasFDerivAt (fun q : ℝ × ℝ => f q.1 x t q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => f u' x t 0) (φ x t))).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => f (φ x t) x t e') 0)))
      (φ x t, 0))
    (hlin : Diplom.Abar A φ x t * deriv (fun y => u1 y t) x
      + Diplom.Wcoef A f φ x t * u1 x t = DiplomEngine.FirstOrderGeneral.regSource A f φ x t) :
    HasDerivAt (fun s => physicalResidual A f s (fun y z => φ y z + s * u1 y z) x t) 0 0 := by
  have hbase := DiplomEngine.FirstOrderGeneral.regularResidual_hasDerivAt_one A f φ u1 x t
    hφ hφ2 hφt hu1 hu12 hu1t hAfd hffd
  have hcurve : (fun s => physicalResidual A f s (fun y z => φ y z + s * u1 y z) x t)
      = fun s => DiplomRepair.regularResidual A f (fun k => if k = 0 then φ else u1) x t s :=
    funext (fun s => residualCurve_eq_regularResidual A f φ u1 x t s)
  rw [hcurve]
  convert hbase using 1
  exact (regularResidual_one_value_eq hlin).symm
theorem residualCurve_tendsto_source {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {φ u1 : ℝ → ℝ → ℝ} {x t E : ℝ}
    (hE : 0 < E)
    (hcurve2 : ContDiffOn ℝ 2
      (fun s => physicalResidual A f s (fun y z => φ y z + s * u1 y z) x t) (Icc 0 E))
    (hcurve0 : (fun s => physicalResidual A f s (fun y z => φ y z + s * u1 y z) x t) 0 = 0)
    (hcurved : HasDerivAt
      (fun s => physicalResidual A f s (fun y z => φ y z + s * u1 y z) x t) 0 0) :
    Tendsto (fun s => physicalResidual A f s (fun y z => φ y z + s * u1 y z) x t / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (coeff 2 (fun s => physicalResidual A f s (fun y z => φ y z + s * u1 y z) x t))) := by
  have h := tendsto_div_sq_of_peano hE hcurve2 hcurve0 hcurved
  rw [coeff_two_eq_of_peano hE hcurve2 hcurve0 hcurved]
  exact h
theorem outer2_source_limit_shape {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ}
    (side : Side) (x t : ℝ) (hE : 0 < E)
    (hcurve2 : ContDiffOn ℝ 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) (Icc 0 E))
    (hcurve0 : (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) 0 = 0)
    (hcurved : HasDerivAt (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) 0 0) :
    Tendsto (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t))) :=
  residualCurve_tendsto_source hE hcurve2 hcurve0 hcurved
theorem outer2_curve_zero_of_reduced {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ}
    (side : Side) (hred : ReducedOnSides P φm φp) :
    ∀ x t, (x, t) ∈ sideOpen P side →
      (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) 0 = 0 := by
  intro x t hx
  refine residualCurve_zero_of_reduced (u1 := regular1 P φm φp E side) ?_

  cases side with
  | minus =>
    have hne : P.Am (φm x t) x t 0 ≠ 0 :=
      ne_of_gt (hred.sign_m (x, t) ⟨hx.1.le, hx.2.le⟩)
    have hode := (hred.ode_m (x, t) hx).deriv
    show P.Am (φm x t) x t 0 * deriv (fun y => φm y t) x + P.fm (φm x t) x t 0 = 0
    rw [hode]
    field_simp
    ring
  | plus =>
    have hne : P.Ap (φp x t) x t 0 ≠ 0 :=
      ne_of_lt (hred.sign_p (x, t) ⟨hx.1.le, hx.2.le⟩)
    have hode := (hred.ode_p (x, t) hx).deriv
    show P.Ap (φp x t) x t 0 * deriv (fun y => φp y t) x + P.fp (φp x t) x t 0 = 0
    rw [hode]
    field_simp
    ring
theorem outer2_source_limit_reduced {P : EquationData} {φm φp : ℝ → ℝ → ℝ} {E : ℝ}
    (side : Side) (x t : ℝ) (hE : 0 < E) (hred : ReducedOnSides P φm φp)
    (hx : (x, t) ∈ sideOpen P side)
    (hcurve2 : ContDiffOn ℝ 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) (Icc 0 E))
    (hcurved : HasDerivAt (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t) 0 0) :
    Tendsto (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t))) :=
  outer2_source_limit_shape side x t hE hcurve2
    (outer2_curve_zero_of_reduced side hred x t hx) hcurved
end Rev128SecondOrderBarrier
