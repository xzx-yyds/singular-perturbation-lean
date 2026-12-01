import SingularPerturbation.Archive.Engines
import SingularPerturbation.Core
import SingularPerturbation.HalfLine
import SingularPerturbation.Physical
import SingularPerturbation.Range

open Set Classical MeasureTheory
open scoped Topology intervalIntegral
open Diplom
set_option linter.unusedVariables false
open Set Classical MeasureTheory
open scoped Topology
open Set Classical MeasureTheory
open scoped Topology
open Filter MeasureTheory
open scoped Topology
open MeasureTheory Filter
open scoped Topology
namespace DiplomEngine.FirstOrderGeneral
open Diplom DiplomRepair
open Filter
open scoped Topology intervalIntegral
theorem regularTruncation_eq (φ u1 : ℝ → ℝ → ℝ) (x t ε : ℝ) :
    regularTruncation (fun k => if k = 0 then φ else u1) 1 x t ε
      = φ x t + ε * u1 x t := by
  simp [regularTruncation, Finset.sum_range_succ]
theorem regularResidual_zero (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ u1 : ℝ → ℝ → ℝ) (x t : ℝ) :
    regularResidual A f (fun k => if k = 0 then φ else u1) x t 0
      = -(A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0) := by
  have hfun : (fun y => regularTruncation (fun k => if k = 0 then φ else u1) 1 y t 0)
      = fun y => φ y t := by
    funext y; rw [regularTruncation_eq]; ring
  have h0 : regularTruncation (fun k => if k = 0 then φ else u1) 1 x t 0 = φ x t := by
    rw [regularTruncation_eq]; ring
  simp [regularResidual, Ux, Uxx, Ut, hfun, h0]
  ring
theorem Ux_trunc (φ u1 : ℝ → ℝ → ℝ) (x t e : ℝ)
    (hφ : DifferentiableAt ℝ (fun y => φ y t) x)
    (hu1 : DifferentiableAt ℝ (fun y => u1 y t) x) :
    Ux (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t
      = deriv (fun y => φ y t) x + e * deriv (fun y => u1 y t) x := by
  unfold Ux
  have hfun : (fun y => regularTruncation (fun k => if k = 0 then φ else u1) 1 y t e)
      = fun y => φ y t + e * u1 y t := by
    funext y; rw [regularTruncation_eq]
  rw [hfun]
  rw [show (fun y => φ y t + e * u1 y t)
      = (fun y => φ y t) + (fun y => e * u1 y t) from rfl]
  rw [deriv_add hφ (hu1.const_mul e), deriv_const_mul e hu1]
theorem Uxx_trunc (φ u1 : ℝ → ℝ → ℝ) (x t e : ℝ)
    (hφ : ∀ y, DifferentiableAt ℝ (fun z => φ z t) y)
    (hu1 : ∀ y, DifferentiableAt ℝ (fun z => u1 z t) y)
    (hφ2 : DifferentiableAt ℝ (fun y => deriv (fun z => φ z t) y) x)
    (hu12 : DifferentiableAt ℝ (fun y => deriv (fun z => u1 z t) y) x) :
    Uxx (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t
      = deriv (fun y => deriv (fun z => φ z t) y) x
        + e * deriv (fun y => deriv (fun z => u1 z t) y) x := by
  unfold Uxx
  have hfun : (fun y => Ux (regularTruncation (fun k => if k = 0 then φ else u1) 1) e y t)
      = fun y => deriv (fun z => φ z t) y + e * deriv (fun z => u1 z t) y := by
    funext y; rw [Ux_trunc φ u1 y t e (hφ y) (hu1 y)]
  rw [hfun]
  rw [show (fun y => deriv (fun z => φ z t) y + e * deriv (fun z => u1 z t) y)
      = (fun y => deriv (fun z => φ z t) y) + (fun y => e * deriv (fun z => u1 z t) y)
      from rfl]
  rw [deriv_add hφ2 (hu12.const_mul e), deriv_const_mul e hu12]
theorem Ut_trunc (φ u1 : ℝ → ℝ → ℝ) (x t e : ℝ)
    (hφt : DifferentiableAt ℝ (fun s => φ x s) t)
    (hu1t : DifferentiableAt ℝ (fun s => u1 x s) t) :
    Ut (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t
      = deriv (fun s => φ x s) t + e * deriv (fun s => u1 x s) t := by
  unfold Ut
  have hfun : (fun s => regularTruncation (fun k => if k = 0 then φ else u1) 1 x s e)
      = fun s => φ x s + e * u1 x s := by
    funext s; rw [regularTruncation_eq]
  rw [hfun]
  rw [show (fun s => φ x s + e * u1 x s)
      = (fun s => φ x s) + (fun s => e * u1 x s) from rfl]
  rw [deriv_add hφt (hu1t.const_mul e), deriv_const_mul e hu1t]
theorem regularResidual_hasDerivAt_one
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ u1 : ℝ → ℝ → ℝ) (x t : ℝ)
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
      (φ x t, 0)) :
    HasDerivAt (fun e => regularResidual A f (fun k => if k = 0 then φ else u1) x t e)
      ((deriv (fun y => deriv (fun z => φ z t) y) x - deriv (fun s => φ x s) t)
        - ((deriv (fun u' => A u' x t 0) (φ x t) * u1 x t
              + deriv (fun e' => A (φ x t) x t e') 0) * deriv (fun y => φ y t) x
            + A (φ x t) x t 0 * deriv (fun y => u1 y t) x)
        - (deriv (fun u' => f u' x t 0) (φ x t) * u1 x t
            + deriv (fun e' => f (φ x t) x t e') 0)) 0 := by
  have hTr : HasDerivAt (fun e => regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e)
      (u1 x t) 0 := by
    have hfun : (fun e => regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e)
        = fun e => φ x t + e * u1 x t := by
      funext e; rw [regularTruncation_eq]
    rw [hfun]
    have h1 : HasDerivAt (fun e : ℝ => e * u1 x t) (u1 x t) 0 := by
      simpa [mul_comm] using (hasDerivAt_id (0 : ℝ)).const_mul (u1 x t)
    exact h1.const_add (φ x t)
  have hTx : HasDerivAt (fun e => Ux (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t)
      (deriv (fun y => u1 y t) x) 0 := by
    have hfun : (fun e => Ux (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t)
        = fun e => deriv (fun y => φ y t) x + e * deriv (fun y => u1 y t) x := by
      funext e; rw [Ux_trunc φ u1 x t e (hφ x) (hu1 x)]
    rw [hfun]
    have h1 : HasDerivAt (fun e : ℝ => e * deriv (fun y => u1 y t) x)
        (deriv (fun y => u1 y t) x) 0 := by
      simpa [mul_comm] using (hasDerivAt_id (0 : ℝ)).const_mul (deriv (fun y => u1 y t) x)
    exact h1.const_add (deriv (fun y => φ y t) x)
  have hTxx : HasDerivAt
      (fun e => Uxx (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t)
      (deriv (fun y => deriv (fun z => u1 z t) y) x) 0 := by
    have hfun : (fun e => Uxx (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t)
        = fun e => deriv (fun y => deriv (fun z => φ z t) y) x
            + e * deriv (fun y => deriv (fun z => u1 z t) y) x := by
      funext e; rw [Uxx_trunc φ u1 x t e hφ hu1 (hφ2 x) (hu12 x)]
    rw [hfun]
    have h1 : HasDerivAt (fun e : ℝ => e * deriv (fun y => deriv (fun z => u1 z t) y) x)
        (deriv (fun y => deriv (fun z => u1 z t) y) x) 0 := by
      simpa [mul_comm] using
        (hasDerivAt_id (0 : ℝ)).const_mul (deriv (fun y => deriv (fun z => u1 z t) y) x)
    exact h1.const_add (deriv (fun y => deriv (fun z => φ z t) y) x)
  have hTt : HasDerivAt (fun e => Ut (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t)
      (deriv (fun s => u1 x s) t) 0 := by
    have hfun : (fun e => Ut (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t)
        = fun e => deriv (fun s => φ x s) t + e * deriv (fun s => u1 x s) t := by
      funext e; rw [Ut_trunc φ u1 x t e hφt hu1t]
    rw [hfun]
    have h1 : HasDerivAt (fun e : ℝ => e * deriv (fun s => u1 x s) t)
        (deriv (fun s => u1 x s) t) 0 := by
      simpa [mul_comm] using (hasDerivAt_id (0 : ℝ)).const_mul (deriv (fun s => u1 x s) t)
    exact h1.const_add (deriv (fun s => φ x s) t)
  have hcurve : HasDerivAt
      (fun e => (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e, e))
      (u1 x t, 1) 0 :=
    hTr.prodMk (hasDerivAt_id 0)
  have hTr0 : regularTruncation (fun k => if k = 0 then φ else u1) 1 x t 0 = φ x t := by
    rw [regularTruncation_eq]; ring
  have hUx0 : Ux (regularTruncation (fun k => if k = 0 then φ else u1) 1) 0 x t
      = deriv (fun y => φ y t) x := by
    rw [Ux_trunc φ u1 x t 0 (hφ x) (hu1 x)]; ring
  have hUxx0 : Uxx (regularTruncation (fun k => if k = 0 then φ else u1) 1) 0 x t
      = deriv (fun y => deriv (fun z => φ z t) y) x := by
    rw [Uxx_trunc φ u1 x t 0 hφ hu1 (hφ2 x) (hu12 x)]; ring
  have hUt0 : Ut (regularTruncation (fun k => if k = 0 then φ else u1) 1) 0 x t
      = deriv (fun s => φ x s) t := by
    rw [Ut_trunc φ u1 x t 0 hφt hu1t]; ring
  have hAval : ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => A u' x t 0) (φ x t))).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => A (φ x t) x t e') 0)))
      (u1 x t, 1)
      = deriv (fun u' => A u' x t 0) (φ x t) * u1 x t
        + deriv (fun e' => A (φ x t) x t e') 0 := by
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hffval : ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => f u' x t 0) (φ x t))).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => f (φ x t) x t e') 0)))
      (u1 x t, 1)
      = deriv (fun u' => f u' x t 0) (φ x t) * u1 x t
        + deriv (fun e' => f (φ x t) x t e') 0 := by
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hA : HasDerivAt (fun e => A (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e) x t e)
      (deriv (fun u' => A u' x t 0) (φ x t) * u1 x t
        + deriv (fun e' => A (φ x t) x t e') 0) 0 := by
    have hfd' : HasFDerivAt (fun q : ℝ × ℝ => A q.1 x t q.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => A u' x t 0) (φ x t))).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => A (φ x t) x t e') 0)))
        ((fun e => (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e, e)) 0) := by
      simpa [hTr0] using hAfd
    have := hfd'.comp_hasDerivAt (f := fun e =>
      (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e, e)) 0 hcurve
    rw [hAval] at this
    simpa [Function.comp_def] using this
  have hf : HasDerivAt (fun e => f (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e) x t e)
      (deriv (fun u' => f u' x t 0) (φ x t) * u1 x t
        + deriv (fun e' => f (φ x t) x t e') 0) 0 := by
    have hfd' : HasFDerivAt (fun q : ℝ × ℝ => f q.1 x t q.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => f u' x t 0) (φ x t))).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => f (φ x t) x t e') 0)))
        ((fun e => (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e, e)) 0) := by
      simpa [hTr0] using hffd
    have := hfd'.comp_hasDerivAt (f := fun e =>
      (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e, e)) 0 hcurve
    rw [hffval] at this
    simpa [Function.comp_def] using this
  have h1 : HasDerivAt
      (fun e => e * (Uxx (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t
          - Ut (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t))
      (deriv (fun y => deriv (fun z => φ z t) y) x - deriv (fun s => φ x s) t) 0 := by
    have hm := (hasDerivAt_id (0 : ℝ)).mul (hTxx.sub hTt)
    convert hm using 1
    · ext e; simp [Pi.mul_apply]
    · simp [hUxx0, hUt0]
  have h2 : HasDerivAt
      (fun e => A (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e) x t e
        * Ux (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t)
      ((deriv (fun u' => A u' x t 0) (φ x t) * u1 x t
          + deriv (fun e' => A (φ x t) x t e') 0) * deriv (fun y => φ y t) x
        + A (φ x t) x t 0 * deriv (fun y => u1 y t) x) 0 := by
    have hm := hA.mul hTx
    convert hm using 1
    simp [hUx0, hTr0]
  have hmain : HasDerivAt
      (fun e => e * (Uxx (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t
          - Ut (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t)
        - A (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e) x t e
            * Ux (regularTruncation (fun k => if k = 0 then φ else u1) 1) e x t
        - f (regularTruncation (fun k => if k = 0 then φ else u1) 1 x t e) x t e)
      ((deriv (fun y => deriv (fun z => φ z t) y) x - deriv (fun s => φ x s) t)
        - ((deriv (fun u' => A u' x t 0) (φ x t) * u1 x t
              + deriv (fun e' => A (φ x t) x t e') 0) * deriv (fun y => φ y t) x
            + A (φ x t) x t 0 * deriv (fun y => u1 y t) x)
        - (deriv (fun u' => f u' x t 0) (φ x t) * u1 x t
            + deriv (fun e' => f (φ x t) x t e') 0)) 0 :=
    (h1.sub h2).sub hf
  simpa only [regularResidual] using hmain
noncomputable def regSource (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (deriv (fun y => deriv (fun z => φ z t) y) x - deriv (fun s => φ x s) t)
    - (deriv (fun e' => A (φ x t) x t e') 0 * deriv (fun y => φ y t) x
        + deriv (fun e' => f (φ x t) x t e') 0)
theorem regularCancel_zero_of_reduced (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ u1 : ℝ → ℝ → ℝ)
    (x t : ℝ)
    (hred : A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0) :
    iteratedDeriv 0 (regularResidual A f (fun k => if k = 0 then φ else u1) x t) 0 = 0 := by
  rw [iteratedDeriv_zero, regularResidual_zero]
  linarith
theorem regularCancel_one_of_linear
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ u1 : ℝ → ℝ → ℝ) (x t : ℝ)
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
    (hlin : Abar A φ x t * deriv (fun y => u1 y t) x + Wcoef A f φ x t * u1 x t
      = regSource A f φ x t) :
    iteratedDeriv 1 (regularResidual A f (fun k => if k = 0 then φ else u1) x t) 0 = 0 := by
  have h := regularResidual_hasDerivAt_one A f φ u1 x t hφ hφ2 hφt hu1 hu12 hu1t hAfd hffd
  rw [iteratedDeriv_one, h.deriv]
  have hkey :
      ((deriv (fun y => deriv (fun z => φ z t) y) x - deriv (fun s => φ x s) t)
        - ((deriv (fun u' => A u' x t 0) (φ x t) * u1 x t
              + deriv (fun e' => A (φ x t) x t e') 0) * deriv (fun y => φ y t) x
            + A (φ x t) x t 0 * deriv (fun y => u1 y t) x)
        - (deriv (fun u' => f u' x t 0) (φ x t) * u1 x t
            + deriv (fun e' => f (φ x t) x t e') 0))
      = regSource A f φ x t
        - (Abar A φ x t * deriv (fun y => u1 y t) x + Wcoef A f φ x t * u1 x t) := by
    unfold Abar Wcoef regSource
    ring
  rw [hkey, hlin]
  ring
theorem hasFDerivAt_binary_of_contDiff (B : ℝ → ℝ → ℝ)
    (hB : ContDiff ℝ 2 (fun q : ℝ × ℝ => B q.1 q.2)) (u0 e0 : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => B q.1 q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun u' => B u' e0) u0)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun e' => B u0 e') e0))) (u0, e0) := by
  refine hasFDerivAt_binary B u0 e0 ?_ ?_ ?_ ?_
  · intro u e
    exact (partial_hasFDerivAt_fst B hB (u, e)).differentiableAt
  · intro u e
    exact (partial_hasFDerivAt_snd B hB (u, e)).differentiableAt
  · exact toSpanSingleton_continuous (fun p : ℝ × ℝ => deriv (fun x' => B x' p.2) p.1)
      (partial_deriv_continuous_fst B hB)
  · exact toSpanSingleton_continuous (fun p : ℝ × ℝ => deriv (fun e' => B p.1 e') p.2)
      (partial_deriv_continuous_snd B hB)
noncomputable def regularCorrection (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  linSol (fun y => Abar A φ y t) (fun y => Wcoef A f φ y t)
    (fun y => regSource A f φ y t) (-1) x
theorem regularCorrection_bc (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) :
    regularCorrection A f φ (-1) t = 0 := by
  simp [regularCorrection, linSol_zero]
theorem regularCorrection_solves (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ)
    (ha : Continuous (fun x => Abar A φ x t))
    (hw : Continuous (fun x => Wcoef A f φ x t))
    (hh : Continuous (fun x => regSource A f φ x t))
    (hane : ∀ x, Abar A φ x t ≠ 0) (x : ℝ) :
    Abar A φ x t * deriv (fun y => regularCorrection A f φ y t) x
      + Wcoef A f φ x t * regularCorrection A f φ x t = regSource A f φ x t := by
  have h := linSol_solves (fun y => Abar A φ y t) (fun y => Wcoef A f φ y t)
    (fun y => regSource A f φ y t) (-1) ha hw hh hane x
  simpa [regularCorrection] using h
theorem regularCorrection_differentiableAt (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (t : ℝ)
    (ha : Continuous (fun x => Abar A φ x t))
    (hw : Continuous (fun x => Wcoef A f φ x t))
    (hh : Continuous (fun x => regSource A f φ x t))
    (hane : ∀ x, Abar A φ x t ≠ 0) (x : ℝ) :
    DifferentiableAt ℝ (fun y => regularCorrection A f φ y t) x := by
  have hPhi : DifferentiableAt ℝ
      (fun y => Phi (fun z => Abar A φ z t) (fun z => Wcoef A f φ z t) (-1) y) x :=
    (Phi_hasDerivAt (fun z => Abar A φ z t) (fun z => Wcoef A f φ z t) (-1)
      ha hw hane x).differentiableAt
  have hG : DifferentiableAt ℝ
      (fun y => ∫ s in (-1)..y, (((fun z => regSource A f φ z t) s
        / (fun z => Abar A φ z t) s)
        / Phi (fun z => Abar A φ z t) (fun z => Wcoef A f φ z t) (-1) s)) x :=
    (GPhi_hasDerivAt (fun z => Abar A φ z t) (fun z => Wcoef A f φ z t)
      (fun z => regSource A f φ z t) (-1) ha hw hh hane x).differentiableAt
  have hmul := hPhi.mul hG
  convert hmul using 1
  ext y
  simp [regularCorrection, linSol, Pi.mul_apply]
theorem regularCorrection_deriv_formula (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (t : ℝ)
    (ha : Continuous (fun x => Abar A φ x t))
    (hw : Continuous (fun x => Wcoef A f φ x t))
    (hh : Continuous (fun x => regSource A f φ x t))
    (hane : ∀ x, Abar A φ x t ≠ 0) (x : ℝ) :
    deriv (fun y => regularCorrection A f φ y t) x
      = (regSource A f φ x t - Wcoef A f φ x t * regularCorrection A f φ x t)
        / Abar A φ x t := by
  have hs := regularCorrection_solves A f φ t ha hw hh hane x
  have hA : Abar A φ x t ≠ 0 := hane x
  field_simp at hs ⊢
  linarith
theorem regularCorrection_diff_x2 (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (t : ℝ)
    (ha : Continuous (fun x => Abar A φ x t))
    (hw : Continuous (fun x => Wcoef A f φ x t))
    (hh : Continuous (fun x => regSource A f φ x t))
    (hane : ∀ x, Abar A φ x t ≠ 0) (x : ℝ)
    (hAd : DifferentiableAt ℝ (fun y => Abar A φ y t) x)
    (hwD : DifferentiableAt ℝ (fun y => Wcoef A f φ y t) x)
    (hhD : DifferentiableAt ℝ (fun y => regSource A f φ y t) x) :
    DifferentiableAt ℝ (fun y => deriv (fun z => regularCorrection A f φ z t) y) x := by
  have hfun : (fun y => deriv (fun z => regularCorrection A f φ z t) y)
      = fun y => (regSource A f φ y t - Wcoef A f φ y t * regularCorrection A f φ y t)
          / Abar A φ y t := by
    funext y
    exact regularCorrection_deriv_formula A f φ t ha hw hh hane y
  rw [hfun]
  have hlin : DifferentiableAt ℝ (fun y => regularCorrection A f φ y t) x :=
    regularCorrection_differentiableAt A f φ t ha hw hh hane x
  exact (hhD.sub (hwD.mul hlin)).div hAd (hane x)
structure RegularCorrectionSmooth (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  diff_x : ∀ x t, DifferentiableAt ℝ (fun y => regularCorrection A f φ y t) x
  diff_x2 : ∀ x t, DifferentiableAt ℝ
    (fun y => deriv (fun z => regularCorrection A f φ z t) y) x
  diff_t : ∀ x t, DifferentiableAt ℝ (fun s => regularCorrection A f φ x s) t
theorem regularCorrectionSmooth_of (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (ha : ∀ t, Continuous (fun z => Abar A φ z t))
    (hw : ∀ t, Continuous (fun z => Wcoef A f φ z t))
    (hh : ∀ t, Continuous (fun z => regSource A f φ z t))
    (hane : ∀ z t, Abar A φ z t ≠ 0)
    (hAd : ∀ x t, DifferentiableAt ℝ (fun y => Abar A φ y t) x)
    (hwD : ∀ x t, DifferentiableAt ℝ (fun y => Wcoef A f φ y t) x)
    (hhD : ∀ x t, DifferentiableAt ℝ (fun y => regSource A f φ y t) x)
    (ht : ∀ x t, DifferentiableAt ℝ (fun s => regularCorrection A f φ x s) t) :
    RegularCorrectionSmooth A f φ where
  diff_x := fun x t =>
    regularCorrection_differentiableAt A f φ t (ha t) (hw t) (hh t) (fun z => hane z t) x
  diff_x2 := fun x t =>
    regularCorrection_diff_x2 A f φ t (ha t) (hw t) (hh t) (fun z => hane z t) x
      (hAd x t) (hwD x t) (hhD x t)
  diff_t := ht
theorem regularCancel_general (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hφ : ∀ y, DifferentiableAt ℝ (fun z => φ z t) y)
    (hφ2 : ∀ y, DifferentiableAt ℝ (fun z => deriv (fun w => φ w t) z) y)
    (hφt : DifferentiableAt ℝ (fun s => φ x s) t)
    (hAslice : ContDiff ℝ 2 (fun q : ℝ × ℝ => A q.1 x t q.2))
    (hfslice : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 x t q.2))
    (hred : A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0)
    (ha : Continuous (fun z => Abar A φ z t))
    (hw : Continuous (fun z => Wcoef A f φ z t))
    (hh : Continuous (fun z => regSource A f φ z t))
    (hane : ∀ z, Abar A φ z t ≠ 0)
    (hs : RegularCorrectionSmooth A f φ) :
    ∀ j ≤ 1, iteratedDeriv j (regularResidual A f
      (fun k => if k = 0 then φ else regularCorrection A f φ) x t) 0 = 0 := by
  intro j hj
  have hu1 : ∀ y, DifferentiableAt ℝ (fun z => regularCorrection A f φ z t) y :=
    fun y => hs.diff_x y t
  have hu12 : ∀ y, DifferentiableAt ℝ
      (fun z => deriv (fun w => regularCorrection A f φ w t) z) y :=
    fun y => hs.diff_x2 y t
  have hu1t : DifferentiableAt ℝ (fun s => regularCorrection A f φ x s) t := hs.diff_t x t
  have hlin := regularCorrection_solves A f φ t ha hw hh hane x
  interval_cases j
  · exact regularCancel_zero_of_reduced A f φ (regularCorrection A f φ) x t hred
  · exact regularCancel_one_of_linear A f φ (regularCorrection A f φ) x t
      hφ hφ2 hφt hu1 hu12 hu1t
      (hasFDerivAt_binary_of_contDiff (fun u e => A u x t e) hAslice (φ x t) 0)
      (hasFDerivAt_binary_of_contDiff (fun u e => f u x t e) hfslice (φ x t) 0) hlin
theorem regularCancel_general_all
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x t, DifferentiableAt ℝ (fun z => φ z t) x)
    (hφ2 : ∀ x t, DifferentiableAt ℝ (fun z => deriv (fun w => φ w t) z) x)
    (hφt : ∀ x t, DifferentiableAt ℝ (fun s => φ x s) t)
    (hAslice : ∀ x t, ContDiff ℝ 2 (fun q : ℝ × ℝ => A q.1 x t q.2))
    (hfslice : ∀ x t, ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 x t q.2))
    (hred : ∀ x t, A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0)
    (ha : ∀ t, Continuous (fun z => Abar A φ z t))
    (hw : ∀ t, Continuous (fun z => Wcoef A f φ z t))
    (hh : ∀ t, Continuous (fun z => regSource A f φ z t))
    (hane : ∀ z t, Abar A φ z t ≠ 0)
    (hs : RegularCorrectionSmooth A f φ) :
    ∀ (j : ℕ), j ≤ 1 → ∀ x t, iteratedDeriv j (regularResidual A f
      (fun k => if k = 0 then φ else regularCorrection A f φ) x t) 0 = 0 := by
  intro j hj x t
  exact regularCancel_general A f φ x t (fun y => hφ y t) (fun y => hφ2 y t) (hφt x t)
    (hAslice x t) (hfslice x t) (hred x t) (ha t) (hw t) (hh t) (fun z => hane z t) hs j hj
theorem regularCancel_zero_of_reducedSolutions
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (φm φp u1 : ℝ → ℝ → ℝ)
    (hred : ReducedSolutions Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp) :
    ∀ x t, iteratedDeriv 0 (regularResidual Aminus fminus
      (fun k => if k = 0 then φm else u1) x t) 0 = 0 := by
  intro x t
  exact regularCancel_zero_of_reduced Aminus fminus φm u1 x t (hred.eq_m x t)
theorem regularCancel_zero_of_conditions
    (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (h : Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n)
    (u1 : ℝ → ℝ → ℝ) :
    ∃ φ : ℝ → ℝ → ℝ, ∀ x t, iteratedDeriv 0 (regularResidual Aminus fminus
      (fun k => if k = 0 then φ else u1) x t) 0 = 0 := by
  obtain ⟨φm, φp, p0, hred, hphase, htrans⟩ := h.reduced
  exact ⟨φm, regularCancel_zero_of_reducedSolutions Aminus Aplus fminus fplus
    x0 uMinus uPlus T φm φp u1 hred⟩
theorem q0_second_order_of_first_integral_lt (Q A : ℝ → ℝ) (φ : ℝ)
    (hA : Continuous A)
    (hQ : ∀ ξ, ξ ≤ 0 → HasDerivAt Q (FF A φ (φ + Q ξ)) ξ) :
    ∀ ξ, ξ < 0 → HasDerivAt (deriv Q) (A (φ + Q ξ) * deriv Q ξ) ξ := by
  intro ξ hξ
  have hF : HasDerivAt (fun u => FF A φ u) (A (φ + Q ξ)) (φ + Q ξ) := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hA.intervalIntegrable φ (φ + Q ξ))
      (hA.stronglyMeasurableAtFilter volume (𝓝 (φ + Q ξ)))
      hA.continuousAt
    simpa [FF] using h
  have hφ : HasDerivAt (fun u : ℝ => φ + Q u) (FF A φ (φ + Q ξ)) ξ :=
    (hQ ξ hξ.le).const_add φ
  have h2 : HasDerivAt (fun u => FF A φ (φ + Q u))
      (A (φ + Q ξ) * FF A φ (φ + Q ξ)) ξ := by
    have hc := hF.comp ξ hφ
    simpa [Function.comp_def] using hc
  have hEq : deriv Q =ᶠ[𝓝 ξ] (fun y => FF A φ (φ + Q y)) := by
    filter_upwards [Iio_mem_nhds hξ] with y hy
    exact (hQ y hy.le).deriv
  simpa [(hQ ξ hξ.le).deriv] using h2.congr_of_eventuallyEq hEq
theorem layer0_left_exists_full (A : ℝ → ℝ) (φ q0 : ℝ)
    (hA : Continuous A) (hq0 : 0 < q0)
    (hApos : ∀ u ∈ Icc φ (φ + q0), 0 < A u) :
    ∃ Q : ℝ → ℝ,
      Q 0 = q0 ∧
      (∀ ξ, ξ < 0 → HasDerivAt (deriv Q) (A (φ + Q ξ) * deriv Q ξ) ξ) ∧
      (∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0) ∧
      Filter.Tendsto Q Filter.atBot (𝓝 0) ∧
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ ξ, ξ ≤ 0 → |Q ξ| ≤ C * Real.exp (κ * ξ) := by
  obtain ⟨Q, hQ0, hQ1, hQpos, hdec, hbound⟩ := q0_left_exists A φ q0 hA hq0 hApos
  exact ⟨Q, hQ0, fun ξ hξ => q0_second_order_of_first_integral_lt Q A φ hA
    (fun y hy => hQ1 y hy) ξ hξ, hQpos, hdec, hbound⟩
end DiplomEngine.FirstOrderGeneral
namespace DiplomEngine.FirstOrderGeneral
open Diplom DiplomRepair Filter
open scoped Topology intervalIntegral
theorem integral_hasDerivAt_of_continuous_partial
    (F Ft : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hFt : Continuous (fun p : ℝ × ℝ => Ft p.1 p.2))
    (hd : ∀ x t, HasDerivAt (F x) (Ft x t) t) (a b t : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, F x s) (∫ x in a..b, Ft x t) t := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hFt.continuousOn : ContinuousOn (fun p : ℝ × ℝ => Ft p.1 p.2)
      (uIcc a b ×ˢ Icc (t-1) (t+1)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => F x s) (F' := fun s x => Ft x s)
    (bound := fun _ => C) (s := Icc (t-1) (t+1))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun s =>
      (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact (hF.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  · exact (hFt.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact ae_of_all _ fun x hx s hs => hC (x,s) ⟨uIoc_subset_uIcc hx, hs⟩
  · exact ae_of_all _ fun x _ s _ => hd x s
noncomputable def timePartial (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x,t) (0,1)
theorem timePartial_continuous (F : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => timePartial F p.1 p.2) :=
  (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
theorem timePartial_hasDerivAt (F : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2)) (x t : ℝ) :
    HasDerivAt (F x) (timePartial F x t) t := by
  have hc : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hF.differentiable (by norm_num) (x,t)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => (x,s)) t hc
theorem primitive_continuous (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ x in a..p.1, F x p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × ℝ => fun x => F x p.2) _ continuous_fst
  exact hF.comp (continuous_snd.prodMk (continuous_fst.snd))
theorem linSol_differentiableAt_time
    (a w h : ℝ → ℝ → ℝ)
    (ha : ContDiff ℝ 1 (fun p : ℝ × ℝ => a p.1 p.2))
    (hw : ContDiff ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2))
    (hh : ContDiff ℝ 1 (fun p : ℝ × ℝ => h p.1 p.2))
    (hane : ∀ x t, a x t ≠ 0) (b x t : ℝ) :
    DifferentiableAt ℝ
      (fun s => linSol (fun y => a y s) (fun y => w y s) (fun y => h y s) b x) t := by
  let L : ℝ → ℝ → ℝ := fun y s => -(w y s / a y s)
  let N : ℝ → ℝ → ℝ := fun y s => h y s / a y s
  have hL : ContDiff ℝ 1 (fun p : ℝ × ℝ => L p.1 p.2) :=
    (hw.div ha (fun p => hane p.1 p.2)).neg
  have hN : ContDiff ℝ 1 (fun p : ℝ × ℝ => N p.1 p.2) :=
    hh.div ha (fun p => hane p.1 p.2)
  let P : ℝ → ℝ → ℝ := fun y s => Real.exp (∫ z in b..y, L z s)
  let Pt : ℝ → ℝ → ℝ := fun y s => P y s * ∫ z in b..y, timePartial L z s
  have hP : Continuous (fun p : ℝ × ℝ => P p.1 p.2) :=
    Real.continuous_exp.comp (primitive_continuous L hL.continuous b)
  have hPt : Continuous (fun p : ℝ × ℝ => Pt p.1 p.2) :=
    hP.mul (primitive_continuous (timePartial L) (timePartial_continuous L hL) b)
  have hPpos (y s : ℝ) : 0 < P y s := Real.exp_pos _
  have hPd (y s : ℝ) : HasDerivAt (P y) (Pt y s) s :=
    (integral_hasDerivAt_of_continuous_partial L (timePartial L) hL.continuous
      (timePartial_continuous L hL) (timePartial_hasDerivAt L hL) b y s).exp
  let G : ℝ → ℝ → ℝ := fun y s => N y s / P y s
  let Gt : ℝ → ℝ → ℝ := fun y s =>
    (timePartial N y s * P y s - N y s * Pt y s) / (P y s)^2
  have hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2) :=
    hN.continuous.div hP (fun p => (hPpos p.1 p.2).ne')
  have hGt : Continuous (fun p : ℝ × ℝ => Gt p.1 p.2) :=
    (((timePartial_continuous N hN).mul hP).sub (hN.continuous.mul hPt)).div
      (hP.pow 2) (fun p => pow_ne_zero _ (hPpos p.1 p.2).ne')
  have hGd (y s : ℝ) : HasDerivAt (G y) (Gt y s) s :=
    (timePartial_hasDerivAt N hN y s).div (hPd y s) (hPpos y s).ne'
  have hId := integral_hasDerivAt_of_continuous_partial G Gt hG hGt hGd b x t
  have hprod := (hPd x t).differentiableAt.mul hId.differentiableAt
  convert! hprod using 1
theorem regularCorrectionSmooth_of_coefficients
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (ha : ContDiff ℝ 1 (fun p : ℝ × ℝ => Abar A φ p.1 p.2))
    (hw : ContDiff ℝ 1 (fun p : ℝ × ℝ => Wcoef A f φ p.1 p.2))
    (hh : ContDiff ℝ 1 (fun p : ℝ × ℝ => regSource A f φ p.1 p.2))
    (hane : ∀ x t, Abar A φ x t ≠ 0) : RegularCorrectionSmooth A f φ := by
  apply regularCorrectionSmooth_of A f φ
    (fun t => ha.continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => hw.continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => hh.continuous.comp (continuous_id.prodMk continuous_const)) hane
  · intro x t
    exact (ha.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  · intro x t
    exact (hw.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  · intro x t
    exact (hh.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  · intro x t
    exact linSol_differentiableAt_time (Abar A φ) (Wcoef A f φ) (regSource A f φ)
      ha hw hh hane (-1) x t
theorem partial_x_contDiff (φ : ℝ → ℝ → ℝ) (n : ℕ)
    (hφ : ContDiff ℝ (n+1 : ℕ) (fun p : ℝ × ℝ => φ p.1 p.2)) :
    ContDiff ℝ n (fun p : ℝ × ℝ => deriv (fun y => φ y p.2) p.1) := by
  have heq (p : ℝ × ℝ) : deriv (fun y => φ y p.2) p.1 =
      fderiv ℝ (fun q : ℝ × ℝ => φ q.1 q.2) p (1,0) := by
    have hc : HasDerivAt (fun y : ℝ => (y,p.2)) (1,0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hφ.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt
      (f := fun y : ℝ => (y,p.2)) p.1 hc).deriv
  simp_rw [heq]
  exact (hφ.fderiv_right (by norm_cast)).clm_apply contDiff_const
theorem partial_t_contDiff (φ : ℝ → ℝ → ℝ) (n : ℕ)
    (hφ : ContDiff ℝ (n+1 : ℕ) (fun p : ℝ × ℝ => φ p.1 p.2)) :
    ContDiff ℝ n (fun p : ℝ × ℝ => deriv (fun s => φ p.1 s) p.2) := by
  have heq (p : ℝ × ℝ) : deriv (fun s => φ p.1 s) p.2 =
      fderiv ℝ (fun q : ℝ × ℝ => φ q.1 q.2) p (0,1) := by
    have hc : HasDerivAt (fun s : ℝ => (p.1,s)) (0,1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hφ.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => (p.1,s)) p.2 hc).deriv
  simp_rw [heq]
  exact (hφ.fderiv_right (by norm_cast)).clm_apply contDiff_const
theorem coefficient_u_contDiff (A : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ =>
      deriv (fun u => A u q.2.1 q.2.2.1 q.2.2.2) q.1) := by
  have heq (q : ℝ × ℝ × ℝ × ℝ) :
      deriv (fun u => A u q.2.1 q.2.2.1 q.2.2.2) q.1 =
      fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ => A r.1 r.2.1 r.2.2.1 r.2.2.2)
        q (1,0,0,0) := by
    have hc : HasDerivAt (fun u : ℝ => (u,q.2.1,q.2.2.1,q.2.2.2)) (1,0,0,0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (q.2.1,q.2.2.1,q.2.2.2))
    exact ((hA.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt
      (f := fun u : ℝ => (u,q.2.1,q.2.2.1,q.2.2.2)) q.1 hc).deriv
  simp_rw [heq]
  exact (hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
theorem coefficient_e_contDiff (A : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ =>
      deriv (fun e => A q.1 q.2.1 q.2.2.1 e) q.2.2.2) := by
  have heq (q : ℝ × ℝ × ℝ × ℝ) :
      deriv (fun e => A q.1 q.2.1 q.2.2.1 e) q.2.2.2 =
      fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ => A r.1 r.2.1 r.2.2.1 r.2.2.2)
        q (0,0,0,1) := by
    have hc : HasDerivAt (fun e : ℝ => (q.1,q.2.1,q.2.2.1,e)) (0,0,0,1) q.2.2.2 :=
      (hasDerivAt_const q.2.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2.2 q.2.1).prodMk
          ((hasDerivAt_const q.2.2.2 q.2.2.1).prodMk (hasDerivAt_id q.2.2.2)))
    exact ((hA.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt
      (f := fun e : ℝ => (q.1,q.2.1,q.2.2.1,e)) q.2.2.2 hc).deriv
  simp_rw [heq]
  exact (hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
theorem regular_coefficients_contDiff
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hφ : ContDiff ℝ 3 (fun p : ℝ × ℝ => φ p.1 p.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => Abar A φ p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ => Wcoef A f φ p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ => regSource A f φ p.1 p.2) := by
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ => (φ p.1 p.2,p.1,p.2,(0 : ℝ))) :=
    (hφ.of_le (by norm_num)).prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hφx := partial_x_contDiff φ 2 hφ
  have hφxx := partial_x_contDiff (fun x t => deriv (fun y => φ y t) x) 1 hφx
  have hφt := partial_t_contDiff φ 1 (hφ.of_le (by norm_num))
  refine ⟨(hA.of_le (by norm_num)).comp hg, ?_, ?_⟩
  · exact (((coefficient_u_contDiff A hA).comp hg).mul (hφx.of_le (by norm_num))).add
      ((coefficient_u_contDiff f hf).comp hg)
  · exact (hφxx.sub hφt).sub
      ((((coefficient_e_contDiff A hA).comp hg).mul (hφx.of_le (by norm_num))).add
        ((coefficient_e_contDiff f hf).comp hg))
theorem regularCorrectionSmooth_of_data
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hφ : ContDiff ℝ 3 (fun p : ℝ × ℝ => φ p.1 p.2))
    (hane : ∀ x t, Abar A φ x t ≠ 0) : RegularCorrectionSmooth A f φ := by
  obtain ⟨ha, hw, hh⟩ := regular_coefficients_contDiff A f φ hA hf hφ
  exact regularCorrectionSmooth_of_coefficients A f φ ha hw hh hane
theorem regularCancel_of_data
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hφ : ContDiff ℝ 3 (fun p : ℝ × ℝ => φ p.1 p.2))
    (hane : ∀ x t, Abar A φ x t ≠ 0)
    (hred : ∀ x t, A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0) :
    ∀ j ≤ 1, ∀ x t, iteratedDeriv j (regularResidual A f
      (fun k => if k = 0 then φ else regularCorrection A f φ) x t) 0 = 0 := by
  obtain ⟨ha, hw, hh⟩ := regular_coefficients_contDiff A f φ hA hf hφ
  have hs := regularCorrectionSmooth_of_coefficients A f φ ha hw hh hane
  have hφx := partial_x_contDiff φ 2 hφ
  apply regularCancel_general_all A f φ
  · intro x t
    exact (hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  · intro x t
    exact (hφx.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
  · intro x t
    exact (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
  · intro x t
    exact hA.comp (f := fun q : ℝ × ℝ => (q.1,x,t,q.2))
      (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))
  · intro x t
    exact hf.comp (f := fun q : ℝ × ℝ => (q.1,x,t,q.2))
      (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))
  · exact hred
  · exact fun t => ha.continuous.comp (continuous_id.prodMk continuous_const)
  · exact fun t => hw.continuous.comp (continuous_id.prodMk continuous_const)
  · exact fun t => hh.continuous.comp (continuous_id.prodMk continuous_const)
  · exact hane
  · exact hs
end DiplomEngine.FirstOrderGeneral
namespace DiplomEngine.FirstOrderGeneral.Phase
open Diplom
theorem phase_ratio_bounds (A : ℝ → ℝ) (φ q0 : ℝ)
    (hA : Continuous A) (hq0 : 0 < q0) (hAφ : 0 < A φ)
    (hphase : ∀ u ∈ Ioc φ (φ+q0), 0 < FF A φ u) :
    ∃ c > (0 : ℝ), ∃ M > (0 : ℝ), ∀ u ∈ Ioc φ (φ+q0),
      c * (u-φ) ≤ FF A φ u ∧ FF A φ u ≤ M * (u-φ) := by
  have hd (u : ℝ) : HasDerivAt (FF A φ) (A u) u :=
    (hA.integral_hasStrictDerivAt φ u).hasDerivAt
  have hcont : ContinuousOn (dslope (FF A φ) φ) (Icc φ (φ+q0)) := by
    intro u _
    by_cases hu : u = φ
    · subst u
      exact (continuousAt_dslope_same.mpr (hd φ).differentiableAt).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hu).mpr (hd u).continuousAt).continuousWithinAt
  have hpos : ∀ u ∈ Icc φ (φ+q0), 0 < dslope (FF A φ) φ u := by
    intro u hu
    by_cases heq : u = φ
    · subst u
      simpa only [dslope_same, (hd φ).deriv] using hAφ
    · have hlt : φ < u := lt_of_le_of_ne hu.1 (Ne.symm heq)
      rw [dslope_of_ne _ heq, slope_def_field]
      simpa [FF] using div_pos (hphase u ⟨hlt, hu.2⟩) (sub_pos.mpr hlt)
  obtain ⟨umin, hminmem, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc φ (φ+q0)).Nonempty from ⟨φ, le_rfl, by linarith⟩) hcont
  obtain ⟨umax, hmaxmem, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc φ (φ+q0)).Nonempty from ⟨φ, le_rfl, by linarith⟩) hcont
  refine ⟨dslope (FF A φ) φ umin, hpos umin hminmem,
    dslope (FF A φ) φ umax, hpos umax hmaxmem, ?_⟩
  intro u hu
  have heq : (u-φ) * dslope (FF A φ) φ u = FF A φ u := by
    simpa [smul_eq_mul, FF] using sub_smul_dslope (FF A φ) φ u
  constructor
  · have h := mul_le_mul_of_nonneg_left (hmin ⟨hu.1.le,hu.2⟩) (sub_nonneg.mpr hu.1.le)
    nlinarith [h]
  · have h := mul_le_mul_of_nonneg_left (hmax ⟨hu.1.le,hu.2⟩) (sub_nonneg.mpr hu.1.le)
    nlinarith [h]
lemma Q0coef_pos {A : ℝ → ℝ} {φ q0 : ℝ} (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) {t : ℝ} (ht : 0 < t) :
    0 < Q0coef A φ q0 t := by
  have hmin_pos : 0 < min t q0 := lt_min ht hq0
  have hmin_le : min t q0 ≤ q0 := min_le_right t q0
  have hmem : φ + min t q0 ∈ Ioc φ (φ + q0) := ⟨by linarith, by linarith⟩
  exact inv_pos.mpr (hphase _ hmem)
lemma Q0coef_continuousOn {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) :
    ContinuousOn (Q0coef A φ q0) (Ioi 0) := by
  have hmin : Continuous (fun s : ℝ => min s q0) := continuous_id.min continuous_const
  have hG : Continuous (fun s : ℝ => FF A φ (φ + min s q0)) :=
    (FF_continuous A φ hA).comp (continuous_const.add hmin)
  change ContinuousOn (fun s : ℝ => (FF A φ (φ + min s q0))⁻¹) (Ioi 0)
  refine hG.continuousOn.inv₀ (fun t ht => ?_)
  have hpos : (0 : ℝ) < (FF A φ (φ + min t q0))⁻¹ := Q0coef_pos hq0 hphase ht
  exact ne_of_gt (inv_pos.mp hpos)
lemma Q0coef_continuousAt {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (Q0coef A φ q0) t :=
  (Q0coef_continuousOn hA hq0 hphase).continuousAt (isOpen_Ioi.mem_nhds ht)
lemma Q0R_hasDerivAt {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (Q0R A φ q0) (Q0coef A φ q0 q) q := by
  have hcontOn := Q0coef_continuousOn (A := A) (φ := φ) (q0 := q0) hA hq0 hphase
  have hint : IntervalIntegrable (Q0coef A φ q0) volume q0 q :=
    ContinuousOn.intervalIntegrable (hcontOn.mono (uIcc_subset_Ioi_zero hq0 hq))
  have hmeas : StronglyMeasurableAtFilter (Q0coef A φ q0) (𝓝 q) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx => hcontOn.continuousAt (isOpen_Ioi.mem_nhds hx)) q hq
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcontOn.continuousAt (isOpen_Ioi.mem_nhds hq))
lemma Q0R_strictMonoOn {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₁₂ : q₁ < q₂) :
    Q0R A φ q0 q₁ < Q0R A φ q0 q₂ := by
  have hcontOn := Q0coef_continuousOn (A := A) (φ := φ) (q0 := q0) hA hq0 hphase
  have hint₁₂ : IntervalIntegrable (Q0coef A φ q0) volume q₁ q₂ :=
    ContinuousOn.intervalIntegrable (hcontOn.mono (uIcc_subset_Ioi_zero h₁ (h₁.trans h₁₂)))
  have hint₀₁ : IntervalIntegrable (Q0coef A φ q0) volume q0 q₁ :=
    ContinuousOn.intervalIntegrable (hcontOn.mono (uIcc_subset_Ioi_zero hq0 h₁))
  have hint₀₂ : IntervalIntegrable (Q0coef A φ q0) volume q0 q₂ :=
    ContinuousOn.intervalIntegrable (hcontOn.mono (uIcc_subset_Ioi_zero hq0 (h₁.trans h₁₂)))
  have hcontIcc : ContinuousOn (Q0coef A φ q0) (Icc q₁ q₂) :=
    hcontOn.mono (fun t ht => lt_of_lt_of_le h₁ ht.1)
  have hpos : 0 < ∫ t in q₁..q₂, Q0coef A φ q0 t :=
    intervalIntegral.integral_pos h₁₂ hcontIcc
      (fun t ht => (Q0coef_pos hq0 hphase (lt_trans h₁ ht.1)).le)
      ⟨q₁, ⟨le_rfl, h₁₂.le⟩, Q0coef_pos hq0 hphase h₁⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint₀₁ hint₁₂
  have hrel : Q0R A φ q0 q₂ = Q0R A φ q0 q₁ + ∫ t in q₁..q₂, Q0coef A φ q0 t := by
    simp only [Q0R]
    linarith [hadd]
  linarith [hpos]
lemma Q0R_monoOn {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₁₂ : q₁ ≤ q₂) :
    Q0R A φ q0 q₁ ≤ Q0R A φ q0 q₂ := by
  rcases eq_or_lt_of_le h₁₂ with rfl | h
  · exact le_rfl
  · exact (Q0R_strictMonoOn hA hq0 hphase h₁ h).le
lemma Q0R_injOn {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂)
    (h : Q0R A φ q0 q₁ = Q0R A φ q0 q₂) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact absurd h (ne_of_lt (Q0R_strictMonoOn hA hq0 hphase h₁ hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (Q0R_strictMonoOn hA hq0 hphase h₂ hgt))
lemma Q0R_le_of_ratio {A : ℝ → ℝ} {φ q0 M : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) (hM : 0 < M)
    (hM_le : ∀ u ∈ Ioc φ (φ + q0), FF A φ u ≤ M * (u - φ)) {q : ℝ} (hq : q ∈ Ioc 0 q0) :
    Q0R A φ q0 q ≤ -(1 / M) * Real.log (q0 / q) := by
  obtain ⟨hqpos, hqle⟩ := hq
  rw [Q0R_of_le A φ q0 hqle]
  have hinner_cont : Continuous (fun t : ℝ => FF A φ (φ + t)) :=
    (FF_continuous A φ hA).comp (continuous_const.add continuous_id)
  have hcontOn1 : ContinuousOn (fun t : ℝ => (FF A φ (φ + t))⁻¹) (Ioc 0 q0) := by
    refine hinner_cont.continuousOn.inv₀ (fun t ht => ?_)
    have hmem : φ + t ∈ Ioc φ (φ + q0) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ne_of_gt (hphase _ hmem)
  have hint1 : IntervalIntegrable (fun t : ℝ => (FF A φ (φ + t))⁻¹) volume q q0 :=
    ContinuousOn.intervalIntegrable (hcontOn1.mono fun t ht =>
      ⟨lt_of_lt_of_le hqpos (le_of_mem_uIcc_left hqle ht), le_of_mem_uIcc_right hqle ht⟩)
  have hcontOn2 : ContinuousOn (fun t : ℝ => (M * t)⁻¹) (Ioi 0) := by
    refine (continuous_const.mul continuous_id).continuousOn.inv₀ (fun t ht => ?_)
    exact ne_of_gt (mul_pos hM ht)
  have hint2 : IntervalIntegrable (fun t : ℝ => (M * t)⁻¹) volume q q0 :=
    ContinuousOn.intervalIntegrable (hcontOn2.mono (uIcc_subset_Ioi_zero hqpos hq0))
  have hle : (∫ t in q..q0, (M * t)⁻¹) ≤ ∫ t in q..q0, (FF A φ (φ + t))⁻¹ :=
    intervalIntegral.integral_mono_on hqle hint2 hint1 (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hqpos ht.1
      have hmem : φ + t ∈ Ioc φ (φ + q0) := ⟨by linarith, by linarith [ht.2]⟩
      have hFFpos : 0 < FF A φ (φ + t) := hphase _ hmem
      have hle' : FF A φ (φ + t) ≤ M * t := by
        have := hM_le _ hmem
        simpa using this
      exact (inv_le_inv₀ (mul_pos hM ht0) hFFpos).2 hle')
  have hcalc : (∫ t in q..q0, (M * t)⁻¹) = (1 / M) * Real.log (q0 / q) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc q q0 := by
      intro hmem
      have h1 : min q q0 ≤ 0 := hmem.1
      rw [min_eq_left hqle] at h1
      linarith
    have h1 : (∫ t in q..q0, (M * t)⁻¹) = M⁻¹ * ∫ t in q..q0, t⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by rw [mul_inv_rev]; ring
    rw [h1, integral_inv h0]
    ring
  linarith [hle, hcalc]
lemma Q0R_ge_of_ratio {A : ℝ → ℝ} {φ q0 c : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) (hc : 0 < c)
    (hc_le : ∀ u ∈ Ioc φ (φ + q0), c * (u - φ) ≤ FF A φ u) {q : ℝ} (hq : q ∈ Ioc 0 q0) :
    -(1 / c) * Real.log (q0 / q) ≤ Q0R A φ q0 q := by
  obtain ⟨hqpos, hqle⟩ := hq
  rw [Q0R_of_le A φ q0 hqle]
  have hinner_cont : Continuous (fun t : ℝ => FF A φ (φ + t)) :=
    (FF_continuous A φ hA).comp (continuous_const.add continuous_id)
  have hcontOn1 : ContinuousOn (fun t : ℝ => (FF A φ (φ + t))⁻¹) (Ioc 0 q0) := by
    refine hinner_cont.continuousOn.inv₀ (fun t ht => ?_)
    have hmem : φ + t ∈ Ioc φ (φ + q0) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ne_of_gt (hphase _ hmem)
  have hint1 : IntervalIntegrable (fun t : ℝ => (FF A φ (φ + t))⁻¹) volume q q0 :=
    ContinuousOn.intervalIntegrable (hcontOn1.mono fun t ht =>
      ⟨lt_of_lt_of_le hqpos (le_of_mem_uIcc_left hqle ht), le_of_mem_uIcc_right hqle ht⟩)
  have hcontOn2 : ContinuousOn (fun t : ℝ => (c * t)⁻¹) (Ioi 0) := by
    refine (continuous_const.mul continuous_id).continuousOn.inv₀ (fun t ht => ?_)
    exact ne_of_gt (mul_pos hc ht)
  have hint2 : IntervalIntegrable (fun t : ℝ => (c * t)⁻¹) volume q q0 :=
    ContinuousOn.intervalIntegrable (hcontOn2.mono (uIcc_subset_Ioi_zero hqpos hq0))
  have hle : (∫ t in q..q0, (FF A φ (φ + t))⁻¹) ≤ ∫ t in q..q0, (c * t)⁻¹ :=
    intervalIntegral.integral_mono_on hqle hint1 hint2 (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hqpos ht.1
      have hmem : φ + t ∈ Ioc φ (φ + q0) := ⟨by linarith, by linarith [ht.2]⟩
      have hFFpos : 0 < FF A φ (φ + t) := hphase _ hmem
      have hle' : c * t ≤ FF A φ (φ + t) := by
        have := hc_le _ hmem
        simpa using this
      exact (inv_le_inv₀ hFFpos (mul_pos hc ht0)).2 hle')
  have hcalc : (∫ t in q..q0, (c * t)⁻¹) = (1 / c) * Real.log (q0 / q) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc q q0 := by
      intro hmem
      have h1 : min q q0 ≤ 0 := hmem.1
      rw [min_eq_left hqle] at h1
      linarith
    have h1 : (∫ t in q..q0, (c * t)⁻¹) = c⁻¹ * ∫ t in q..q0, t⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by rw [mul_inv_rev]; ring
    rw [h1, integral_inv h0]
    ring
  linarith [hle, hcalc]
lemma Q0R_existsUnique {A : ℝ → ℝ} {φ q0 : ℝ} (hA : Continuous A) (hq0 : 0 < q0)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) {M : ℝ}
    (hM : 0 < M) (hM_le : ∀ u ∈ Ioc φ (φ + q0), FF A φ u ≤ M * (u - φ)) :
    ∀ y : ℝ, ∃! q : ℝ, 0 < q ∧ Q0R A φ q0 q = y := by
  have hFq0 : 0 < FF A φ (φ + q0) := hphase _ ⟨by linarith, le_rfl⟩
  intro y
  by_cases hy : 0 ≤ y
  · have hw : 0 < q0 + y * FF A φ (φ + q0) := by
      nlinarith [mul_nonneg hy hFq0.le]
    have hwval : Q0R A φ q0 (q0 + y * FF A φ (φ + q0)) = y := by
      rw [Q0R_of_ge A φ q0 (by nlinarith [mul_nonneg hy hFq0.le])]
      have hsub : q0 + y * FF A φ (φ + q0) - q0 = y * FF A φ (φ + q0) := by ring
      rw [hsub]
      field_simp
    refine ⟨q0 + y * FF A φ (φ + q0), ⟨hw, hwval⟩, fun q hq => ?_⟩
    exact Q0R_injOn hA hq0 hphase hq.1 hw (hq.2.trans hwval.symm)
  · replace hy : y < 0 := lt_of_not_ge hy
    set a : ℝ := q0 * Real.exp (M * y) / 2 with ha
    have hexp_lt : Real.exp (M * y) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith
    have ha_pos : 0 < a := by
      rw [ha]
      positivity
    have ha_lt : a < q0 := by
      rw [ha]
      have h1 : q0 * Real.exp (M * y) < q0 * 1 := mul_lt_mul_of_pos_left hexp_lt hq0
      linarith
    have hmem_a : a ∈ Ioc 0 q0 := ⟨ha_pos, ha_lt.le⟩
    have hRa : Q0R A φ q0 a ≤ y := by
      have h1 := Q0R_le_of_ratio hA hq0 hphase hM hM_le hmem_a
      have hratio : q0 / a = 2 * Real.exp (-(M * y)) := by
        rw [ha, Real.exp_neg]
        field_simp
      have hlog : -M * y ≤ Real.log (q0 / a) := by
        calc -M * y = Real.log (Real.exp (-(M * y))) := by rw [Real.log_exp]; ring
          _ ≤ Real.log (q0 / a) := by
              apply Real.log_le_log (Real.exp_pos _)
              rw [hratio]
              nlinarith [Real.exp_pos (-(M * y))]
      have h2 : -(1 / M) * Real.log (q0 / a) ≤ y := by
        have h3 : -(1 / M) * Real.log (q0 / a) ≤ -(1 / M) * (-M * y) := by
          have hMpos : (0 : ℝ) < 1 / M := by positivity
          exact mul_le_mul_of_nonpos_left hlog (by linarith)
        have h4 : -(1 / M) * (-M * y) = y := by
          field_simp
        linarith [h3, h4]
      linarith [h1, h2]
    have hcont : ContinuousOn (Q0R A φ q0) (Icc a q0) := fun t ht =>
      ((Q0R_hasDerivAt hA hq0 hphase (lt_of_lt_of_le ha_pos ht.1)).continuousAt).continuousWithinAt
    have hyI : y ∈ Icc (Q0R A φ q0 a) (Q0R A φ q0 q0) :=
      ⟨hRa, by rw [Q0R_self]; linarith⟩
    obtain ⟨q, hqmem, hqval⟩ := intermediate_value_Icc ha_lt.le hcont hyI
    refine ⟨q, ⟨?_, hqval⟩, fun q' hq' => ?_⟩
    · linarith [hqmem.1]
    · exact Q0R_injOn hA hq0 hphase hq'.1 (lt_of_lt_of_le ha_pos hqmem.1) (hq'.2.trans hqval.symm)
theorem q0_left_exists (A : ℝ → ℝ) (φ q0 : ℝ)
    (hA : Continuous A) (hq0 : 0 < q0) (hAφ : 0 < A φ)
    (hphase : ∀ u ∈ Ioc φ (φ + q0), 0 < FF A φ u) :
    ∃ Q : ℝ → ℝ,
      Q 0 = q0 ∧
      (∀ ξ, ξ ≤ 0 → HasDerivAt Q (∫ s in φ..(φ + Q ξ), A s) ξ) ∧
      (∀ ξ, ξ ≤ 0 → 0 < Q ξ ∧ Q ξ ≤ q0) ∧
      Filter.Tendsto Q Filter.atBot (𝓝 0) ∧
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ ξ, ξ ≤ 0 → |Q ξ| ≤ C * Real.exp (κ * ξ) := by
  obtain ⟨c, hc, M, hM, hbounds⟩ := phase_ratio_bounds A φ q0 hA hq0 hAφ hphase
  have hc_le := fun u hu => (hbounds u hu).1
  have hM_le := fun u hu => (hbounds u hu).2
  have hex' : ∀ y : ℝ, ∃ q : ℝ, 0 < q ∧ Q0R A φ q0 q = y := fun y =>
    (Q0R_existsUnique hA hq0 hphase hM hM_le y).exists
  choose Q hQ using hex'
  have hFq0 : 0 < FF A φ (φ + q0) := hphase _ ⟨by linarith, le_rfl⟩

  have hQ0 : Q 0 = q0 :=
    Q0R_injOn hA hq0 hphase (hQ 0).1 hq0 (by rw [(hQ 0).2, Q0R_self A φ q0])

  have hQle : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 := by
    intro ξ hξ
    by_contra hcon
    have hcon' : q0 < Q ξ := not_le.mp hcon
    have hRpos : 0 < Q0R A φ q0 (Q ξ) := by
      rw [Q0R_of_ge A φ q0 hcon'.le]
      exact mul_pos (by linarith) (inv_pos.mpr hFq0)
    rw [(hQ ξ).2] at hRpos
    linarith

  have hQcont : ∀ ξ, ContinuousAt Q ξ := by
    intro ξ
    have hRξ : Q0R A φ q0 (Q ξ) = ξ := (hQ ξ).2
    have hQpos : 0 < Q ξ := (hQ ξ).1
    rw [Metric.continuousAt_iff]
    intro ε hε
    set e : ℝ := min ε (Q ξ / 2) with he
    have he_pos : 0 < e := lt_min hε (by linarith)
    have he_le : e ≤ ε := min_le_left _ _
    have hsub_pos : 0 < Q ξ - e := by
      have : e ≤ Q ξ / 2 := min_le_right _ _
      linarith
    have hadd_pos : 0 < Q ξ + e := by linarith
    have hlo : Q0R A φ q0 (Q ξ - e) < ξ := by
      have h := Q0R_strictMonoOn (q₁ := Q ξ - e) (q₂ := Q ξ) hA hq0 hphase hsub_pos
        (by linarith)
      rwa [hRξ] at h
    have hhi : ξ < Q0R A φ q0 (Q ξ + e) := by
      have h := Q0R_strictMonoOn (q₁ := Q ξ) (q₂ := Q ξ + e) hA hq0 hphase hQpos
        (by linarith)
      rwa [hRξ] at h
    refine ⟨min (ξ - Q0R A φ q0 (Q ξ - e)) (Q0R A φ q0 (Q ξ + e) - ξ), ?_, ?_⟩
    · exact lt_min (by linarith) (by linarith)
    · intro y hy
      have hy1 : Q0R A φ q0 (Q ξ - e) < y := by
        have := (abs_lt.mp hy).1
        have := min_le_left (ξ - Q0R A φ q0 (Q ξ - e)) (Q0R A φ q0 (Q ξ + e) - ξ)
        linarith
      have hy2 : y < Q0R A φ q0 (Q ξ + e) := by
        have := (abs_lt.mp hy).2
        have := min_le_right (ξ - Q0R A φ q0 (Q ξ - e)) (Q0R A φ q0 (Q ξ + e) - ξ)
        linarith
      have hQypos : 0 < Q y := (hQ y).1
      have hQyR : Q0R A φ q0 (Q y) = y := (hQ y).2
      have hlo' : Q ξ - e < Q y := by
        by_contra hcon
        have hmono : Q0R A φ q0 (Q y) ≤ Q0R A φ q0 (Q ξ - e) :=
          Q0R_monoOn (q₁ := Q y) (q₂ := Q ξ - e) hA hq0 hphase hQypos (not_lt.mp hcon)
        rw [hQyR] at hmono
        linarith
      have hhi' : Q y < Q ξ + e := by
        by_contra hcon
        have hmono : Q0R A φ q0 (Q ξ + e) ≤ Q0R A φ q0 (Q y) :=
          Q0R_monoOn (q₁ := Q ξ + e) (q₂ := Q y) hA hq0 hphase hadd_pos (not_lt.mp hcon)
        rw [hQyR] at hmono
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩

  have hderiv : ∀ ξ, ξ ≤ 0 → HasDerivAt Q (∫ s in φ..(φ + Q ξ), A s) ξ := by
    intro ξ hξ
    have hQpos : 0 < Q ξ := (hQ ξ).1
    have hQleξ : Q ξ ≤ q0 := hQle ξ hξ
    have hRderiv : HasDerivAt (Q0R A φ q0) (Q0coef A φ q0 (Q ξ)) (Q ξ) :=
      Q0R_hasDerivAt hA hq0 hphase hQpos
    have hcoef : Q0coef A φ q0 (Q ξ) = (FF A φ (φ + Q ξ))⁻¹ := Q0coef_of_le A φ q0 hQleξ
    have hmem : φ + Q ξ ∈ Ioc φ (φ + q0) := ⟨by linarith, by linarith⟩
    have hFpos : 0 < FF A φ (φ + Q ξ) := hphase _ hmem
    have hf' : HasDerivAt (Q0R A φ q0) ((FF A φ (φ + Q ξ))⁻¹) (Q ξ) := by
      rw [← hcoef]
      exact hRderiv
    have hmain : HasDerivAt Q ((FF A φ (φ + Q ξ))⁻¹)⁻¹ ξ :=
      HasDerivAt.of_local_left_inverse (hQcont ξ) hf' (inv_ne_zero (ne_of_gt hFpos))
        (Filter.Eventually.of_forall fun y => (hQ y).2)
    rw [inv_inv] at hmain
    simpa [FF] using hmain

  have hdecay : ∀ ξ, ξ ≤ 0 → Q ξ ≤ q0 * Real.exp (c * ξ) := by
    intro ξ hξ
    have hQpos : 0 < Q ξ := (hQ ξ).1
    have hmem : Q ξ ∈ Ioc 0 q0 := ⟨hQpos, hQle ξ hξ⟩
    have h1 : -(1 / c) * Real.log (q0 / Q ξ) ≤ Q0R A φ q0 (Q ξ) :=
      Q0R_ge_of_ratio hA hq0 hphase hc hc_le hmem
    rw [(hQ ξ).2] at h1
    have h2 : -c * ξ ≤ Real.log (q0 / Q ξ) := by
      have h3 : -Real.log (q0 / Q ξ) ≤ c * ξ := by
        have h4 := mul_le_mul_of_nonneg_left h1 hc.le
        have h5 : c * (-(1 / c) * Real.log (q0 / Q ξ)) = -Real.log (q0 / Q ξ) := by
          field_simp
        linarith [h4, h5]
      linarith
    have h4 : Real.exp (-c * ξ) ≤ q0 / Q ξ := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < q0 / Q ξ)]
      exact Real.exp_le_exp.mpr h2
    have h6 : Real.exp (-c * ξ) * Q ξ ≤ q0 := by
      have h7 := mul_le_mul_of_nonneg_right h4 hQpos.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hQpos)] at h7
    have h8 : Real.exp (c * ξ) * Real.exp (-c * ξ) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    have h9 := mul_le_mul_of_nonneg_left h6 (le_of_lt (Real.exp_pos (c * ξ)))
    have h10 : Real.exp (c * ξ) * (Real.exp (-c * ξ) * Q ξ) = Q ξ := by
      rw [← mul_assoc, h8, one_mul]
    rw [h10] at h9
    calc Q ξ ≤ Real.exp (c * ξ) * q0 := h9
      _ = q0 * Real.exp (c * ξ) := by ring
  refine ⟨Q, hQ0, hderiv, fun ξ hξ => ⟨(hQ ξ).1, hQle ξ hξ⟩, ?_, q0, c, hq0, hc, ?_⟩
  · have hupper : Filter.Tendsto (fun ξ : ℝ => q0 * Real.exp (c * ξ)) Filter.atBot (𝓝 0) := by
      have hcξ : Filter.Tendsto (fun ξ : ℝ => c * ξ) Filter.atBot Filter.atBot :=
        (Filter.tendsto_const_mul_atBot_of_pos hc).2 Filter.tendsto_id
      have hexp : Filter.Tendsto (fun ξ : ℝ => Real.exp (c * ξ)) Filter.atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hcξ
      simpa using hexp.const_mul q0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := Q) (g := fun _ : ℝ => (0 : ℝ))
      (h := fun ξ : ℝ => q0 * Real.exp (c * ξ)) (a := 0)
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atBot (𝓝 0)) hupper
      ?_ ?_
    · exact Filter.Eventually.of_forall fun ξ => (hQ ξ).1.le
    · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with ξ hξ
      exact hdecay ξ hξ
  · intro ξ hξ
    rw [abs_of_pos (hQ ξ).1]
    exact hdecay ξ hξ
lemma FF_reflect (A : ℝ → ℝ) (φ u : ℝ) :
    FF (fun v => -A (-v)) (-φ) u = FF A φ (-u) := by
  simp only [FF, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg]
  exact (intervalIntegral.integral_symm (f := A) (-u) φ).symm
theorem q0_right_exists (A : ℝ → ℝ) (φ q0 : ℝ)
    (hA : Continuous A) (hq0 : q0 < 0) (hAφ : A φ < 0)
    (hphase : ∀ u ∈ Ico (φ+q0) φ, 0 < FF A φ u) :
    ∃ Q : ℝ → ℝ,
      Q 0 = q0 ∧
      (∀ ξ, 0 ≤ ξ → HasDerivAt Q (FF A φ (φ+Q ξ)) ξ) ∧
      (∀ ξ, 0 ≤ ξ → q0 ≤ Q ξ ∧ Q ξ < 0) ∧
      Tendsto Q atTop (𝓝 0) ∧
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ ξ, 0 ≤ ξ → |Q ξ| ≤ C * Real.exp (-κ * ξ) := by
  have hB : Continuous (fun v => -A (-v)) := (hA.comp continuous_neg).neg
  have hBφ : 0 < -A (-(-φ)) := by simpa using neg_pos.mpr hAφ
  have hphaseB : ∀ u ∈ Ioc (-φ) (-φ + -q0),
      0 < FF (fun v => -A (-v)) (-φ) u := by
    intro u hu
    rw [FF_reflect]
    exact hphase (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨R, hR0, hRd, hRb, hRt, C, κ, hC, hκ, hdec⟩ :=
    q0_left_exists (fun v => -A (-v)) (-φ) (-q0) hB (neg_pos.mpr hq0) hBφ hphaseB
  refine ⟨fun ξ => -R (-ξ), ?_, ?_, ?_, ?_, C, κ, hC, hκ, ?_⟩
  · simpa using congrArg Neg.neg hR0
  · intro ξ hξ
    have hh : HasDerivAt R
        (FF (fun v => -A (-v)) (-φ) (-φ + R (-ξ))) (-ξ) := hRd (-ξ) (by linarith)
    rw [FF_reflect] at hh
    have hd := (hh.comp ξ (hasDerivAt_neg ξ)).neg
    convert! hd using 1
    simp [add_comm]
  · intro ξ hξ
    obtain ⟨hpos, hle⟩ := hRb (-ξ) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · simpa only [neg_zero, Function.comp_def] using (hRt.comp tendsto_neg_atTop_atBot).neg
  · intro ξ hξ
    simpa only [abs_neg, mul_neg, neg_mul] using hdec (-ξ) (by linarith)
structure LeftProfile (A : ℝ → ℝ) (φ p : ℝ) (Q : ℝ → ℝ) : Prop where
  match_value : Q 0 + φ = p
  first_integral : ∀ ξ ≤ 0, HasDerivAt Q (FF A φ (φ + Q ξ)) ξ
  amplitude : ∀ ξ ≤ 0, 0 < Q ξ ∧ Q ξ ≤ p - φ
  decay : Tendsto Q atBot (𝓝 0)
  exp_bound : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ ξ ≤ 0, |Q ξ| ≤ C * Real.exp (κ * ξ)
structure RightProfile (A : ℝ → ℝ) (φ p : ℝ) (Q : ℝ → ℝ) : Prop where
  match_value : Q 0 + φ = p
  first_integral : ∀ ξ ≥ 0, HasDerivAt Q (FF A φ (φ + Q ξ)) ξ
  amplitude : ∀ ξ ≥ 0, p - φ ≤ Q ξ ∧ Q ξ < 0
  decay : Tendsto Q atTop (𝓝 0)
  exp_bound : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ ξ ≥ 0, |Q ξ| ≤ C * Real.exp (-κ * ξ)
theorem leftProfile_exists (A : ℝ → ℝ) (φ p : ℝ)
    (hA : Continuous A) (hp : φ < p) (hAφ : 0 < A φ)
    (hphase : ∀ u ∈ Ioc φ p, 0 < FF A φ u) :
    ∃ Q, LeftProfile A φ p Q := by
  obtain ⟨Q, hQ0, hQd, hQb, hQt, hQe⟩ :=
    q0_left_exists A φ (p-φ) hA (sub_pos.mpr hp) hAφ
      (fun u hu => hphase u ⟨hu.1, by linarith [hu.2]⟩)
  exact ⟨Q, ⟨by linarith, hQd, hQb, hQt, hQe⟩⟩
theorem rightProfile_exists (A : ℝ → ℝ) (φ p : ℝ)
    (hA : Continuous A) (hp : p < φ) (hAφ : A φ < 0)
    (hphase : ∀ u ∈ Ico p φ, 0 < FF A φ u) :
    ∃ Q, RightProfile A φ p Q := by
  obtain ⟨Q, hQ0, hQd, hQb, hQt, hQe⟩ :=
    q0_right_exists A φ (p-φ) hA (sub_neg.mpr hp) hAφ
      (fun u hu => hphase u ⟨by linarith [hu.1], hu.2⟩)
  exact ⟨Q, ⟨by linarith, hQd, hQb, hQt, hQe⟩⟩
theorem LeftProfile.second_order {A : ℝ → ℝ} {φ p : ℝ} {Q : ℝ → ℝ}
    (hQ : LeftProfile A φ p Q) (hA : Continuous A) (ξ : ℝ) (hξ : ξ < 0) :
    HasDerivAt (deriv Q) (A (φ + Q ξ) * deriv Q ξ) ξ :=
  DiplomEngine.FirstOrderGeneral.q0_second_order_of_first_integral_lt Q A φ hA
    hQ.first_integral ξ hξ
theorem RightProfile.second_order {A : ℝ → ℝ} {φ p : ℝ} {Q : ℝ → ℝ}
    (hQ : RightProfile A φ p Q) (hA : Continuous A) (ξ : ℝ) (hξ : 0 < ξ) :
    HasDerivAt (deriv Q) (A (φ + Q ξ) * deriv Q ξ) ξ := by
  have hF : HasDerivAt (FF A φ) (A (φ + Q ξ)) (φ + Q ξ) :=
    FF_hasDerivAt A φ (φ + Q ξ) hA
  have hφ : HasDerivAt (fun u : ℝ => φ + Q u) (FF A φ (φ + Q ξ)) ξ :=
    (hQ.first_integral ξ hξ.le).const_add φ
  have h2 : HasDerivAt (fun u => FF A φ (φ + Q u))
      (A (φ + Q ξ) * FF A φ (φ + Q ξ)) ξ := by
    simpa [Function.comp_def] using hF.comp ξ hφ
  have heq : deriv Q =ᶠ[𝓝 ξ] (fun y => FF A φ (φ + Q y)) := by
    filter_upwards [Ioi_mem_nhds hξ] with y hy
    exact (hQ.first_integral y hy.le).deriv
  simpa [(hQ.first_integral ξ hξ.le).deriv] using h2.congr_of_eventuallyEq heq
theorem matchedProfiles_of_conditions
    (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (h : Diplom.Conditions Am Ap fm fp x0 um up T n) :
    ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
      ReducedSolutions Am Ap fm fp x0 um up T φm φp ∧
      PhaseCondition Am Ap x0 φm φp ∧ Transversality Am Ap x0 φm φp T p0 ∧
      ∀ t : ℝ, ∃ Qm Qp : ℝ → ℝ,
        LeftProfile (fun u => Am u (x0 t) t 0) (φm (x0 t) t) (p0 t) Qm ∧
        RightProfile (fun u => Ap u (x0 t) t 0) (φp (x0 t) t) (p0 t) Qp ∧
        deriv Qm 0 = deriv Qp 0 := by
  obtain ⟨φm, φp, p0, hred, hphase, htrans⟩ := h.reduced
  rcases h.smooth with ⟨_, _, _, _, _, _, _, _, _, _, hAm, hAp, _, _, _⟩
  refine ⟨φm, φp, p0, hred, hphase, htrans, ?_⟩
  intro t
  have hcm : Continuous (fun u => Am u (x0 t) t 0) :=
    hAm.continuous.comp
      (continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const)))
  have hcp : Continuous (fun u => Ap u (x0 t) t 0) :=
    hAp.continuous.comp
      (continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const)))
  obtain ⟨Qm, hQm⟩ := leftProfile_exists (fun u => Am u (x0 t) t 0)
    (φm (x0 t) t) (p0 t) hcm (htrans.in_interval t).1 (hred.sign_m (x0 t) t)
    (fun u hu => hphase.1 t u ⟨hu.1, hu.2.trans (htrans.in_interval t).2.le⟩)
  obtain ⟨Qp, hQp⟩ := rightProfile_exists (fun u => Ap u (x0 t) t 0)
    (φp (x0 t) t) (p0 t) hcp (htrans.in_interval t).2 (hred.sign_p (x0 t) t)
    (fun u hu => hphase.2 t u ⟨(htrans.in_interval t).1.le.trans hu.1, hu.2⟩)
  refine ⟨Qm, Qp, hQm, hQp, ?_⟩
  have hm : φm (x0 t) t + Qm 0 = p0 t := by linarith [hQm.match_value]
  have hp : φp (x0 t) t + Qp 0 = p0 t := by linarith [hQp.match_value]
  rw [(hQm.first_integral 0 le_rfl).deriv, (hQp.first_integral 0 le_rfl).deriv, hm, hp]
  have hroot := htrans.root t
  dsimp only [H0] at hroot
  dsimp only [FF]
  linarith
noncomputable def selectLeftProfile (A : ℝ → ℝ) (φ p : ℝ) : ℝ → ℝ :=
  Classical.epsilon (LeftProfile A φ p)
noncomputable def selectRightProfile (A : ℝ → ℝ) (φ p : ℝ) : ℝ → ℝ :=
  Classical.epsilon (RightProfile A φ p)
theorem selectLeftProfile_spec (A : ℝ → ℝ) (φ p : ℝ)
    (hex : ∃ Q, LeftProfile A φ p Q) : LeftProfile A φ p (selectLeftProfile A φ p) :=
  Classical.epsilon_spec hex
theorem selectRightProfile_spec (A : ℝ → ℝ) (φ p : ℝ)
    (hex : ∃ Q, RightProfile A φ p Q) : RightProfile A φ p (selectRightProfile A φ p) :=
  Classical.epsilon_spec hex
theorem periodicMatchedProfiles_of_conditions
    (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 um up : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (h : Diplom.Conditions Am Ap fm fp x0 um up T n) :
    ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ, ∃ Qm Qp : ℝ → ℝ → ℝ,
      ReducedSolutions Am Ap fm fp x0 um up T φm φp ∧
      PhaseCondition Am Ap x0 φm φp ∧ Transversality Am Ap x0 φm φp T p0 ∧
      (∀ t, LeftProfile (fun u => Am u (x0 t) t 0) (φm (x0 t) t) (p0 t) (fun ξ => Qm ξ t) ∧
        RightProfile (fun u => Ap u (x0 t) t 0) (φp (x0 t) t) (p0 t) (fun ξ => Qp ξ t) ∧
        deriv (fun ξ => Qm ξ t) 0 = deriv (fun ξ => Qp ξ t) 0) ∧
      (∀ ξ t, Qm ξ (t+T) = Qm ξ t) ∧ (∀ ξ t, Qp ξ (t+T) = Qp ξ t) := by
  obtain ⟨φm, φp, p0, hred, hphase, htrans, hex⟩ :=
    matchedProfiles_of_conditions Am Ap fm fp x0 um up T n h
  rcases h.smooth with ⟨_, _, _, hx0per, _, _, hAmper, hApper, _⟩
  let Qm : ℝ → ℝ → ℝ := fun ξ t =>
    selectLeftProfile (fun u => Am u (x0 t) t 0) (φm (x0 t) t) (p0 t) ξ
  let Qp : ℝ → ℝ → ℝ := fun ξ t =>
    selectRightProfile (fun u => Ap u (x0 t) t 0) (φp (x0 t) t) (p0 t) ξ
  have hm (t : ℝ) : LeftProfile (fun u => Am u (x0 t) t 0)
      (φm (x0 t) t) (p0 t) (fun ξ => Qm ξ t) := by
    apply selectLeftProfile_spec
    obtain ⟨qm, qp, hqm, _, _⟩ := hex t
    exact ⟨qm, hqm⟩
  have hp (t : ℝ) : RightProfile (fun u => Ap u (x0 t) t 0)
      (φp (x0 t) t) (p0 t) (fun ξ => Qp ξ t) := by
    apply selectRightProfile_spec
    obtain ⟨qm, qp, _, hqp, _⟩ := hex t
    exact ⟨qp, hqp⟩
  refine ⟨φm, φp, p0, Qm, Qp, hred, hphase, htrans, ?_, ?_, ?_⟩
  · intro t
    refine ⟨hm t, hp t, ?_⟩
    have hvM : φm (x0 t) t + Qm 0 t = p0 t := by linarith [(hm t).match_value]
    have hvP : φp (x0 t) t + Qp 0 t = p0 t := by linarith [(hp t).match_value]
    rw [((hm t).first_integral 0 le_rfl).deriv,
      ((hp t).first_integral 0 le_rfl).deriv, hvM, hvP]
    have hroot := htrans.root t
    dsimp only [H0] at hroot
    dsimp only [FF]
    linarith
  · intro ξ t
    simp only [Qm, hx0per, hAmper, hred.periodic_m, htrans.periodic]
  · intro ξ t
    simp only [Qp, hx0per, hApper, hred.periodic_p, htrans.periodic]
end DiplomEngine.FirstOrderGeneral.Phase
namespace DiplomEngine.FirstOrderGeneral.ExtensionAudit
open Diplom DiplomRepair Filter
open DiplomEngine.FirstOrderGeneral.Phase
open scoped Topology intervalIntegral
theorem no_global_riccati_profile (Q : ℝ → ℝ) (hQ0 : Q 0 = 1)
    (hQ : ∀ ξ, HasDerivAt Q (Q ξ + Q ξ ^ 2) ξ) : False := by
  let W : ℝ → ℝ := fun ξ => Real.exp (-ξ) * Q ξ
  have hWd (ξ : ℝ) : HasDerivAt W (Real.exp (-ξ) * Q ξ ^ 2) ξ := by
    have hd := (((hasDerivAt_neg ξ).exp).mul (hQ ξ))
    convert! hd using 1
    ring
  have hWmono : Monotone W := monotone_of_deriv_nonneg
    (fun ξ => (hWd ξ).differentiableAt) (fun ξ => by rw [(hWd ξ).deriv]; positivity)
  have hQpos (ξ : ℝ) (hξ : 0 ≤ ξ) : 0 < Q ξ := by
    have hm := hWmono hξ
    have hW0 : W 0 = 1 := by simp [W, hQ0]
    rw [hW0] at hm
    have hWpos : 0 < Real.exp (-ξ) * Q ξ := lt_of_lt_of_le zero_lt_one hm
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hWpos
  let V : ℝ → ℝ := fun ξ => (Q ξ)⁻¹ + ξ
  have hVd (ξ : ℝ) (hξ : 0 ≤ ξ) :
      HasDerivAt V (-(Q ξ + Q ξ ^ 2) / (Q ξ)^2 + 1) ξ := by
    exact ((hQ ξ).inv (hQpos ξ hξ).ne').add (hasDerivAt_id ξ)
  have hVanti : AntitoneOn V (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro ξ hξ
      exact (hVd ξ hξ).continuousAt.continuousWithinAt
    · intro ξ hξ
      exact (hVd ξ (le_of_lt (by simpa using hξ))).differentiableAt.differentiableWithinAt
    · intro ξ hξ
      rw [(hVd ξ (le_of_lt (by simpa using hξ))).deriv]
      have hpos := hQpos ξ (le_of_lt (by simpa using hξ))
      have hval : -(Q ξ + Q ξ ^ 2) / (Q ξ)^2 + 1 = -(Q ξ)⁻¹ := by
        field_simp
        ring
      rw [hval]
      exact neg_nonpos.mpr (inv_nonneg.mpr hpos.le)
  have hv := hVanti (show (0 : ℝ) ∈ Ici 0 by simp)
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
  have hV0 : V 0 = 1 := by simp [V, hQ0]
  rw [hV0] at hv
  have hpos := inv_pos.mpr (hQpos 1 (by norm_num))
  dsimp [V] at hv
  linarith
theorem no_global_second_order_profile (Q : ℝ → ℝ)
    (hQ0 : Q 0 = 1) (hD0 : deriv Q 0 = 2)
    (hD : ∀ ξ, HasDerivAt Q (deriv Q ξ) ξ)
    (hDD : ∀ ξ, HasDerivAt (deriv Q) ((1+2*Q ξ)*deriv Q ξ) ξ) : False := by
  let E : ℝ → ℝ := fun ξ => deriv Q ξ - Q ξ - (Q ξ)^2
  have hE (ξ : ℝ) : HasDerivAt E 0 ξ := by
    have hd := ((hDD ξ).sub (hD ξ)).sub ((hD ξ).pow 2)
    convert! hd using 1
    ring
  have hconst (ξ : ℝ) : E ξ = 0 := by
    have he := is_const_of_deriv_eq_zero (fun x => (hE x).differentiableAt)
      (fun x => (hE x).deriv) ξ 0
    norm_num [E, hQ0, hD0] at he ⊢
    exact he
  apply no_global_riccati_profile Q hQ0
  intro ξ
  have he : deriv Q ξ = Q ξ + (Q ξ)^2 := by
    have hh := hconst ξ
    dsimp [E] at hh
    linarith
  rw [← he]
  exact hD ξ
theorem FF_affine (a b φ u : ℝ) :
    FF (fun s => a + b*s) φ u = a*(u-φ) + b/2*(u^2-φ^2) := by
  have hd (x : ℝ) : HasDerivAt (fun s : ℝ => a*s + b/2*s^2) (a+b*x) x := by
    have hh := ((hasDerivAt_id x).const_mul a).add
      ((hasDerivAt_pow 2 x).const_mul (b/2))
    convert! hh using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (show IntervalIntegrable (fun x => a+b*x) volume φ u from (by fun_prop : Continuous
      (fun x : ℝ => a+b*x)).intervalIntegrable φ u)
  dsimp [FF]
  rw [he]
  ring
theorem audit_conditions (n : ℕ) : Diplom.Conditions
    (fun u _ _ _ => 1+2*u) (fun u _ _ _ => -5+2*u)
    (fun u _ _ _ => u) (fun u _ _ _ => u-2)
    (fun _ => 0) (fun _ => 0) (fun _ => 2) 1 n := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · dsimp [SmoothData]
    refine ⟨by fun_prop, by fun_prop, by fun_prop, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by fun_prop, by fun_prop, by fun_prop, by fun_prop, ?_⟩
    all_goals intros; norm_num
  · intro t
    norm_num
  · refine ⟨(fun _ _ => 0), (fun _ _ => 2), (fun _ => 1), ?_, ?_, ?_⟩
    · constructor <;> intros <;> norm_num
    · constructor
      · intro t u hu
        change 0 < FF (fun s => 1+2*s) 0 u
        rw [FF_affine]
        dsimp at hu
        nlinarith [sq_nonneg u, hu.1]
      · intro t u hu
        change 0 < FF (fun s => -5+2*s) 2 u
        rw [FF_affine]
        dsimp at hu
        have hprod : 0 < (2-u)*(3-u) := mul_pos (by linarith [hu.2]) (by linarith [hu.2])
        nlinarith
    · have hH (t p : ℝ) :
          H0 (fun u _ _ _ => 1+2*u) (fun u _ _ _ => -5+2*u)
            (fun _ => 0) (fun _ _ => 0) (fun _ _ => 2) t p = 6-6*p := by
        change FF (fun s => -5+2*s) 2 p - FF (fun s => 1+2*s) 0 p = _
        rw [FF_affine, FF_affine]
        ring
      constructor
      · intro t; rfl
      · intro t; norm_num
      · intro t; rw [hH]; norm_num
      · intro t
        rw [show (fun p => H0 (fun u _ _ _ => 1+2*u) (fun u _ _ _ => -5+2*u)
            (fun _ => 0) (fun _ _ => 0) (fun _ _ => 2) t p) =
            (fun p => 6-6*p) from funext (hH t)]
        norm_num [deriv_const_sub, deriv_const_mul_field]
      · intro q _ _ hq
        funext t
        have hh := hq t
        rw [hH] at hh
        linarith
theorem no_global_layer_extension (Q : ℝ → ℝ)
    (hQ : LeftProfile (fun u => 1+2*u) 0 1 Q) :
    ¬ ∃ W : ℝ → ℝ,
      (∀ ξ ≤ 0, W ξ = Q ξ) ∧
      (∀ ξ, HasDerivAt W (deriv W ξ) ξ) ∧
      (∀ ξ, HasDerivAt (deriv W) ((1+2*W ξ)*deriv W ξ) ξ) := by
  rintro ⟨W, heq, hWD, hWDD⟩
  have hQ0 : Q 0 = 1 := by simpa using hQ.match_value
  have hQd0 : HasDerivAt Q 2 0 := by
    have hd := hQ.first_integral 0 le_rfl
    have hf0 : FF (fun u => 1+2*u) 0 (0+Q 0) = 2 := by
      rw [hQ0, FF_affine]
      norm_num
    rw [hf0] at hd
    exact hd
  have hwithin : HasDerivWithinAt W 2 (Iic 0) 0 :=
    hQd0.hasDerivWithinAt.congr (fun ξ hξ => heq ξ hξ) (heq 0 le_rfl)
  have hd1 := hwithin.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hd2 := (hWD 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hW0 : W 0 = 1 := (heq 0 le_rfl).trans hQ0
  exact no_global_second_order_profile W hW0 (hd2.symm.trans hd1) hWD hWDD
theorem nonextendable_profile_in_conditions (n : ℕ) :
    Diplom.Conditions
      (fun u _ _ _ => 1+2*u) (fun u _ _ _ => -5+2*u)
      (fun u _ _ _ => u) (fun u _ _ _ => u-2)
      (fun _ => 0) (fun _ => 0) (fun _ => 2) 1 n ∧
    ∃ Q : ℝ → ℝ, LeftProfile (fun u => 1+2*u) 0 1 Q ∧
      ¬ ∃ W : ℝ → ℝ,
        (∀ ξ ≤ 0, W ξ = Q ξ) ∧
        (∀ ξ, HasDerivAt W (deriv W ξ) ξ) ∧
        (∀ ξ, HasDerivAt (deriv W) ((1+2*W ξ)*deriv W ξ) ξ) := by
  refine ⟨audit_conditions n, ?_⟩
  obtain ⟨Q, hQ⟩ := leftProfile_exists (fun u => 1+2*u) 0 1
    (by fun_prop) (by norm_num) (by norm_num) (by
      intro u hu
      rw [FF_affine]
      nlinarith [sq_nonneg u, hu.1])
  exact ⟨Q, hQ, no_global_layer_extension Q hQ⟩
theorem no_full_line_G2_extension
    (Q W : ℝ → ℝ) (hQ : LeftProfile (fun u => 1+2*u) 0 1 Q)
    (hW : ContDiff ℝ 2 W) (heq : ∀ ξ ≤ 0, W ξ = Q ξ)
    (ubar K : ℕ → ℝ → ℝ → ℝ) (hanchor : ubar 0 0 0 = 0)
    (hK : ∀ ξ, K 0 ξ 0 = W ξ)
    (hG : ∀ ξ, G2 (fun u _ _ _ => 1+2*u) (fun u _ _ _ => u)
      ubar K 1 (fun _ => 0) ξ 0 0 = 0) : False := by
  have hKd : ∀ y, DifferentiableAt ℝ (fun z => K 0 z 0) y := by
    intro y
    have hfun : (fun z => K 0 z 0) = W := funext hK
    rw [hfun]
    exact hW.differentiable (by norm_num) y
  have hODE (ξ : ℝ) : deriv (deriv W) ξ - (1+2*W ξ)*deriv W ξ = 0 := by
    have hh := hG ξ
    unfold G2 at hh
    rw [Uxi_zero ubar K 1 (fun _ => 0) ξ 0 hKd,
      Uxixi_zero ubar K 1 (fun _ => 0) ξ 0 hKd,
      UintFun_zero ubar K 1 (fun _ => 0) ξ 0] at hh
    simpa [hanchor, hK] using hh
  apply no_global_layer_extension Q hQ
  refine ⟨W, heq, fun ξ => (hW.differentiable (by norm_num) ξ).hasDerivAt, ?_⟩
  intro ξ
  have hdd := (hW.differentiable_deriv_two ξ).hasDerivAt
  convert! hdd using 1
  linarith [hODE ξ]
end DiplomEngine.FirstOrderGeneral.ExtensionAudit
namespace DiplomEngine.FirstOrderGeneral.PhysicalSide
open Diplom DiplomRepair Filter
open scoped Topology intervalIntegral
theorem residualSide_congr_of_germs
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (U V : ℝ → ℝ → ℝ → ℝ) (ε x t : ℝ)
    (hspace : (fun y => U y t ε) =ᶠ[𝓝 x] (fun y => V y t ε))
    (htime : (fun s => U x s ε) =ᶠ[𝓝 t] (fun s => V x s ε)) :
    ResidualSide A f U ε x t = ResidualSide A f V ε x t := by
  have hv : U x t ε = V x t ε := hspace.eq_of_nhds
  have hx : Ux U ε x t = Ux V ε x t := hspace.deriv_eq
  have hxx : Uxx U ε x t = Uxx V ε x t := hspace.deriv.deriv_eq
  have ht : Ut U ε x t = Ut V ε x t := htime.deriv_eq
  simp only [ResidualSide, hv, hx, hxx, ht]
theorem residualSide_congr_on_left
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (U V : ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x < x0 t) (hc : ContinuousAt x0 t)
    (heq : ∀ y s, y < x0 s → U y s ε = V y s ε) :
    ResidualSide A f U ε x t = ResidualSide A f V ε x t := by
  apply residualSide_congr_of_germs A f U V ε x t
  · filter_upwards [Iio_mem_nhds hx] with y hy
    exact heq y t hy
  · filter_upwards [hc.eventually (eventually_gt_nhds hx)] with s hs
    exact heq x s hs
theorem residualSide_congr_on_right
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (U V : ℝ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ε x t : ℝ) (hx : x0 t < x) (hc : ContinuousAt x0 t)
    (heq : ∀ y s, x0 s < y → U y s ε = V y s ε) :
    ResidualSide A f U ε x t = ResidualSide A f V ε x t := by
  apply residualSide_congr_of_germs A f U V ε x t
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact heq y t hy
  · filter_upwards [hc.eventually (eventually_lt_nhds hx)] with s hs
    exact heq x s hs
theorem UintFun_congr_on_layer_set
    (ubar Q R : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (S : Set ℝ)
    (heq : ∀ k ≤ n, ∀ ξ ∈ S, ∀ t, Q k ξ t = R k ξ t)
    (ξ : ℝ) (hξ : ξ ∈ S) (t ε : ℝ) :
    UintFun ubar Q n x0 ξ t ε = UintFun ubar R n x0 ξ t ε := by
  unfold UintFun
  apply Finset.sum_congr rfl
  intro k hk
  rw [heq k (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk) ξ hξ t]
theorem PaperUint_congr_on_layer_set
    (ubar Q R : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (S : Set ℝ)
    (heq : ∀ k ≤ n, ∀ ξ ∈ S, ∀ t, Q k ξ t = R k ξ t)
    (ε x t : ℝ) (hξ : (x-x0 t)/ε ∈ S) :
    PaperUint ubar Q n x0 ε x t = PaperUint ubar R n x0 ε x t := by
  unfold PaperUint xi
  apply Finset.sum_congr rfl
  intro k hk
  rw [heq k (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk) _ hξ t]
theorem G2_congr_on_open_layer_set
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar Q R : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (S : Set ℝ) (hS : IsOpen S)
    (heq : ∀ k ≤ n, ∀ ξ ∈ S, ∀ t, Q k ξ t = R k ξ t)
    (ξ : ℝ) (hξ : ξ ∈ S) (t ε : ℝ) :
    G2 A f ubar Q n x0 ξ t ε = G2 A f ubar R n x0 ξ t ε := by
  have hs : (fun z => UintFun ubar Q n x0 z t ε) =ᶠ[𝓝 ξ]
      (fun z => UintFun ubar R n x0 z t ε) := by
    filter_upwards [hS.mem_nhds hξ] with z hz
    exact UintFun_congr_on_layer_set ubar Q R n x0 S heq z hz t ε
  have ht : (fun s => UintFun ubar Q n x0 ξ s ε) =
      (fun s => UintFun ubar R n x0 ξ s ε) := by
    funext s
    exact UintFun_congr_on_layer_set ubar Q R n x0 S heq ξ hξ s ε
  have hv := UintFun_congr_on_layer_set ubar Q R n x0 S heq ξ hξ t ε
  unfold G2 Uxi Uxixi Ut2
  rw [hs.deriv_eq, hs.deriv.deriv_eq, ht, hv]
theorem G2_iteratedDeriv_congr_on_open_layer_set
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar Q R : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (S : Set ℝ) (hS : IsOpen S)
    (heq : ∀ k ≤ n, ∀ ξ ∈ S, ∀ t, Q k ξ t = R k ξ t)
    (ξ : ℝ) (hξ : ξ ∈ S) (t : ℝ) (j : ℕ) (ε : ℝ) :
    iteratedDeriv j (G2 A f ubar Q n x0 ξ t) ε =
      iteratedDeriv j (G2 A f ubar R n x0 ξ t) ε := by
  have hcurve : G2 A f ubar Q n x0 ξ t = G2 A f ubar R n x0 ξ t :=
    funext (fun e => G2_congr_on_open_layer_set A f ubar Q R n x0 S hS heq ξ hξ t e)
  rw [hcurve]
theorem PaperUint_residual_congr_left
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar Q R : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ)
    (heq : ∀ k ≤ n, ∀ ξ ≤ 0, ∀ t, Q k ξ t = R k ξ t)
    (ε x t : ℝ) (hε : 0 < ε) (hx : x < x0 t) (hc : ContinuousAt x0 t) :
    ResidualSide A f (fun y s e => PaperUint ubar Q n x0 e y s) ε x t =
      ResidualSide A f (fun y s e => PaperUint ubar R n x0 e y s) ε x t := by
  apply residualSide_congr_on_left A f _ _ x0 ε x t hx hc
  intro y s hy
  exact PaperUint_congr_on_layer_set ubar Q R n x0 (Iic 0) heq ε y s
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) hε.le)
theorem PaperUint_residual_congr_right
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar Q R : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ)
    (heq : ∀ k ≤ n, ∀ ξ ≥ 0, ∀ t, Q k ξ t = R k ξ t)
    (ε x t : ℝ) (hε : 0 < ε) (hx : x0 t < x) (hc : ContinuousAt x0 t) :
    ResidualSide A f (fun y s e => PaperUint ubar Q n x0 e y s) ε x t =
      ResidualSide A f (fun y s e => PaperUint ubar R n x0 e y s) ε x t := by
  apply residualSide_congr_on_right A f _ _ x0 ε x t hx hc
  intro y s hy
  exact PaperUint_congr_on_layer_set ubar Q R n x0 (Ici 0) heq ε y s
    (div_nonneg (sub_nonneg.mpr hy.le) hε.le)
theorem PaperUint_residual_bound_on_layer_set
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (S : Set ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ∀ ξ ∈ S, ∀ t, ContDiff ℝ (n+1) (G2 A f ubar Q n x0 ξ t))
    (hC : ∀ ξ ∈ S, ∀ t, ∀ s ∈ Icc 0 ε0,
      |iteratedDerivWithin (n+1) (G2 A f ubar Q n x0 ξ t) (Icc 0 ε0) s| ≤ C)
    (hcancel : ∀ ξ ∈ S, ∀ t, ∀ j ≤ n, iteratedDeriv j (G2 A f ubar Q n x0 ξ t) 0 = 0)
    (ε x t : ℝ) (hε : ε ∈ Ioo 0 ε0) (hξ : (x-x0 t)/ε ∈ S)
    (hd1 : ∀ z, DifferentiableAt ℝ (fun y => UintFun ubar Q n x0 y t ε) z)
    (hd2 : DifferentiableAt ℝ
      (fun z => deriv (fun y => UintFun ubar Q n x0 y t ε) z) ((x-x0 t)/ε))
    (hCont : ContDiff ℝ 2 (fun p : ℝ × ℝ => UintFun ubar Q n x0 p.1 p.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    |ResidualSide A f (fun y s e => PaperUint ubar Q n x0 e y s) ε x t|
      ≤ C * ε^n / (Nat.factorial n : ℝ) := by
  have hb := G2_residual_bound A f ubar Q n x0 ((x-x0 t)/ε) t hε0
    (hG _ hξ t) (hC _ hξ t) (hcancel _ hξ t) hε hd1 hd2 hCont hx0
  have hpoint : x0 t + ε * ((x-x0 t)/ε) = x := by
    field_simp [ne_of_gt hε.1]
    ring
  simpa only [hpoint] using hb
theorem Un2_residual_bound_on_sides
    (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubarM ubarP QM QP : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (hx0 : Continuous x0) (ε0 C : ℝ)
    (hm : ∀ ε ∈ Ioo 0 ε0, ∀ t ξ, ξ < 0 →
      |ResidualSide Am fm (fun x t e => PaperUint ubarM QM n x0 e x t)
        ε (x0 t + ε*ξ) t| ≤ C*ε^n/(Nat.factorial n : ℝ))
    (hp : ∀ ε ∈ Ioo 0 ε0, ∀ t ξ, 0 < ξ →
      |ResidualSide Ap fp (fun x t e => PaperUint ubarP QP n x0 e x t)
        ε (x0 t + ε*ξ) t| ≤ C*ε^n/(Nat.factorial n : ℝ)) :
    ∀ ε ∈ Ioo 0 ε0, ∀ p ∈ OmegaMinus x0 ∪ OmegaPlus x0,
      |ResidualSide (pieced Am Ap x0) (pieced fm fp x0)
        (fun x t e => Un2 ubarM ubarP QM QP n x0 e x t) ε p.1 p.2|
        ≤ C*ε^n/(Nat.factorial n : ℝ) := by
  intro ε hε p hpm
  have hpoint : x0 p.2 + ε*((p.1-x0 p.2)/ε) = p.1 := by
    field_simp [ne_of_gt hε.1]
    ring
  rcases hpm with hpm | hpp
  · have hlt : p.1 < x0 p.2 := hpm.1
    have hξ : (p.1-x0 p.2)/ε < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hlt) hε.1
    have hb := hm ε hε p.2 ((p.1-x0 p.2)/ε) hξ
    rw [hpoint] at hb
    have hloc := residualSide_congr_on_left (pieced Am Ap x0) (pieced fm fp x0)
      (fun x t e => Un2 ubarM ubarP QM QP n x0 e x t)
      (fun x t e => PaperUint ubarM QM n x0 e x t) x0 ε p.1 p.2 hlt hx0.continuousAt
      (fun y s hy => by simp only [Un2, ite_eq_left hy])
    rw [hloc]
    simpa only [ResidualSide, pieced, ite_eq_left hlt] using hb
  · have hgt : x0 p.2 < p.1 := hpp.1
    have hξ : 0 < (p.1-x0 p.2)/ε :=
      div_pos (sub_pos.mpr hgt) hε.1
    have hb := hp ε hε p.2 ((p.1-x0 p.2)/ε) hξ
    rw [hpoint] at hb
    have hloc := residualSide_congr_on_right (pieced Am Ap x0) (pieced fm fp x0)
      (fun x t e => Un2 ubarM ubarP QM QP n x0 e x t)
      (fun x t e => PaperUint ubarP QP n x0 e x t) x0 ε p.1 p.2 hgt hx0.continuousAt
      (fun y s hy => by simp only [Un2, ite_eq_right (not_lt.mpr hy.le)])
    rw [hloc]
    simpa only [ResidualSide, pieced, ite_eq_right (not_lt.mpr hgt.le)] using hb
theorem Uxi_zero_of_hasDerivAt
    (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ) (ξ t d : ℝ)
    (hd : HasDerivAt (fun z => Q 0 z t) d ξ) :
    Uxi ubar Q n x0 ξ t 0 = d := by
  have hfun : (fun z => UintFun ubar Q n x0 z t 0) =
      (fun z => ubar 0 (x0 t) t + Q 0 z t) :=
    funext (fun z => UintFun_zero ubar Q n x0 z t)
  unfold Uxi
  rw [hfun]
  exact (hd.const_add (ubar 0 (x0 t) t)).deriv
theorem Uxixi_zero_on_open_layer_set
    (ubar Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (S : Set ℝ) (hS : IsOpen S) (ξ t : ℝ) (hξ : ξ ∈ S)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ (fun y => Q 0 y t) z) :
    Uxixi ubar Q n x0 ξ t 0 = deriv (deriv (fun z => Q 0 z t)) ξ := by
  have hgerm : (fun z => Uxi ubar Q n x0 z t 0) =ᶠ[𝓝 ξ]
      (fun z => deriv (fun y => Q 0 y t) z) := by
    filter_upwards [hS.mem_nhds hξ] with z hz
    exact Uxi_zero_of_hasDerivAt ubar Q n x0 z t _ (hd z hz).hasDerivAt
  exact hgerm.deriv_eq
theorem G2_zero_on_open_layer_set
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (S : Set ℝ) (hS : IsOpen S) (ξ t φ : ℝ) (hξ : ξ ∈ S)
    (hanchor : ubar 0 (x0 t) t = φ)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ (fun y => Q 0 y t) z)
    (hODE : deriv (deriv (fun z => Q 0 z t)) ξ =
      A (φ+Q 0 ξ t) (x0 t) t 0 * deriv (fun z => Q 0 z t) ξ) :
    G2 A f ubar Q n x0 ξ t 0 = 0 := by
  have hx := Uxi_zero_of_hasDerivAt ubar Q n x0 ξ t _ (hd ξ hξ).hasDerivAt
  have hxx := Uxixi_zero_on_open_layer_set ubar Q n x0 S hS ξ t hξ hd
  unfold G2
  rw [hx, hxx, UintFun_zero, hanchor]
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, hODE, sub_self]
theorem G2_zero_of_leftProfile
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (t φ p : ℝ)
    (hanchor : ubar 0 (x0 t) t = φ)
    (hA : Continuous (fun u => A u (x0 t) t 0))
    (hP : Phase.LeftProfile (fun u => A u (x0 t) t 0) φ p (fun z => Q 0 z t))
    (ξ : ℝ) (hξ : ξ < 0) : G2 A f ubar Q n x0 ξ t 0 = 0 := by
  apply G2_zero_on_open_layer_set A f ubar Q n x0 (Iio 0) isOpen_Iio ξ t φ hξ hanchor
  · intro z hz
    exact (hP.first_integral z hz.le).differentiableAt
  · exact (hP.second_order hA ξ hξ).deriv
theorem G2_zero_of_rightProfile
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (ubar Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (t φ p : ℝ)
    (hanchor : ubar 0 (x0 t) t = φ)
    (hA : Continuous (fun u => A u (x0 t) t 0))
    (hP : Phase.RightProfile (fun u => A u (x0 t) t 0) φ p (fun z => Q 0 z t))
    (ξ : ℝ) (hξ : 0 < ξ) : G2 A f ubar Q n x0 ξ t 0 = 0 := by
  apply G2_zero_on_open_layer_set A f ubar Q n x0 (Ioi 0) isOpen_Ioi ξ t φ hξ hanchor
  · intro z hz
    exact (hP.first_integral z hz.le).differentiableAt
  · exact (hP.second_order hA ξ hξ).deriv
end DiplomEngine.FirstOrderGeneral.PhysicalSide
namespace DiplomEngine.FirstOrderGeneral.RootRegularity
open Diplom DiplomRepair Set Filter
open scoped Topology
theorem unique_root_contDiffAt (F : ℝ × ℝ → ℝ) (a b p : ℝ → ℝ)
    (t0 : ℝ) (n : ℕ) (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n F (t0,p t0))
    (hinv : (fderiv ℝ F (t0,p t0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible)
    (ha : ContinuousAt a t0) (hb : ContinuousAt b t0)
    (hbase : p t0 ∈ Ioo (a t0) (b t0)) (hroot : F (t0,p t0) = 0)
    (hunique : ∀ t q, q ∈ Ioo (a t) (b t) → F (t,q) = 0 → q = p t) :
    ContDiffAt ℝ n p t0 := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  let ψ := hF.implicitFunction hn' hinv
  have hψ : ContDiffAt ℝ n ψ t0 := hF.contDiffAt_implicitFunction hn' hinv
  have hψ0 : ψ t0 = p t0 := hF.implicitFunction_apply_self hn' hinv
  have hψroot : ∀ᶠ t in 𝓝 t0, F (t,ψ t) = 0 := by
    simpa only [hroot] using hF.eventually_apply_implicitFunction hn' hinv
  have hlo : ∀ᶠ t in 𝓝 t0, a t < ψ t :=
    ha.eventually_lt hψ.continuousAt (by rw [hψ0]; exact hbase.1)
  have hhi : ∀ᶠ t in 𝓝 t0, ψ t < b t :=
    hψ.continuousAt.eventually_lt hb (by rw [hψ0]; exact hbase.2)
  have heq : p =ᶠ[𝓝 t0] ψ := by
    filter_upwards [hlo,hhi,hψroot] with t htlo hthi htroot
    exact (hunique t (ψ t) ⟨htlo,hthi⟩ htroot).symm
  exact hψ.congr_of_eventuallyEq heq
theorem scalar_isInvertible (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) : L.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (L 1) hL
      continuous_toFun := by
        change Continuous (fun x : ℝ => L 1 * x)
        fun_prop
      continuous_invFun := by
        change Continuous (fun x : ℝ => (L 1)⁻¹ * x)
        fun_prop }
  refine ⟨e, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change L 1 * x = L x
  have hval : L x = x * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul x 1
  rw [hval]
  ring
theorem unique_root_contDiffAt_of_partial_ne_zero
    (F : ℝ × ℝ → ℝ) (a b p : ℝ → ℝ) (t0 : ℝ) (n : ℕ) (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n F (t0,p t0))
    (hpartial : deriv (fun q => F (t0,q)) (p t0) ≠ 0)
    (ha : ContinuousAt a t0) (hb : ContinuousAt b t0)
    (hbase : p t0 ∈ Ioo (a t0) (b t0)) (hroot : F (t0,p t0) = 0)
    (hunique : ∀ t q, q ∈ Ioo (a t) (b t) → F (t,q) = 0 → q = p t) :
    ContDiffAt ℝ n p t0 := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hpart : deriv (fun q => F (t0,q)) (p t0) =
      (fderiv ℝ F (t0,p t0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 := by
    have hc : HasDerivAt (fun q : ℝ => (t0,q)) (0,1) (p t0) :=
      (hasDerivAt_const (p t0) t0).prodMk (hasDerivAt_id (p t0))
    exact ((hF.hasStrictFDerivAt hn').hasFDerivAt.comp_hasDerivAt
      (f := fun q : ℝ => (t0,q)) (p t0) hc).deriv
  apply unique_root_contDiffAt F a b p t0 n hn hF
  · apply scalar_isInvertible
    rwa [← hpart]
  · exact ha
  · exact hb
  · exact hbase
  · exact hroot
  · exact hunique
theorem pointwise_unique_of_periodic_selection_unique
    (F : ℝ → ℝ → ℝ) (a b p : ℝ → ℝ) (T : ℝ)
    (hFper : ∀ q, Function.Periodic (fun t => F t q) T)
    (haper : Function.Periodic a T) (hbper : Function.Periodic b T)
    (hpper : Function.Periodic p T)
    (hin : ∀ t, p t ∈ Ioo (a t) (b t)) (hroot : ∀ t, F t (p t) = 0)
    (hunique : ∀ q : ℝ → ℝ, Function.Periodic q T →
      (∀ t, q t ∈ Ioo (a t) (b t)) → (∀ t, F t (q t) = 0) → q = p)
    (t0 z : ℝ) (hz : z ∈ Ioo (a t0) (b t0)) (hzero : F t0 z = 0) : z = p t0 := by
  classical
  let Orbit : ℝ → Prop := fun t => ∃ k : ℤ, t = t0 + (k : ℝ)*T
  have hOrbit (t : ℝ) : Orbit (t+T) ↔ Orbit t := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k-1, ?_⟩
      push_cast
      nlinarith [hk]
    · rintro ⟨k, hk⟩
      refine ⟨k+1, ?_⟩
      push_cast
      nlinarith [hk]
  let q : ℝ → ℝ := fun t => if Orbit t then z else p t
  have hqper : Function.Periodic q T := by
    intro t
    simp only [q, hOrbit, hpper t]
  have hqin : ∀ t, q t ∈ Ioo (a t) (b t) := by
    intro t
    by_cases ht : Orbit t
    · have hqt : q t = z := by simp only [q, ite_eq_left ht]
      rw [hqt]
      obtain ⟨k, rfl⟩ := ht
      rw [(haper.int_mul k) t0, (hbper.int_mul k) t0]
      exact hz
    · simpa only [q, ite_eq_right ht] using hin t
  have hqroot : ∀ t, F t (q t) = 0 := by
    intro t
    by_cases ht : Orbit t
    · have hqt : q t = z := by simp only [q, ite_eq_left ht]
      rw [hqt]
      obtain ⟨k, rfl⟩ := ht
      exact (((hFper z).int_mul k) t0).trans hzero
    · simpa only [q, ite_eq_right ht] using hroot t
  have heq := hunique q hqper hqin hqroot
  have hbase : Orbit t0 := ⟨0, by simp⟩
  have hvalue := congrArg (fun r : ℝ → ℝ => r t0) heq
  simpa only [q, ite_eq_left hbase] using hvalue
theorem transversality_unique_root_at
    (Am Ap : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (φm φp : ℝ → ℝ → ℝ) (T : ℝ) (p0 : ℝ → ℝ)
    (htr : Transversality Am Ap x0 φm φp T p0)
    (hm : Function.Periodic (fun t => φm (x0 t) t) T)
    (hp : Function.Periodic (fun t => φp (x0 t) t) T)
    (hH : ∀ q, Function.Periodic (fun t => H0 Am Ap x0 φm φp t q) T)
    (t q : ℝ) (hq : q ∈ Ioo (φm (x0 t) t) (φp (x0 t) t))
    (hzero : H0 Am Ap x0 φm φp t q = 0) : q = p0 t := by
  exact pointwise_unique_of_periodic_selection_unique (H0 Am Ap x0 φm φp)
    (fun t => φm (x0 t) t) (fun t => φp (x0 t) t) p0 T hH hm hp
    htr.periodic htr.in_interval htr.root htr.unique t q hq hzero
theorem transversality_contDiffAt_root
    (Am Ap : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (φm φp : ℝ → ℝ → ℝ) (T : ℝ) (p0 : ℝ → ℝ)
    (htr : Transversality Am Ap x0 φm φp T p0)
    (hm : Function.Periodic (fun t => φm (x0 t) t) T)
    (hp : Function.Periodic (fun t => φp (x0 t) t) T)
    (hHper : ∀ q, Function.Periodic (fun t => H0 Am Ap x0 φm φp t q) T)
    (t0 : ℝ) (n : ℕ) (hn : n ≠ 0)
    (hmcont : ContinuousAt (fun t => φm (x0 t) t) t0)
    (hpcont : ContinuousAt (fun t => φp (x0 t) t) t0)
    (hH : ContDiffAt ℝ n (fun v : ℝ × ℝ => H0 Am Ap x0 φm φp v.1 v.2) (t0,p0 t0)) :
    ContDiffAt ℝ n p0 t0 := by
  apply unique_root_contDiffAt_of_partial_ne_zero
    (fun v : ℝ × ℝ => H0 Am Ap x0 φm φp v.1 v.2)
    (fun t => φm (x0 t) t) (fun t => φp (x0 t) t) p0 t0 n hn hH
  · exact ne_of_lt (htr.deriv_neg t0)
  · exact hmcont
  · exact hpcont
  · exact htr.in_interval t0
  · exact htr.root t0
  · intro t q hq hz
    exact transversality_unique_root_at Am Ap x0 φm φp T p0 htr hm hp hHper t q hq hz
theorem transversality_contDiff_of_smoothData
    (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 um up : ℝ → ℝ)
    (φm φp : ℝ → ℝ → ℝ) (T : ℝ) (p0 : ℝ → ℝ) (m n : ℕ) (hn : n ≠ 0)
    (hdata : SmoothData Am Ap fm fp x0 um up T m)
    (hred : ReducedSolutions Am Ap fm fp x0 um up T φm φp)
    (htr : Transversality Am Ap x0 φm φp T p0)
    (hmcont : Continuous (fun t => φm (x0 t) t))
    (hpcont : Continuous (fun t => φp (x0 t) t))
    (hH : ContDiff ℝ n (fun v : ℝ × ℝ => H0 Am Ap x0 φm φp v.1 v.2)) :
    ContDiff ℝ n p0 := by
  rcases hdata with ⟨_, _, _, hxper, _, _, hAmper, hApper, _⟩
  have hm : Function.Periodic (fun t => φm (x0 t) t) T := by
    intro t
    simp only [hxper, hred.periodic_m]
  have hp : Function.Periodic (fun t => φp (x0 t) t) T := by
    intro t
    simp only [hxper, hred.periodic_p]
  have hHper (q : ℝ) : Function.Periodic (fun t => H0 Am Ap x0 φm φp t q) T := by
    intro t
    simp only [H0, hxper, hred.periodic_m, hred.periodic_p, hAmper, hApper]
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact transversality_contDiffAt_root Am Ap x0 φm φp T p0 htr hm hp hHper t n hn
    hmcont.continuousAt hpcont.continuousAt hH.contDiffAt
theorem conditions_pointwise_unique_root
    (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 um up : ℝ → ℝ)
    (T : ℝ) (n : ℕ) (h : Conditions Am Ap fm fp x0 um up T n) :
    ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
      ReducedSolutions Am Ap fm fp x0 um up T φm φp ∧
      PhaseCondition Am Ap x0 φm φp ∧ Transversality Am Ap x0 φm φp T p0 ∧
      ∀ t q, q ∈ Ioo (φm (x0 t) t) (φp (x0 t) t) →
        H0 Am Ap x0 φm φp t q = 0 → q = p0 t := by
  obtain ⟨φm, φp, p0, hred, hphase, htr⟩ := h.reduced
  rcases h.smooth with ⟨_, _, _, hxper, _, _, hAmper, hApper, _⟩
  have hm : Function.Periodic (fun t => φm (x0 t) t) T := by
    intro t
    simp only [hxper, hred.periodic_m]
  have hp : Function.Periodic (fun t => φp (x0 t) t) T := by
    intro t
    simp only [hxper, hred.periodic_p]
  have hHper (q : ℝ) : Function.Periodic (fun t => H0 Am Ap x0 φm φp t q) T := by
    intro t
    simp only [H0, hxper, hred.periodic_m, hred.periodic_p, hAmper, hApper]
  exact ⟨φm, φp, p0, hred, hphase, htr,
    transversality_unique_root_at Am Ap x0 φm φp T p0 htr hm hp hHper⟩
end DiplomEngine.FirstOrderGeneral.RootRegularity
namespace DiplomEngine.FirstOrderGeneral.WitnessAudit
open Diplom DiplomRepair Set Filter
open scoped Topology intervalIntegral
noncomputable def wAm : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ => 1
noncomputable def wAp : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ => -1
noncomputable def wFm : ℝ → ℝ → ℝ → ℝ → ℝ := fun u _ _ _ => u
noncomputable def wFp : ℝ → ℝ → ℝ → ℝ → ℝ := fun u _ _ _ => u - 2
noncomputable def wx0 : ℝ → ℝ := fun _ => 0
noncomputable def wum : ℝ → ℝ := fun _ => Real.exp 1
noncomputable def wup : ℝ → ℝ := fun _ => 2
noncomputable def phiPath (x : ℝ) : ℝ := if x = 0 then 0 else Real.exp (-x)
noncomputable def phiPathFam : ℝ → ℝ → ℝ := fun x _ => phiPath x
noncomputable def phiConstTwo : ℝ → ℝ → ℝ := fun _ _ => 2
noncomputable def pPath : ℝ → ℝ := fun _ => 1
noncomputable def phiSmooth (x : ℝ) : ℝ := Real.exp (-x)
noncomputable def phiSmoothFam : ℝ → ℝ → ℝ := fun x _ => phiSmooth x
noncomputable def pSmooth : ℝ → ℝ := fun _ => 3 / 2
lemma phiPath_zero : phiPath 0 = 0 := ite_eq_left rfl
lemma phiPath_of_ne {x : ℝ} (hx : x ≠ 0) : phiPath x = Real.exp (-x) := ite_eq_right hx
lemma phiPathFam_at_x0 (t : ℝ) : phiPathFam (wx0 t) t = 0 := by
  show phiPath 0 = 0
  exact ite_eq_left rfl
lemma phiSmoothFam_at_x0 (t : ℝ) : phiSmoothFam (wx0 t) t = 1 := by
  simp [phiSmoothFam, phiSmooth, wx0]
lemma phiConstTwo_at (t : ℝ) : phiConstTwo (wx0 t) t = 2 := rfl
lemma hasDerivAt_phiPath {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt phiPath (-Real.exp (-x)) x := by
  have heq : phiPath =ᶠ[𝓝 x] fun y => Real.exp (-y) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact ite_eq_right hy
  have hbase : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * -1) x :=
    (hasDerivAt_neg x).exp
  rw [mul_neg_one] at hbase
  exact (EventuallyEq.hasDerivAt_iff heq).mpr hbase
lemma not_continuousAt_phiPath : ¬ ContinuousAt phiPath 0 := by
  intro hc
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδlt⟩ := hc (1 / 2) (by norm_num)
  set x := min (δ / 2) (1 / 2) with hxdef
  have hxpos : 0 < x := lt_min (by positivity) (by norm_num)
  have hxle : x ≤ 1 / 2 := min_le_right _ _
  have hdist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]
    calc x ≤ δ / 2 := min_le_left _ _
      _ < δ := by linarith [hδ]
  have h := hδlt hdist
  rw [phiPath_of_ne (ne_of_gt hxpos), phiPath_zero, Real.dist_eq, sub_zero,
    abs_of_pos (Real.exp_pos _)] at h
  have hle := Real.add_one_le_exp (-x)
  linarith
lemma deriv_phiPath_zero : deriv phiPath 0 = 0 :=
  deriv_zero_of_not_differentiableAt (fun h => not_continuousAt_phiPath h.continuousAt)
lemma wEq_m_path (x t : ℝ) :
    wAm (phiPathFam x t) x t 0 * deriv (fun y => phiPathFam y t) x
      + wFm (phiPathFam x t) x t 0 = 0 := by
  show 1 * deriv phiPath x + phiPath x = 0
  by_cases hx : x = 0
  · subst hx
    rw [deriv_phiPath_zero, phiPath_zero]
    norm_num
  · rw [(hasDerivAt_phiPath hx).deriv, phiPath_of_ne hx]
    ring
lemma wEq_p (x t : ℝ) :
    wAp (phiConstTwo x t) x t 0 * deriv (fun y => phiConstTwo y t) x
      + wFp (phiConstTwo x t) x t 0 = 0 := by
  show -1 * deriv (fun _ : ℝ => (2 : ℝ)) x + (2 - 2) = 0
  rw [deriv_const]
  norm_num
lemma wreduced_path :
    ReducedSolutions wAm wAp wFm wFp wx0 wum wup 1 phiPathFam phiConstTwo where
  periodic_m := fun x t => rfl
  periodic_p := fun x t => rfl
  eq_m := wEq_m_path
  eq_p := wEq_p
  bc_m := fun t => by
    show phiPath (-1) = Real.exp 1
    rw [phiPath_of_ne (by norm_num)]
    norm_num
  bc_p := fun t => rfl
  order := fun t => by
    show phiPath 0 < 2
    rw [phiPath_zero]
    norm_num
  sign_m := fun x t => by show (0 : ℝ) < 1; norm_num
  sign_p := fun x t => by show (-1 : ℝ) < 0; norm_num
lemma wphase_path : PhaseCondition wAm wAp wx0 phiPathFam phiConstTwo := by
  constructor
  · intro t u hu
    rw [phiPathFam_at_x0] at hu ⊢
    show (0 : ℝ) < ∫ _s in (0 : ℝ)..u, (1 : ℝ)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact hu.1
  · intro t u hu
    rw [phiPathFam_at_x0] at hu
    show (0 : ℝ) < ∫ _s in (2 : ℝ)..u, (-1 : ℝ)
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hu2 : u < 2 := hu.2
    simp only [mul_neg, mul_one]
    linarith
lemma wH0_path (t p : ℝ) : H0 wAm wAp wx0 phiPathFam phiConstTwo t p = 2 - 2 * p := by
  unfold H0
  rw [phiPathFam_at_x0, phiConstTwo_at]
  show (∫ _s in (2 : ℝ)..p, (-1 : ℝ)) - (∫ _s in (0 : ℝ)..p, (1 : ℝ)) = 2 - 2 * p
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul]
  ring
lemma wtrans_path : Transversality wAm wAp wx0 phiPathFam phiConstTwo 1 pPath where
  periodic := fun t => rfl
  in_interval := fun t => by
    rw [phiPathFam_at_x0]
    show (1 : ℝ) ∈ Ioo (0 : ℝ) 2
    exact ⟨by norm_num, by norm_num⟩
  root := fun t => by
    rw [wH0_path]
    show (2 : ℝ) - 2 * 1 = 0
    norm_num
  deriv_neg := fun t => by
    rw [show (fun p => H0 wAm wAp wx0 phiPathFam phiConstTwo t p) = fun p => 2 - 2 * p
      from funext (wH0_path t)]
    show deriv (fun p : ℝ => 2 - 2 * p) (1 : ℝ) < 0
    norm_num [deriv_const_sub, deriv_const_mul_field]
  unique := fun q hper hin hq => by
    funext t
    have h := hq t
    rw [wH0_path] at h
    have hqt : q t = 1 := by linarith
    show q t = pPath t
    exact hqt
lemma wEq_m_smooth (x t : ℝ) :
    wAm (phiSmoothFam x t) x t 0 * deriv (fun y => phiSmoothFam y t) x
      + wFm (phiSmoothFam x t) x t 0 = 0 := by
  show 1 * deriv (fun y => Real.exp (-y)) x + Real.exp (-x) = 0
  rw [((hasDerivAt_neg x).exp).deriv]
  ring
lemma wreduced_smooth :
    ReducedSolutions wAm wAp wFm wFp wx0 wum wup 1 phiSmoothFam phiConstTwo where
  periodic_m := fun x t => rfl
  periodic_p := fun x t => rfl
  eq_m := wEq_m_smooth
  eq_p := wEq_p
  bc_m := fun t => by
    show Real.exp (-(-1)) = Real.exp 1
    norm_num
  bc_p := fun t => rfl
  order := fun t => by
    show Real.exp (-(0 : ℝ)) < 2
    rw [neg_zero, Real.exp_zero]
    norm_num
  sign_m := fun x t => by show (0 : ℝ) < 1; norm_num
  sign_p := fun x t => by show (-1 : ℝ) < 0; norm_num
lemma wphase_smooth : PhaseCondition wAm wAp wx0 phiSmoothFam phiConstTwo := by
  refine ⟨?_, ?_⟩
  · intro t u hu
    rw [phiSmoothFam_at_x0] at hu ⊢
    show (0 : ℝ) < ∫ _s in (1 : ℝ)..u, (1 : ℝ)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hu1 : 1 < u := hu.1
    simp only [sub_pos]
    exact hu1
  · intro t u hu
    rw [phiSmoothFam_at_x0] at hu
    show (0 : ℝ) < ∫ _s in (2 : ℝ)..u, (-1 : ℝ)
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hu2 : u < 2 := hu.2
    simp only [mul_neg, mul_one]
    linarith
lemma wH0_smooth (t p : ℝ) : H0 wAm wAp wx0 phiSmoothFam phiConstTwo t p = 3 - 2 * p := by
  unfold H0
  rw [phiSmoothFam_at_x0, phiConstTwo_at]
  show (∫ _s in (2 : ℝ)..p, (-1 : ℝ)) - (∫ _s in (1 : ℝ)..p, (1 : ℝ)) = 3 - 2 * p
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul]
  ring
lemma wtrans_smooth : Transversality wAm wAp wx0 phiSmoothFam phiConstTwo 1 pSmooth where
  periodic := fun t => rfl
  in_interval := fun t => by
    rw [phiSmoothFam_at_x0]
    show (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2
    exact ⟨by norm_num, by norm_num⟩
  root := fun t => by
    rw [wH0_smooth]
    show (3 : ℝ) - 2 * (3 / 2) = 0
    norm_num
  deriv_neg := fun t => by
    rw [show (fun p => H0 wAm wAp wx0 phiSmoothFam phiConstTwo t p) = fun p => 3 - 2 * p
      from funext (wH0_smooth t)]
    show deriv (fun p : ℝ => 3 - 2 * p) (3 / 2 : ℝ) < 0
    norm_num [deriv_const_sub, deriv_const_mul_field]
  unique := fun q hper hin hq => by
    funext t
    have h := hq t
    rw [wH0_smooth] at h
    have hqt : q t = 3 / 2 := by linarith
    show q t = pSmooth t
    exact hqt
theorem wconditions (n : ℕ) : Conditions wAm wAp wFm wFp wx0 wum wup 1 n := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · dsimp [SmoothData]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ContDiff ℝ _ (fun _ : ℝ => (0 : ℝ)); fun_prop
    · show ContDiff ℝ _ (fun _ : ℝ => Real.exp 1); fun_prop
    · show ContDiff ℝ _ (fun _ : ℝ => (2 : ℝ)); fun_prop
    · intro t; rfl
    · intro t; rfl
    · intro t; rfl
    · intro u x t ε; rfl
    · intro u x t ε; rfl
    · intro u x t ε; rfl
    · intro u x t ε; rfl
    · show ContDiff ℝ _ (fun _ : ℝ × ℝ × ℝ × ℝ => (1 : ℝ)); fun_prop
    · show ContDiff ℝ _ (fun _ : ℝ × ℝ × ℝ × ℝ => (-1 : ℝ)); fun_prop
    · show ContDiff ℝ _ (fun q : ℝ × ℝ × ℝ × ℝ => q.1); fun_prop
    · show ContDiff ℝ _ (fun q : ℝ × ℝ × ℝ × ℝ => q.1 - 2); fun_prop
    · intro t; show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1; exact ⟨by norm_num, by norm_num⟩
  · intro t
    show (1 : ℝ) ≠ -1 ∧ (0 : ℝ) ≠ 0 - 2
    exact ⟨by norm_num, by norm_num⟩
  · exact ⟨phiSmoothFam, phiConstTwo, pSmooth, wreduced_smooth, wphase_smooth, wtrans_smooth⟩
theorem witness_regularity_not_forced (n : ℕ) :
    ∃ (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 um up : ℝ → ℝ),
      Conditions Am Ap fm fp x0 um up 1 n ∧
      ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
        ReducedSolutions Am Ap fm fp x0 um up 1 φm φp ∧
        PhaseCondition Am Ap x0 φm φp ∧
        Transversality Am Ap x0 φm φp 1 p0 ∧
        ¬ ContinuousAt (fun x => φm x 0) 0 :=
  ⟨wAm, wAp, wFm, wFp, wx0, wum, wup, wconditions n,
    phiPathFam, phiConstTwo, pPath, wreduced_path, wphase_path, wtrans_path,
    by
      show ¬ ContinuousAt (fun x => phiPathFam x 0) 0
      exact not_continuousAt_phiPath⟩
theorem smooth_package_exists_same_data (n : ℕ) :
    ∃ (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 um up : ℝ → ℝ),
      Conditions Am Ap fm fp x0 um up 1 n ∧
      ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
        ReducedSolutions Am Ap fm fp x0 um up 1 φm φp ∧
        PhaseCondition Am Ap x0 φm φp ∧
        Transversality Am Ap x0 φm φp 1 p0 ∧
        (∀ t, ContDiff ℝ n (fun x => φm x t)) := by
  refine ⟨wAm, wAp, wFm, wFp, wx0, wum, wup, wconditions n,
    phiSmoothFam, phiConstTwo, pSmooth, wreduced_smooth, wphase_smooth, wtrans_smooth,
    fun t => ?_⟩
  show ContDiff ℝ n (fun x => Real.exp (-x))
  exact Real.contDiff_exp.comp contDiff_neg
end DiplomEngine.FirstOrderGeneral.WitnessAudit
namespace DiplomEngine.FirstOrderGeneral.BlowupAudit
open Diplom DiplomRepair Set Filter
open DiplomEngine.FirstOrderGeneral.WitnessAudit
open scoped Topology intervalIntegral
noncomputable def bFm : ℝ → ℝ → ℝ → ℝ → ℝ := fun u _ _ _ => -u ^ 2
noncomputable def bx0 : ℝ → ℝ := fun _ => 1 / 2
noncomputable def bum : ℝ → ℝ := fun _ => 1
noncomputable def phiBlast (x : ℝ) : ℝ := if x < 0 then -x⁻¹ else 0
noncomputable def phiBlastFam : ℝ → ℝ → ℝ := fun x _ => phiBlast x
lemma phiBlast_of_neg {x : ℝ} (hx : x < 0) : phiBlast x = -x⁻¹ := ite_eq_left hx
lemma phiBlast_of_nonneg {x : ℝ} (hx : 0 ≤ x) : phiBlast x = 0 :=
  ite_eq_right (not_lt.mpr hx)
lemma phiBlast_zero : phiBlast 0 = 0 := ite_eq_right (by norm_num)
lemma phiBlastFam_at_x0 (t : ℝ) : phiBlastFam (bx0 t) t = 0 := by
  show phiBlast (1 / 2) = 0
  exact ite_eq_right (by norm_num)
lemma hasDerivAt_phiBlast_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt phiBlast ((x ^ 2)⁻¹) x := by
  have heq : phiBlast =ᶠ[𝓝 x] fun y => -y⁻¹ := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact ite_eq_left hy
  have hbase : HasDerivAt (fun y : ℝ => -y⁻¹) (-(-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_inv (ne_of_lt hx)).neg
  rw [neg_neg] at hbase
  exact (EventuallyEq.hasDerivAt_iff heq).mpr hbase
lemma not_continuousAt_phiBlast : ¬ ContinuousAt phiBlast 0 := by
  intro hc
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδlt⟩ := hc 1 one_pos
  set m := min (δ / 2) 1 with hmdef
  have hmpos : 0 < m := lt_min (by positivity) one_pos
  have hmle : m ≤ 1 := min_le_right _ _
  set x := -m with hxdef
  have hxneg : x < 0 := by linarith [hmpos]
  have hdist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hxneg]
    have hxm : -x = m := by linarith [hxdef]
    rw [hxm]
    calc m ≤ δ / 2 := min_le_left _ _
      _ < δ := by linarith [hδ]
  have h := hδlt hdist
  rw [phiBlast_of_neg hxneg, phiBlast_zero, Real.dist_eq, sub_zero] at h
  have hval : -x⁻¹ = m⁻¹ := by
    have hxm : x = -m := rfl
    rw [hxm, inv_neg, neg_neg]
  rw [hval, abs_of_pos (inv_pos.mpr hmpos)] at h
  have hm1 : (1 : ℝ) ≤ m⁻¹ := by
    rw [inv_eq_one_div]
    exact (one_le_div hmpos).mpr hmle
  linarith
lemma deriv_phiBlast_zero : deriv phiBlast 0 = 0 :=
  deriv_zero_of_not_differentiableAt (fun h => not_continuousAt_phiBlast h.continuousAt)
lemma bEq_m (x t : ℝ) :
    wAm (phiBlastFam x t) x t 0 * deriv (fun y => phiBlastFam y t) x
      + bFm (phiBlastFam x t) x t 0 = 0 := by
  show 1 * deriv phiBlast x + -(phiBlast x)^2 = 0
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [(hasDerivAt_phiBlast_neg hx).deriv, phiBlast_of_neg hx, one_mul]
    have hx0 : x ≠ 0 := ne_of_lt hx
    field_simp [hx0]
    ring
  · subst hx
    rw [deriv_phiBlast_zero, phiBlast_zero]
    norm_num
  · have heq : phiBlast =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ite_eq_right (not_lt.mpr hy.le)
    rw [((EventuallyEq.hasDerivAt_iff heq).mpr (hasDerivAt_const x (0 : ℝ))).deriv,
      phiBlast_of_nonneg hx.le]
    norm_num
lemma breduced_blast :
    ReducedSolutions wAm wAp bFm wFp bx0 bum wup 1 phiBlastFam phiConstTwo where
  periodic_m := fun x t => rfl
  periodic_p := fun x t => rfl
  eq_m := bEq_m
  eq_p := wEq_p
  bc_m := fun t => by
    show phiBlast (-1) = 1
    rw [phiBlast_of_neg (by norm_num)]
    norm_num
  bc_p := fun t => rfl
  order := fun t => by
    show phiBlast (1 / 2) < 2
    rw [phiBlast_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  sign_m := fun x t => by show (0 : ℝ) < 1; norm_num
  sign_p := fun x t => by show (-1 : ℝ) < 0; norm_num
lemma bphase_blast : PhaseCondition wAm wAp bx0 phiBlastFam phiConstTwo := by
  constructor
  · intro t u hu
    rw [phiBlastFam_at_x0] at hu ⊢
    show (0 : ℝ) < ∫ _s in (0 : ℝ)..u, (1 : ℝ)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact hu.1
  · intro t u hu
    rw [phiBlastFam_at_x0] at hu
    show (0 : ℝ) < ∫ _s in (2 : ℝ)..u, (-1 : ℝ)
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hu2 : u < 2 := hu.2
    simp only [mul_neg, mul_one]
    linarith
lemma phiConstTwo_at_b (t : ℝ) : phiConstTwo (bx0 t) t = 2 := rfl
lemma bH0_blast (t p : ℝ) : H0 wAm wAp bx0 phiBlastFam phiConstTwo t p = 2 - 2 * p := by
  unfold H0
  rw [phiBlastFam_at_x0, phiConstTwo_at_b]
  show (∫ _s in (2 : ℝ)..p, (-1 : ℝ)) - (∫ _s in (0 : ℝ)..p, (1 : ℝ)) = 2 - 2 * p
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul]
  ring
lemma btrans_blast : Transversality wAm wAp bx0 phiBlastFam phiConstTwo 1 pPath where
  periodic := fun t => rfl
  in_interval := fun t => by
    rw [phiBlastFam_at_x0]
    show (1 : ℝ) ∈ Ioo (0 : ℝ) 2
    exact ⟨by norm_num, by norm_num⟩
  root := fun t => by
    rw [bH0_blast]
    show (2 : ℝ) - 2 * 1 = 0
    norm_num
  deriv_neg := fun t => by
    rw [show (fun p => H0 wAm wAp bx0 phiBlastFam phiConstTwo t p) = fun p => 2 - 2 * p
      from funext (bH0_blast t)]
    show deriv (fun p : ℝ => 2 - 2 * p) (1 : ℝ) < 0
    norm_num [deriv_const_sub, deriv_const_mul_field]
  unique := fun q _ _ hq => by
    funext t
    have h := hq t
    rw [bH0_blast] at h
    have hqt : q t = 1 := by linarith
    show q t = pPath t
    exact hqt
theorem bconditions (n : ℕ) : Conditions wAm wAp bFm wFp bx0 bum wup 1 n := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · dsimp [SmoothData]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ContDiff ℝ _ (fun _ : ℝ => (1 / 2 : ℝ)); fun_prop
    · show ContDiff ℝ _ (fun _ : ℝ => (1 : ℝ)); fun_prop
    · show ContDiff ℝ _ (fun _ : ℝ => (2 : ℝ)); fun_prop
    · intro t; rfl
    · intro t; rfl
    · intro t; rfl
    · intro u x t ε; rfl
    · intro u x t ε; rfl
    · intro u x t ε; rfl
    · intro u x t ε; rfl
    · show ContDiff ℝ _ (fun _ : ℝ × ℝ × ℝ × ℝ => (1 : ℝ)); fun_prop
    · show ContDiff ℝ _ (fun _ : ℝ × ℝ × ℝ × ℝ => (-1 : ℝ)); fun_prop
    · show ContDiff ℝ _ (fun q : ℝ × ℝ × ℝ × ℝ => -q.1 ^ 2); fun_prop
    · show ContDiff ℝ _ (fun q : ℝ × ℝ × ℝ × ℝ => q.1 - 2); fun_prop
    · intro t; show (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1; exact ⟨by norm_num, by norm_num⟩
  · intro t
    show (1 : ℝ) ≠ -1 ∧ -(0 : ℝ) ^ 2 ≠ 0 - 2
    exact ⟨by norm_num, by norm_num⟩
  · exact ⟨phiBlastFam, phiConstTwo, pPath, breduced_blast, bphase_blast, btrans_blast⟩
theorem no_classical_left_solution :
    ¬ ∃ g : ℝ → ℝ, (∀ x, DifferentiableAt ℝ g x) ∧
      (∀ x, wAm (g x) x 0 0 * deriv g x + bFm (g x) x 0 0 = 0) ∧ g (-1) = 1 := by
  rintro ⟨g, hd, heq, h0⟩
  have hode : ∀ x, deriv g x = g x ^ 2 := by
    intro x
    have h := heq x
    change 1 * deriv g x + -(g x)^2 = 0 at h
    linarith
  have hmono : Monotone g :=
    monotone_of_deriv_nonneg (fun x => hd x) (fun x => by rw [hode x]; positivity)
  have hge : ∀ x, -1 ≤ x → 1 ≤ g x := fun x hx => by
    have h := hmono hx
    rw [h0] at h
    exact h
  have hinv : ∀ x, -1 ≤ x → (g x)⁻¹ = -x := by
    intro x hx
    rcases eq_or_lt_of_le hx with hxx | hxx
    · rw [← hxx, h0]
      norm_num
    · have hcont : ContinuousOn (fun y => (g y)⁻¹ + y) (Icc (-1) x) := by
        intro y hy
        exact (((hd y).inv (ne_of_gt (lt_of_lt_of_le one_pos (hge y hy.1)))).add
          differentiableAt_id).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (fun y => (g y)⁻¹ + y) (Ioo (-1) x) := by
        intro y hy
        exact (((hd y).inv (ne_of_gt (lt_of_lt_of_le one_pos (hge y hy.1.le)))).add
          differentiableAt_id).differentiableWithinAt
      obtain ⟨c, hc, hsc⟩ := exists_deriv_eq_slope (fun y => (g y)⁻¹ + y) hxx hcont hdiff
      have hgc : g c ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos (hge c hc.1.le))
      have hc0 : deriv (fun y => (g y)⁻¹ + y) c = 0 := by
        have h1 : HasDerivAt (fun y => (g y)⁻¹ + y) (-(deriv g c) / (g c) ^ 2 + 1) c := by
          show HasDerivAt (fun y => g⁻¹ y + y) _ c
          exact ((hd c).hasDerivAt.inv hgc).add (hasDerivAt_id c)
        rw [h1.deriv, hode c, neg_div, div_self (pow_ne_zero 2 hgc)]
        ring
      rw [hc0] at hsc
      have hnum : (g x)⁻¹ + x - ((g (-1))⁻¹ + -1) = 0 := by
        have hsc' := hsc.symm
        rw [div_eq_zero_iff] at hsc'
        rcases hsc' with h0' | h0'
        · exact h0'
        · exfalso
          have : x + 1 ≠ 0 := by linarith [hxx]
          exact this (by linarith [h0'])
      rw [h0] at hnum
      norm_num at hnum
      linarith
  have h00 := hinv 0 (by norm_num)
  have h10 : (1 : ℝ) ≤ g 0 := hge 0 (by norm_num)
  have hpos : (0 : ℝ) < (g 0)⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos h10)
  rw [neg_zero] at h00
  linarith
theorem classical_reduced_solvability_not_implied (n : ℕ) :
    ∃ (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 um up : ℝ → ℝ),
      Conditions Am Ap fm fp x0 um up 1 n ∧
      (∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
        ReducedSolutions Am Ap fm fp x0 um up 1 φm φp ∧
        PhaseCondition Am Ap x0 φm φp ∧
        Transversality Am Ap x0 φm φp 1 p0) ∧
      ¬ ∃ g : ℝ → ℝ, (∀ x, DifferentiableAt ℝ g x) ∧
        (∀ x, Am (g x) x 0 0 * deriv g x + fm (g x) x 0 0 = 0) ∧ g (-1) = 1 :=
  ⟨wAm, wAp, bFm, wFp, bx0, bum, wup, bconditions n,
    ⟨phiBlastFam, phiConstTwo, pPath, breduced_blast, bphase_blast, btrans_blast⟩,
    no_classical_left_solution⟩
end DiplomEngine.FirstOrderGeneral.BlowupAudit
namespace Diplom
structure ReducedSolutionsClassical (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (φm φp : ℝ → ℝ → ℝ) : Prop where
  periodic_m : ∀ x t, φm x (t + T) = φm x t
  periodic_p : ∀ x t, φp x (t + T) = φp x t
  diff_m : ∀ x t, DifferentiableAt ℝ (fun y => φm y t) x
  diff_p : ∀ x t, DifferentiableAt ℝ (fun y => φp y t) x
  eq_m : ∀ x t,
    Aminus (φm x t) x t 0 * deriv (fun y => φm y t) x
      + fminus (φm x t) x t 0 = 0
  eq_p : ∀ x t,
    Aplus (φp x t) x t 0 * deriv (fun y => φp y t) x
      + fplus (φp x t) x t 0 = 0
  bc_m : ∀ t, φm (-1) t = uMinus t
  bc_p : ∀ t, φp 1 t = uPlus t
  order : ∀ t, φm (x0 t) t < φp (x0 t) t
  sign_m : ∀ x t, 0 < Aminus (φm x t) x t 0
  sign_p : ∀ x t, Aplus (φp x t) x t 0 < 0
theorem ReducedSolutionsClassical.toReducedSolutions
    {Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x0 uMinus uPlus : ℝ → ℝ} {T : ℝ} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedSolutionsClassical Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp) :
    ReducedSolutions Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp where
  periodic_m := h.periodic_m
  periodic_p := h.periodic_p
  eq_m := h.eq_m
  eq_p := h.eq_p
  bc_m := h.bc_m
  bc_p := h.bc_p
  order := h.order
  sign_m := h.sign_m
  sign_p := h.sign_p
theorem ReducedSolutionsClassical.continuousAt_m
    {Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x0 uMinus uPlus : ℝ → ℝ} {T : ℝ} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedSolutionsClassical Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp)
    (x t : ℝ) : ContinuousAt (fun y => φm y t) x :=
  (h.diff_m x t).continuousAt
theorem ReducedSolutionsClassical.hasDerivAt_m
    {Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x0 uMinus uPlus : ℝ → ℝ} {T : ℝ} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedSolutionsClassical Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp)
    (x t : ℝ) : HasDerivAt (fun y => φm y t) (deriv (fun y => φm y t) x) x :=
  (h.diff_m x t).hasDerivAt
structure ConditionsC (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) : Prop where
  hT : 0 < T
  smooth : SmoothData Aminus Aplus fminus fplus x0 uMinus uPlus T (n + 3)
  jump : Condition1Jump Aminus Aplus fminus fplus x0
  reduced : ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
    ReducedSolutionsClassical Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp ∧
    PhaseCondition Aminus Aplus x0 φm φp ∧
    Transversality Aminus Aplus x0 φm φp T p0
theorem conditions_of_conditionsC
    {Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x0 uMinus uPlus : ℝ → ℝ} {T : ℝ} {n : ℕ}
    (h : ConditionsC Aminus Aplus fminus fplus x0 uMinus uPlus T n) :
    Conditions Aminus Aplus fminus fplus x0 uMinus uPlus T n where
  hT := h.hT
  smooth := h.smooth
  jump := h.jump
  reduced := by
    obtain ⟨φm, φp, p0, hred, hphase, htr⟩ := h.reduced
    exact ⟨φm, φp, p0, hred.toReducedSolutions, hphase, htr⟩
end Diplom
namespace DiplomEngine.FirstOrderGeneral.ClassicalInterfaceAudit
open Diplom DiplomRepair Set Filter
open DiplomEngine.FirstOrderGeneral.WitnessAudit
open DiplomEngine.FirstOrderGeneral.BlowupAudit
open scoped Topology intervalIntegral
lemma wreduced_smooth_classical :
    ReducedSolutionsClassical wAm wAp wFm wFp wx0 wum wup 1 phiSmoothFam phiConstTwo where
  periodic_m := wreduced_smooth.periodic_m
  periodic_p := wreduced_smooth.periodic_p
  diff_m := fun x t => ((hasDerivAt_neg x).exp).differentiableAt
  diff_p := fun x t => differentiableAt_const 2
  eq_m := wreduced_smooth.eq_m
  eq_p := wreduced_smooth.eq_p
  bc_m := wreduced_smooth.bc_m
  bc_p := wreduced_smooth.bc_p
  order := wreduced_smooth.order
  sign_m := wreduced_smooth.sign_m
  sign_p := wreduced_smooth.sign_p
theorem wconditionsC (n : ℕ) : ConditionsC wAm wAp wFm wFp wx0 wum wup 1 n where
  hT := (wconditions n).hT
  smooth := (wconditions n).smooth
  jump := (wconditions n).jump
  reduced := ⟨phiSmoothFam, phiConstTwo, pSmooth, wreduced_smooth_classical,
    wphase_smooth, wtrans_smooth⟩
theorem path_package_not_classical :
    ¬ ReducedSolutionsClassical wAm wAp wFm wFp wx0 wum wup 1 phiPathFam phiConstTwo := by
  intro h
  exact not_continuousAt_phiPath (h.diff_m 0 0).continuousAt
theorem blast_conditionsC_false (n : ℕ) :
    ¬ ConditionsC wAm wAp bFm wFp bx0 bum wup 1 n := by
  intro h
  obtain ⟨φm, φp, p0, hred, hphase, htr⟩ := h.reduced
  exact no_classical_left_solution
    ⟨fun x => φm x 0, fun x => hred.diff_m x 0, fun x => hred.eq_m x 0, by
      show φm (-1) 0 = 1
      rw [hred.bc_m 0]
      rfl⟩
theorem conditionsC_strictly_stronger (n : ℕ) :
    ∃ (Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ) (x0 um up : ℝ → ℝ),
      Conditions Am Ap fm fp x0 um up 1 n ∧
      ¬ ConditionsC Am Ap fm fp x0 um up 1 n :=
  ⟨wAm, wAp, bFm, wFp, bx0, bum, wup, bconditions n, blast_conditionsC_false n⟩
end DiplomEngine.FirstOrderGeneral.ClassicalInterfaceAudit
namespace DiplomEngine.FirstOrderGeneral.ClassicalBootstrap
open Diplom DiplomRepair Set Filter
open scoped Topology
theorem classical_reduced_contDiff
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) (k : ℕ)
    (hA : ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf : ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hdiff : ∀ x, DifferentiableAt ℝ (fun y => φ y t) x)
    (hsign : ∀ x, A (φ x t) x t 0 ≠ 0)
    (heq : ∀ x, A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0) :
    ContDiff ℝ k (fun y => φ y t) := by
  have hderiv : deriv (fun y => φ y t)
      = (fun x => -f (φ x t) x t 0) / (fun x => A (φ x t) x t 0) := by
    funext x
    have hx := heq x
    have hne := hsign x
    show deriv (fun y => φ y t) x = -f (φ x t) x t 0 / A (φ x t) x t 0
    rw [eq_div_iff hne, mul_comm]
    linarith [hx]
  suffices hAll : ∀ m ≤ k, ContDiff ℝ m (fun y => φ y t) from hAll k le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun x => (hdiff x).continuousAt
  | succ m ihm =>
    intro hmk
    have hmm : m ≤ k := Nat.le_of_succ_le hmk
    have him : ContDiff ℝ m (fun y => φ y t) := ihm hmm
    have hmap : ContDiff ℝ m (fun x => (φ x t, (x, (t, (0 : ℝ))))) :=
      him.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => hdiff x, fun hcon => by simp at hcon, ?_⟩
    rw [hderiv]
    apply ContDiff.div
    · exact ((hf.of_le (by exact_mod_cast hmm)).comp hmap).neg
    · exact (hA.of_le (by exact_mod_cast hmm)).comp hmap
    · intro x
      exact hsign x
end DiplomEngine.FirstOrderGeneral.ClassicalBootstrap
namespace Diplom
theorem ReducedSolutionsClassical.contDiff_m
    {Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x0 uMinus uPlus : ℝ → ℝ} {T : ℝ} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedSolutionsClassical Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp)
    {k : ℕ}
    (hAm : ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => Aminus q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hfm : ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => fminus q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    ∀ t, ContDiff ℝ k (fun y => φm y t) :=
  fun t => DiplomEngine.FirstOrderGeneral.ClassicalBootstrap.classical_reduced_contDiff
    Aminus fminus φm t k hAm hfm
    (fun x => h.diff_m x t) (fun x => ne_of_gt (h.sign_m x t)) (fun x => h.eq_m x t)
theorem ReducedSolutionsClassical.contDiff_p
    {Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x0 uMinus uPlus : ℝ → ℝ} {T : ℝ} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedSolutionsClassical Aminus Aplus fminus fplus x0 uMinus uPlus T φm φp)
    {k : ℕ}
    (hAp : ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => Aplus q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hfp : ContDiff ℝ k (fun q : ℝ × ℝ × ℝ × ℝ => fplus q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    ∀ t, ContDiff ℝ k (fun y => φp y t) :=
  fun t => DiplomEngine.FirstOrderGeneral.ClassicalBootstrap.classical_reduced_contDiff
    Aplus fplus φp t k hAp hfp
    (fun x => h.diff_p x t) (fun x => ne_of_lt (h.sign_p x t)) (fun x => h.eq_p x t)
theorem conditionsC_witnesses_contDiff
    {Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ} {x0 um up : ℝ → ℝ} {T : ℝ} {n : ℕ}
    (h : ConditionsC Am Ap fm fp x0 um up T n) :
    ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
      ReducedSolutionsClassical Am Ap fm fp x0 um up T φm φp ∧
      PhaseCondition Am Ap x0 φm φp ∧ Transversality Am Ap x0 φm φp T p0 ∧
      (∀ t, ContDiff ℝ (n + 3) (fun y => φm y t)) ∧
      (∀ t, ContDiff ℝ (n + 3) (fun y => φp y t)) := by
  obtain ⟨φm, φp, p0, hred, hphase, htr⟩ := h.reduced
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hAm, hAp, hfm, hfp, _⟩ := h.smooth
  exact ⟨φm, φp, p0, hred, hphase, htr,
    hred.contDiff_m hAm hfm, hred.contDiff_p hAp hfp⟩
end Diplom
namespace DiplomEngine.FirstOrderGeneral.ClassicalJoint
open Set Filter Metric
open scoped Topology intervalIntegral
theorem exists_cthickening_ne_zero {F : ℝ × ℝ × ℝ × ℝ → ℝ} (hF : Continuous F)
    {K : Set (ℝ × ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hKF : ∀ k ∈ K, F k ≠ 0) :
    ∃ r > 0, ∀ y ∈ cthickening r K, F y ≠ 0 := by
  have hopen : IsOpen (F ⁻¹' {0}ᶜ) := isOpen_compl_singleton.preimage hF
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hopen (fun k hk => hKF k hk)
  exact ⟨r, hr, fun y hy => by
    have := hsub hy
    simpa using this⟩
theorem partial_fst_continuous (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ => deriv (fun u => F u q.2.1 q.2.2.1 q.2.2.2) q.1) := by
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ => deriv (fun u => F u q.2.1 q.2.2.1 q.2.2.2) q.1)
      = fun q => fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ => F r.1 r.2.1 r.2.2.1 r.2.2.2)
        q (1, 0, 0, 0) := by
    funext q
    have hc : HasDerivAt (fun u : ℝ => (u, q.2.1, q.2.2.1, q.2.2.2)) (1, 0, 0, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (q.2.1, q.2.2.1, q.2.2.2))
    exact ((hF.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt
      (f := fun u : ℝ => (u, q.2.1, q.2.2.1, q.2.2.2)) q.1 hc).deriv
  rw [heq]
  exact ((hF.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
noncomputable def Gred (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -f q.1 q.2.1 q.2.2.1 q.2.2.2 / A q.1 q.2.1 q.2.2.1 q.2.2.2
noncomputable def GredDy (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -(deriv (fun u => f u q.2.1 q.2.2.1 q.2.2.2) q.1 * A q.1 q.2.1 q.2.2.1 q.2.2.2
    - f q.1 q.2.1 q.2.2.1 q.2.2.2
      * deriv (fun u => A u q.2.1 q.2.2.1 q.2.2.2) q.1)
    / (A q.1 q.2.1 q.2.2.1 q.2.2.2)^2
theorem hasDerivAt_Gred_fst (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ)
    (hA1 : ContDiff ℝ 1 (fun r : ℝ × ℝ × ℝ × ℝ => A r.1 r.2.1 r.2.2.1 r.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun r : ℝ × ℝ × ℝ × ℝ => f r.1 r.2.1 r.2.2.1 r.2.2.2))
    (hne : A q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0) :
    HasDerivAt (fun u => Gred A f (u, q.2)) (GredDy A f q) q.1 := by
  have hcurved : DifferentiableAt ℝ (fun u : ℝ => (u, (q.2.1, (q.2.2.1, q.2.2.2)))) q.1 :=
    differentiableAt_id.prodMk
      ((differentiableAt_const q.2.1).prodMk
        ((differentiableAt_const q.2.2.1).prodMk (differentiableAt_const q.2.2.2)))
  have hdF : DifferentiableAt ℝ (fun u => f u q.2.1 q.2.2.1 q.2.2.2) q.1 := by
    have h := (hf1.differentiable (by norm_num) (q.1, q.2.1, q.2.2.1, q.2.2.2)).comp q.1
      hcurved
    exact h
  have hdG : DifferentiableAt ℝ (fun u => A u q.2.1 q.2.2.1 q.2.2.2) q.1 := by
    have h := (hA1.differentiable (by norm_num) (q.1, q.2.1, q.2.2.1, q.2.2.2)).comp q.1
      hcurved
    exact h
  have hdiv := (hdF.hasDerivAt.neg).div hdG.hasDerivAt hne
  convert hdiv using 1
  · funext u
    rfl
  · unfold GredDy
    simp only [Pi.neg_apply]
    ring
theorem abs_sub_le_of_mem_uIcc {u a b : ℝ} (h : u ∈ uIcc a b) : |u - b| ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h
    rw [abs_of_nonpos (by linarith [h.2]), abs_of_nonpos (by linarith [hab])]
    linarith [h.1]
  · rw [uIcc_of_ge hab] at h
    rw [abs_of_nonneg (by linarith [h.1]), abs_of_nonneg (by linarith [hab])]
    linarith [h.2]
theorem Gred_sub_bound_on_tube
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hA1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    {K₀ : Set (ℝ × ℝ × ℝ × ℝ)} {r L : ℝ}
    (hrtube : ∀ q ∈ cthickening r K₀, A q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0)
    (hGybound : ∀ q ∈ cthickening r K₀, |GredDy A f q| ≤ L)
    (x t y₁ y₂ : ℝ)
    (hseg : ∀ u ∈ uIcc y₁ y₂, (u, (x, (t, (0 : ℝ)))) ∈ cthickening r K₀) :
    |Gred A f (y₁, (x, (t, 0))) - Gred A f (y₂, (x, (t, 0)))| ≤ L * |y₁ - y₂| := by
  have mvt : ∀ {a b : ℝ}, a ≤ b →
      (∀ u ∈ uIcc a b, (u, (x, (t, (0 : ℝ)))) ∈ cthickening r K₀) →
      |Gred A f (a, (x, (t, 0))) - Gred A f (b, (x, (t, 0)))| ≤ L * |a - b| := by
    intro a b hab hseg'
    rcases eq_or_lt_of_le hab with heq | hlt
    · subst heq
      simp
    · have hcont : ContinuousOn (fun u => Gred A f (u, (x, (t, 0)))) (Icc a b) := by
        intro u hu
        have hu' : u ∈ uIcc a b := by rwa [uIcc_of_le hab]
        exact (hasDerivAt_Gred_fst A f (u, (x, (t, 0))) hA1 hf1
          (hrtube _ (hseg' u hu'))).continuousAt.continuousWithinAt
      have hdiffG : DifferentiableOn ℝ (fun u => Gred A f (u, (x, (t, 0)))) (Ioo a b) := by
        intro u hu
        have hu' : u ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨hu.1.le, hu.2.le⟩
        exact (hasDerivAt_Gred_fst A f (u, (x, (t, 0))) hA1 hf1
          (hrtube _ (hseg' u hu'))).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hsc⟩ := exists_deriv_eq_slope _ hlt hcont hdiffG
      have hcseg : c ∈ uIcc a b := by
        rw [uIcc_of_le hab]
        exact ⟨hc.1.le, hc.2.le⟩
      have hcval : deriv (fun u => Gred A f (u, (x, (t, 0)))) c
          = GredDy A f (c, (x, (t, 0))) :=
        (hasDerivAt_Gred_fst A f (c, (x, (t, 0))) hA1 hf1 (hrtube _ (hseg' c hcseg))).deriv
      rw [hcval] at hsc
      have heq2 : Gred A f (b, (x, (t, 0))) - Gred A f (a, (x, (t, 0)))
          = GredDy A f (c, (x, (t, 0))) * (b - a) := by
        have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        field_simp [hne] at hsc
        linarith [hsc]
      rw [abs_sub_comm, heq2, abs_mul]
      calc |GredDy A f (c, (x, (t, 0)))| * |b - a|
          ≤ L * |b - a| :=
            mul_le_mul_of_nonneg_right (hGybound _ (hseg' c hcseg)) (abs_nonneg _)
        _ = L * |a - b| := by rw [abs_sub_comm]
  rcases le_total y₁ y₂ with hy | hy
  · exact mvt hy hseg
  · have h := mvt hy (by rwa [uIcc_comm] at hseg)
    rw [abs_sub_comm (Gred A f (y₁, (x, (t, 0)))) (Gred A f (y₂, (x, (t, 0)))),
      abs_sub_comm y₁ y₂]
    exact h
theorem tube_gronwall_bound (z : ℝ → ℝ) (M K η c : ℝ)
    (_hM : -1 ≤ M) (hK : 0 ≤ K) (hη : 0 ≤ η) (_hc : 0 < c)
    (hz : Differentiable ℝ z) (hinit : |z (-1)| ≤ η)
    (hsmall : gronwallBound η K η (M + 1) < c)
    (hbound : ∀ y ∈ Icc (-1) M, |z y| ≤ c → |deriv z y| ≤ K * |z y| + η) :
    ∀ x ∈ Icc (-1) M, |z x| ≤ gronwallBound η K η (M + 1) := by
  have hlocal (w : ℝ) (hw : w ∈ Icc (-1) M)
      (hstay : ∀ y ∈ Ico (-1) w, |z y| ≤ c) :
      |z w| ≤ gronwallBound η K η (M + 1) := by
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := z) (f' := deriv z) (δ := η) (K := K) (ε := η)
      (a := -1) (b := w) hz.continuous.continuousOn
      (fun y _ => (hz y).hasDerivAt.hasDerivWithinAt)
      (by simpa only [Real.norm_eq_abs] using hinit)
      (fun y hy => by
        simpa only [Real.norm_eq_abs] using
          hbound y ⟨hy.1, hy.2.le.trans hw.2⟩ (hstay y hy))
      w ⟨hw.1, le_rfl⟩
    exact (show |z w| ≤ gronwallBound η K η (w - -1) by
      simpa only [Real.norm_eq_abs] using hg).trans
      ((gronwallBound_mono hη hη hK) (by linarith [hw.2]))
  have hstay : ∀ x ∈ Icc (-1) M, |z x| < c := by
    by_contra h
    push Not at h
    obtain ⟨x, hx, hxc⟩ := h
    let bad : Set ℝ := Icc (-1) M ∩ {x | c ≤ |z x|}
    have hclosed : IsClosed bad :=
      isClosed_Icc.inter (isClosed_le continuous_const hz.continuous.abs)
    have hcompact : IsCompact bad :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn
      (show bad.Nonempty from ⟨x, hx, hxc⟩) continuous_id.continuousOn
    have hbefore : ∀ y ∈ Ico (-1) w, |z y| ≤ c := by
      intro y hy
      by_contra hn
      have hbad : y ∈ bad := ⟨⟨hy.1, hy.2.le.trans hw.1.2⟩, (lt_of_not_ge hn).le⟩
      have hh : w ≤ y := hmin hbad
      linarith [hy.2]
    have hh := hlocal w hw.1 hbefore
    have hc_le : c ≤ |z w| := hw.2
    linarith
  intro x hx
  exact hlocal x hx (fun y hy => (hstay y ⟨hy.1, hy.2.le.trans hx.2⟩).le)
theorem classical_reduced_estimate_left
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (um : ℝ → ℝ)
    (hA1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hdiff : ∀ x t, DifferentiableAt ℝ (fun y => φ y t) x)
    (hsign : ∀ x t, A (φ x t) x t 0 ≠ 0)
    (heq : ∀ x t, A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0)
    (hum : Continuous um) (hbc : ∀ t, φ (-1) t = um t)
    (t₀ M ε : ℝ) (hM : -1 ≤ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, dist t t₀ < δ → ∀ x ∈ Icc (-1) M, |φ x t - φ x t₀| < ε := by
  have hg₀cont : Continuous (fun x => φ x t₀) :=
    (show Differentiable ℝ (fun x => φ x t₀) from fun x => hdiff x t₀).continuous
  have hmapcont : Continuous (fun x : ℝ => (φ x t₀, (x, (t₀, (0 : ℝ))))) :=
    hg₀cont.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  let K₀ : Set (ℝ × ℝ × ℝ × ℝ) :=
    (fun x => (φ x t₀, (x, (t₀, (0 : ℝ))))) '' Icc (-1) M
  have hK₀c : IsCompact K₀ := isCompact_Icc.image hmapcont
  have hK₀e : K₀.Nonempty := (nonempty_Icc.mpr hM).image _
  have hKF : ∀ q ∈ K₀, A q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0 := by
    rintro _ ⟨x, _, rfl⟩
    exact hsign x t₀
  obtain ⟨r, hr, hrtube⟩ := exists_cthickening_ne_zero hA1.continuous hK₀c hKF
  have hctc : IsCompact (cthickening r K₀) := hK₀c.cthickening
  have hctne : (cthickening r K₀).Nonempty :=
    hK₀e.mono (subset_closure.trans (closure_subset_cthickening r K₀))
  have hGycont : ContinuousOn (GredDy A f) (cthickening r K₀) := by
    unfold GredDy
    apply ContinuousOn.div
    · exact (((partial_fst_continuous f hf1).continuousOn.mul
        hA1.continuous.continuousOn).sub
        (hf1.continuous.continuousOn.mul
          (partial_fst_continuous A hA1).continuousOn)).neg
    · exact hA1.continuous.continuousOn.pow 2
    · intro q hq
      exact pow_ne_zero 2 (hrtube q hq)
  obtain ⟨qL, hqL, hLmax⟩ := hctc.exists_isMaxOn hctne hGycont.abs
  let L := |GredDy A f qL|
  have hL : 0 ≤ L := abs_nonneg _
  have hGybound : ∀ q ∈ cthickening r K₀, |GredDy A f q| ≤ L :=
    fun q hq => hLmax hq
  have hGcont : ContinuousOn (Gred A f) (cthickening r K₀) :=
    hf1.continuous.continuousOn.neg.div hA1.continuous.continuousOn hrtube
  have hGunif := hctc.uniformContinuousOn_of_continuous hGcont
  let K := L + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hKpos : 0 < K := by linarith
  let E := Real.exp (K * (M + 1))
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hKpos.le (by linarith))
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one hE1
  let c := min (r / 2) ε
  have hc : 0 < c := lt_min (by positivity) hε
  let η := c / (4 * E)
  have hη : 0 < η := by positivity
  have hηc : η ≤ c := div_le_self hc.le (by linarith : 1 ≤ 4 * E)
  have hgb : gronwallBound η K η (M + 1) ≤ c / 2 := by
    rw [gronwallBound_of_K_ne_0 hKpos.ne']
    change η * E + η / K * (E - 1) ≤ c / 2
    calc η * E + η / K * (E - 1) ≤ η * E + η / K * E := by
          gcongr
          linarith
      _ ≤ η * E + η * E := by
          gcongr
          exact div_le_self hη.le hK1
      _ = c / 2 := by dsimp [η]; field_simp; ring
  obtain ⟨δu, hδu, hδum⟩ := Metric.continuousAt_iff.mp hum.continuousAt η hη
  obtain ⟨δG, hδG, hδGm⟩ := Metric.uniformContinuousOn_iff.mp hGunif η hη
  refine ⟨min (r / 2) (min δu δG), by positivity, ?_⟩
  intro t ht
  have htr : dist t t₀ ≤ r / 2 := (ht.trans_le (min_le_left _ _)).le
  have htu : dist t t₀ < δu := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htG : dist t t₀ < δG := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let z : ℝ → ℝ := fun y => φ y t - φ y t₀
  have hz : Differentiable ℝ z := fun y => (hdiff y t).sub (hdiff y t₀)
  have hzinit : |z (-1)| ≤ η := by
    dsimp [z]
    rw [hbc, hbc]
    exact (show |um t - um t₀| < η from by
      simpa only [Real.dist_eq] using hδum htu).le
  have hderiv_eq (s y : ℝ) :
      deriv (fun y' => φ y' s) y = Gred A f (φ y s, (y, (s, 0))) := by
    change deriv (fun y' => φ y' s) y = -f (φ y s) y s 0 / A (φ y s) y s 0
    rw [eq_div_iff (hsign y s), mul_comm]
    linarith [heq y s]
  have hzval (y : ℝ) : deriv z y =
      Gred A f (φ y t, (y, (t, 0))) - Gred A f (φ y t₀, (y, (t₀, 0))) := by
    change deriv (fun y => φ y t - φ y t₀) y = _
    rw [deriv_fun_sub (hdiff y t) (hdiff y t₀), hderiv_eq t y, hderiv_eq t₀ y]
  have htube (y : ℝ) (hy : y ∈ Icc (-1) M) (u : ℝ) (hu : |u - φ y t₀| ≤ r / 2) :
      (u, (y, (t, (0 : ℝ)))) ∈ cthickening r K₀ := by
    apply mem_cthickening_of_dist_le _ (φ y t₀, (y, (t₀, (0 : ℝ)))) r K₀
      (show (φ y t₀, (y, (t₀, (0 : ℝ)))) ∈ K₀ from ⟨y, hy, rfl⟩)
    change max (dist u (φ y t₀)) (max (dist y y) (max (dist t t₀) (dist (0 : ℝ) 0))) ≤ r
    simp only [dist_self, max_eq_left dist_nonneg, max_eq_right dist_nonneg]
    exact max_le (by rw [Real.dist_eq]; linarith) (by linarith)
  have hbound : ∀ y ∈ Icc (-1) M, |z y| ≤ c → |deriv z y| ≤ K * |z y| + η := by
    intro y hy hyz
    have hseg : ∀ u ∈ uIcc (φ y t) (φ y t₀), (u, (y, (t, (0 : ℝ)))) ∈ cthickening r K₀ := by
      intro u hu
      apply htube y hy u
      exact (abs_sub_le_of_mem_uIcc hu).trans (hyz.trans (min_le_left _ _))
    have hb₁ := Gred_sub_bound_on_tube A f hA1 hf1 hrtube hGybound y t (φ y t) (φ y t₀) hseg
    have hm₁ := htube y hy (φ y t₀) (by simp; positivity)
    have hm₂ : (φ y t₀, (y, (t₀, (0 : ℝ)))) ∈ cthickening r K₀ :=
      mem_cthickening_of_dist_le _ _ r K₀ (⟨y, hy, rfl⟩ : _ ∈ K₀) (by simp; positivity)
    have hdG : dist (φ y t₀, (y, (t, (0 : ℝ)))) (φ y t₀, (y, (t₀, (0 : ℝ)))) < δG := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
        max_eq_right dist_nonneg] using htG
    have hb₂ : |Gred A f (φ y t₀, (y, (t, 0))) - Gred A f (φ y t₀, (y, (t₀, 0)))| < η := by
      simpa only [Real.dist_eq] using hδGm _ hm₁ _ hm₂ hdG
    rw [hzval]
    calc |Gred A f (φ y t, (y, (t, 0))) - Gred A f (φ y t₀, (y, (t₀, 0)))|
        ≤ |Gred A f (φ y t, (y, (t, 0))) - Gred A f (φ y t₀, (y, (t, 0)))| +
          |Gred A f (φ y t₀, (y, (t, 0))) - Gred A f (φ y t₀, (y, (t₀, 0)))| := abs_sub_le _ _ _
      _ ≤ L * |z y| + η := add_le_add hb₁ hb₂.le
      _ ≤ K * |z y| + η := by dsimp [K]; nlinarith [abs_nonneg (z y)]
  intro x hx
  have hzsmall := tube_gronwall_bound z M K η c hM hKpos.le hη.le hc hz hzinit
    (hgb.trans_lt (by linarith)) hbound x hx
  exact hzsmall.trans_lt (hgb.trans_lt (by have := min_le_right (r / 2) ε; linarith))
theorem classical_reduced_continuousOn_left
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (um : ℝ → ℝ)
    (hA1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hdiff : ∀ x t, DifferentiableAt ℝ (fun y => φ y t) x)
    (hsign : ∀ x t, A (φ x t) x t 0 ≠ 0)
    (heq : ∀ x t, A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0)
    (hum : Continuous um) (hbc : ∀ t, φ (-1) t = um t) :
    ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Ici (-1 : ℝ) ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have hp1 : -1 ≤ p.1 := hp.1
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δt, hδt, htime⟩ := classical_reduced_estimate_left A f φ um hA1 hf1
    hdiff hsign heq hum hbc p.2 (p.1 + 1) (ε / 2) (by linarith) (by positivity)
  obtain ⟨δx, hδx, hspace⟩ := Metric.continuousAt_iff.mp
    (hdiff p.1 p.2).continuousAt (ε / 2) (by positivity)
  refine ⟨min 1 (min δt δx), by positivity, ?_⟩
  intro q hq hd
  have hx : dist q.1 p.1 < min 1 (min δt δx) :=
    lt_of_le_of_lt (le_max_left _ _) hd
  have ht : dist q.2 p.2 < min 1 (min δt δx) :=
    lt_of_le_of_lt (le_max_right _ _) hd
  have hqx : q.1 ∈ Icc (-1) (p.1 + 1) := by
    refine ⟨hq.1, ?_⟩
    have hh := (abs_lt.mp (show |q.1 - p.1| < 1 from by
      simpa only [Real.dist_eq] using hx.trans_le (min_le_left _ _))).2
    linarith
  have htime' := htime q.2 (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))) q.1 hqx
  have hspace' := hspace (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq] at hspace' ⊢
  exact (abs_sub_le (φ q.1 q.2) (φ q.1 p.2) (φ p.1 p.2)).trans_lt
    (by linarith)
theorem classical_reduced_continuousOn_right
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (up : ℝ → ℝ)
    (hA1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hdiff : ∀ x t, DifferentiableAt ℝ (fun y => φ y t) x)
    (hsign : ∀ x t, A (φ x t) x t 0 ≠ 0)
    (heq : ∀ x t, A (φ x t) x t 0 * deriv (fun y => φ y t) x + f (φ x t) x t 0 = 0)
    (hup : Continuous up) (hbc : ∀ t, φ 1 t = up t) :
    ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Iic (1 : ℝ) ×ˢ (univ : Set ℝ)) := by
  let Ar := fun u x t e => A u (-x) t e
  let fr := fun u x t e => -f u (-x) t e
  let ψ := fun x t => φ (-x) t
  have hmap : ContDiff ℝ 1
      (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, -q.2.1, q.2.2.1, q.2.2.2)) := by fun_prop
  have hAr : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => Ar q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    hA1.comp hmap
  have hfr : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => fr q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    (hf1.comp hmap).neg
  have hψ (x t : ℝ) : HasDerivAt (fun y => ψ y t)
      (-deriv (fun y => φ y t) (-x)) x := by
    have hh := (hdiff (-x) t).hasDerivAt.comp x (hasDerivAt_neg x)
    convert! hh using 1
    simp only [mul_neg_one]
  have hψeq (x t : ℝ) :
      Ar (ψ x t) x t 0 * deriv (fun y => ψ y t) x + fr (ψ x t) x t 0 = 0 := by
    rw [(hψ x t).deriv]
    dsimp [Ar, fr, ψ]
    linarith [heq (-x) t]
  have hψbc (t : ℝ) : ψ (-1) t = up t := by simpa only [ψ, neg_neg] using hbc t
  have hleft := classical_reduced_continuousOn_left Ar fr ψ up hAr hfr
    (fun x t => (hψ x t).differentiableAt) (fun x t => hsign (-x) t) hψeq hup hψbc
  have hreflect : Continuous (fun p : ℝ × ℝ => (-p.1, p.2)) := by fun_prop
  have hj := hleft.comp hreflect.continuousOn (s := Iic (1 : ℝ) ×ˢ (univ : Set ℝ))
    (by
      intro p hp
      have hp1 : p.1 ≤ 1 := hp.1
      exact ⟨by show (-1 : ℝ) ≤ -p.1; linarith, mem_univ _⟩)
  simpa only [Function.comp_def, ψ, neg_neg] using hj
theorem endState_continuous_of_joint
    (φ : ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (S : Set (ℝ × ℝ))
    (hφ : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) S)
    (hx0 : Continuous x0) (hmem : ∀ t, (x0 t, t) ∈ S) :
    Continuous (fun t => φ (x0 t) t) :=
  hφ.comp_continuous (hx0.prodMk continuous_id) hmem
end DiplomEngine.FirstOrderGeneral.ClassicalJoint
namespace Diplom
open Set
theorem ReducedSolutionsClassical.joint_continuousOn_m
    {Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ} {x0 um up : ℝ → ℝ}
    {T : ℝ} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedSolutionsClassical Am Ap fm fp x0 um up T φm φp)
    (hAm : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => Am q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hfm : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => fm q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hum : Continuous um) :
    ContinuousOn (fun p : ℝ × ℝ => φm p.1 p.2) (Ici (-1 : ℝ) ×ˢ (univ : Set ℝ)) :=
  DiplomEngine.FirstOrderGeneral.ClassicalJoint.classical_reduced_continuousOn_left
    Am fm φm um hAm hfm h.diff_m (fun x t => (h.sign_m x t).ne') h.eq_m hum h.bc_m
theorem ReducedSolutionsClassical.joint_continuousOn_p
    {Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ} {x0 um up : ℝ → ℝ}
    {T : ℝ} {φm φp : ℝ → ℝ → ℝ}
    (h : ReducedSolutionsClassical Am Ap fm fp x0 um up T φm φp)
    (hAp : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => Ap q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hfp : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => fp q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hup : Continuous up) :
    ContinuousOn (fun p : ℝ × ℝ => φp p.1 p.2) (Iic (1 : ℝ) ×ˢ (univ : Set ℝ)) :=
  DiplomEngine.FirstOrderGeneral.ClassicalJoint.classical_reduced_continuousOn_right
    Ap fp φp up hAp hfp h.diff_p (fun x t => (h.sign_p x t).ne) h.eq_p hup h.bc_p
theorem conditionsC_witnesses_jointContinuous
    {Am Ap fm fp : ℝ → ℝ → ℝ → ℝ → ℝ} {x0 um up : ℝ → ℝ} {T : ℝ} {n : ℕ}
    (h : ConditionsC Am Ap fm fp x0 um up T n) :
    ∃ φm φp : ℝ → ℝ → ℝ, ∃ p0 : ℝ → ℝ,
      ReducedSolutionsClassical Am Ap fm fp x0 um up T φm φp ∧
      PhaseCondition Am Ap x0 φm φp ∧ Transversality Am Ap x0 φm φp T p0 ∧
      ContinuousOn (fun p : ℝ × ℝ => φm p.1 p.2) (Ici (-1 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      ContinuousOn (fun p : ℝ × ℝ => φp p.1 p.2) (Iic (1 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      Continuous (fun t => φm (x0 t) t) ∧ Continuous (fun t => φp (x0 t) t) := by
  obtain ⟨φm, φp, p0, hred, hphase, htr⟩ := h.reduced
  obtain ⟨hx0, hum, hup, _, _, _, _, _, _, _, hAm, hAp, hfm, hfp, hxmem⟩ := h.smooth
  have horder : (1 : WithTop ℕ∞) ≤ (n + 3 : ℕ) := by
    exact_mod_cast (show (1 : ℕ) ≤ n + 3 by omega)
  have hcm := hred.joint_continuousOn_m (hAm.of_le horder) (hfm.of_le horder) hum.continuous
  have hcp := hred.joint_continuousOn_p (hAp.of_le horder) (hfp.of_le horder) hup.continuous
  refine ⟨φm, φp, p0, hred, hphase, htr, hcm, hcp, ?_, ?_⟩
  · exact DiplomEngine.FirstOrderGeneral.ClassicalJoint.endState_continuous_of_joint
      φm x0 _ hcm hx0.continuous (fun t => ⟨(hxmem t).1.le, mem_univ _⟩)
  · exact DiplomEngine.FirstOrderGeneral.ClassicalJoint.endState_continuous_of_joint
      φp x0 _ hcp hx0.continuous (fun t => ⟨(hxmem t).2.le, mem_univ _⟩)
end Diplom
namespace DiplomEngine.FirstOrderGeneral.VariationalPrep
open Diplom DiplomRepair Set Filter Metric
open DiplomEngine.FirstOrderGeneral.ClassicalJoint
open scoped Topology intervalIntegral
theorem partial_third_continuous (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ => deriv (fun s => F q.1 q.2.1 s q.2.2.2) q.2.2.1) := by
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ => deriv (fun s => F q.1 q.2.1 s q.2.2.2) q.2.2.1)
      = fun q => fderiv ℝ (fun r : ℝ × ℝ × ℝ × ℝ => F r.1 r.2.1 r.2.2.1 r.2.2.2)
        q (0, 0, 1, 0) := by
    funext q
    have hc : HasDerivAt (fun s : ℝ => (q.1, (q.2.1, (s, q.2.2.2)))) (0, 0, 1, 0) q.2.2.1 :=
      ((hasDerivAt_const q.2.2.1 q.1).prodMk
        ((hasDerivAt_const q.2.2.1 q.2.1).prodMk
          ((hasDerivAt_id q.2.2.1).prodMk (hasDerivAt_const q.2.2.1 q.2.2.2))))
    exact ((hF.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => (q.1, (q.2.1, (s, q.2.2.2)))) q.2.2.1 hc).deriv
  rw [heq]
  exact ((hF.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
noncomputable def GredDt (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -(deriv (fun s => f q.1 q.2.1 s q.2.2.2) q.2.2.1 * A q.1 q.2.1 q.2.2.1 q.2.2.2
    - f q.1 q.2.1 q.2.2.1 q.2.2.2
      * deriv (fun s => A q.1 q.2.1 s q.2.2.2) q.2.2.1)
    / (A q.1 q.2.1 q.2.2.1 q.2.2.2)^2
theorem hasDerivAt_Gred_third (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ)
    (hA1 : ContDiff ℝ 1 (fun r : ℝ × ℝ × ℝ × ℝ => A r.1 r.2.1 r.2.2.1 r.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun r : ℝ × ℝ × ℝ × ℝ => f r.1 r.2.1 r.2.2.1 r.2.2.2))
    (hne : A q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0) :
    HasDerivAt (fun s => Gred A f (q.1, (q.2.1, (s, q.2.2.2)))) (GredDt A f q) q.2.2.1 := by
  have hcurved : DifferentiableAt ℝ (fun s : ℝ => (q.1, (q.2.1, (s, q.2.2.2)))) q.2.2.1 :=
    (differentiableAt_const q.1).prodMk
      ((differentiableAt_const q.2.1).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const q.2.2.2)))
  have hdF : DifferentiableAt ℝ (fun s => f q.1 q.2.1 s q.2.2.2) q.2.2.1 := by
    have h := (hf1.differentiable (by norm_num) (q.1, q.2.1, q.2.2.1, q.2.2.2)).comp q.2.2.1
      hcurved
    exact h
  have hdG : DifferentiableAt ℝ (fun s => A q.1 q.2.1 s q.2.2.2) q.2.2.1 := by
    have h := (hA1.differentiable (by norm_num) (q.1, q.2.1, q.2.2.1, q.2.2.2)).comp q.2.2.1
      hcurved
    exact h
  have hdiv := (hdF.hasDerivAt.neg).div hdG.hasDerivAt hne
  convert hdiv using 1
  · funext s
    rfl
  · unfold GredDt
    simp only [Pi.neg_apply]
    ring
theorem GredDy_continuousOn (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hA1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    {K₀ : Set (ℝ × ℝ × ℝ × ℝ)} {r : ℝ}
    (hrtube : ∀ q ∈ cthickening r K₀, A q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0) :
    ContinuousOn (GredDy A f) (cthickening r K₀) := by
  unfold GredDy
  apply ContinuousOn.div
  · apply ContinuousOn.neg
    apply ContinuousOn.sub
    · exact ContinuousOn.mul ((partial_fst_continuous f hf1).continuousOn)
        hA1.continuous.continuousOn
    · exact ContinuousOn.mul hf1.continuous.continuousOn
        ((partial_fst_continuous A hA1).continuousOn)
  · exact (hA1.continuous.continuousOn).pow 2
  · intro q hq
    exact pow_ne_zero 2 (hrtube q hq)
theorem GredDt_continuousOn (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hA1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    {K₀ : Set (ℝ × ℝ × ℝ × ℝ)} {r : ℝ}
    (hrtube : ∀ q ∈ cthickening r K₀, A q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0) :
    ContinuousOn (GredDt A f) (cthickening r K₀) := by
  unfold GredDt
  apply ContinuousOn.div
  · apply ContinuousOn.neg
    apply ContinuousOn.sub
    · exact ContinuousOn.mul ((partial_third_continuous f hf1).continuousOn)
        hA1.continuous.continuousOn
    · exact ContinuousOn.mul hf1.continuous.continuousOn
        ((partial_third_continuous A hA1).continuousOn)
  · exact (hA1.continuous.continuousOn).pow 2
  · intro q hq
    exact pow_ne_zero 2 (hrtube q hq)
theorem Gred_continuousOn (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hA1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    {K₀ : Set (ℝ × ℝ × ℝ × ℝ)} {r : ℝ}
    (hrtube : ∀ q ∈ cthickening r K₀, A q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0) :
    ContinuousOn (Gred A f) (cthickening r K₀) := by
  unfold Gred
  apply ContinuousOn.div
  · exact hf1.continuous.continuousOn.neg
  · exact hA1.continuous.continuousOn
  · intro q hq
    exact hrtube q hq
theorem Gred_sub_split_of_tube
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hA1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    {K₀ : Set (ℝ × ℝ × ℝ × ℝ)} {r : ℝ}
    (hrtube : ∀ q ∈ cthickening r K₀, A q.1 q.2.1 q.2.2.1 q.2.2.2 ≠ 0)
    (x y₁ y₂ t₁ t₂ : ℝ)
    (hseg_y : ∀ u ∈ uIcc y₁ y₂, (u, (x, (t₂, (0 : ℝ)))) ∈ cthickening r K₀)
    (hseg_t : ∀ s ∈ uIcc t₁ t₂, (y₁, (x, (s, (0 : ℝ)))) ∈ cthickening r K₀) :
    Gred A f (y₂, (x, (t₂, 0))) - Gred A f (y₁, (x, (t₁, 0)))
      = (∫ u in y₁..y₂, GredDy A f (u, (x, (t₂, 0))))
        + (∫ s in t₁..t₂, GredDt A f (y₁, (x, (s, 0)))) := by
  have hstep1 : Gred A f (y₂, (x, (t₂, 0))) - Gred A f (y₁, (x, (t₂, 0)))
      = ∫ u in y₁..y₂, GredDy A f (u, (x, (t₂, 0))) := by
    have hd : ∀ u ∈ uIcc y₁ y₂,
        HasDerivAt (fun u' => Gred A f (u', (x, (t₂, 0))))
          (GredDy A f (u, (x, (t₂, 0)))) u :=
      fun u hu => hasDerivAt_Gred_fst A f (u, (x, (t₂, 0))) hA1 hf1 (hrtube _ (hseg_y u hu))
    have hint : IntervalIntegrable (fun u => GredDy A f (u, (x, (t₂, 0)))) volume y₁ y₂ :=
      ContinuousOn.intervalIntegrable (by
        have hcont := GredDy_continuousOn A f hA1 hf1 hrtube
        exact hcont.comp (continuous_id.prodMk
          (continuous_const.prodMk (continuous_const.prodMk continuous_const))).continuousOn
          (fun u hu => hseg_y u hu))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hstep2 : Gred A f (y₁, (x, (t₂, 0))) - Gred A f (y₁, (x, (t₁, 0)))
      = ∫ s in t₁..t₂, GredDt A f (y₁, (x, (s, 0))) := by
    have hd : ∀ s ∈ uIcc t₁ t₂,
        HasDerivAt (fun s' => Gred A f (y₁, (x, (s', 0))))
          (GredDt A f (y₁, (x, (s, 0)))) s :=
      fun s hs => hasDerivAt_Gred_third A f (y₁, (x, (s, 0))) hA1 hf1 (hrtube _ (hseg_t s hs))
    have hint : IntervalIntegrable (fun s => GredDt A f (y₁, (x, (s, 0)))) volume t₁ t₂ :=
      ContinuousOn.intervalIntegrable (by
        have hcont := GredDt_continuousOn A f hA1 hf1 hrtube
        exact hcont.comp (continuous_const.prodMk
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
          (fun s hs => hseg_t s hs))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  rw [show Gred A f (y₂, (x, (t₂, 0))) - Gred A f (y₁, (x, (t₁, 0)))
      = (Gred A f (y₂, (x, (t₂, 0))) - Gred A f (y₁, (x, (t₂, 0))))
        + (Gred A f (y₁, (x, (t₂, 0))) - Gred A f (y₁, (x, (t₁, 0)))) from by ring,
    hstep1, hstep2]
noncomputable def varSol (α β : ℝ → ℝ) (d : ℝ) (x : ℝ) : ℝ :=
  d * Phi (fun _ => 1) (fun y => -α y) (-1) x
    + linSol (fun _ => 1) (fun y => -α y) β (-1) x
theorem varSol_initial (α β : ℝ → ℝ) (d : ℝ) : varSol α β d (-1) = d := by
  simp [varSol, Phi, linSol_zero]
theorem varSol_hasDerivAt (α β : ℝ → ℝ) (d : ℝ)
    (hα : Continuous α) (hβ : Continuous β) (x : ℝ) :
    HasDerivAt (varSol α β d) (α x * varSol α β d x + β x) x := by
  have hαc : Continuous fun y => -α y := hα.neg
  have h1c : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have h1ne : ∀ x : ℝ, (1 : ℝ) ≠ 0 := fun _ => one_ne_zero
  have hPhi : HasDerivAt (fun y => d * Phi (fun _ => 1) (fun y => -α y) (-1) y)
      (d * (α x * Phi (fun _ => 1) (fun y => -α y) (-1) x)) x := by
    have h := (Phi_hasDerivAt (fun _ => 1) (fun y => -α y) (-1) h1c hαc h1ne x).const_mul d
    convert h using 1
    simp
  have hlin : HasDerivAt (linSol (fun _ => 1) (fun y => -α y) β (-1))
      (α x * linSol (fun _ => 1) (fun y => -α y) β (-1) x + β x) x := by
    have hd : HasDerivAt (linSol (fun _ => 1) (fun y => -α y) β (-1))
        (-((-α x) / 1) * Phi (fun _ => 1) (fun y => -α y) (-1) x
          * (∫ s in (-1)..x, ((β s / 1) / Phi (fun _ => 1) (fun y => -α y) (-1) s))
          + Phi (fun _ => 1) (fun y => -α y) (-1) x
            * ((β x / 1) / Phi (fun _ => 1) (fun y => -α y) (-1) x)) x :=
      (Phi_hasDerivAt (fun _ => 1) (fun y => -α y) (-1) h1c hαc h1ne x).mul
        (GPhi_hasDerivAt (fun _ => 1) (fun y => -α y) β (-1) h1c hαc hβ h1ne x)
    convert hd using 1
    unfold linSol
    have hP : Phi (fun _ => 1) (fun y => -α y) (-1) x ≠ 0 := Phi_ne_zero _ _ _ _
    field_simp
  convert hPhi.add hlin using 1
  · funext y
    rfl
  · unfold varSol
    ring
theorem varSol_continuous (α β : ℝ → ℝ) (d : ℝ)
    (hα : Continuous α) (hβ : Continuous β) : Continuous (varSol α β d) :=
  continuous_iff_continuousAt.mpr fun x =>
    (varSol_hasDerivAt α β d hα hβ x).continuousAt
theorem diffQuot_ode
    (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (t₀ h : ℝ) (hh : h ≠ 0) (x : ℝ)
    (hdiff_t : DifferentiableAt ℝ (fun y => φ y (t₀ + h)) x)
    (hdiff_0 : DifferentiableAt ℝ (fun y => φ y t₀) x)
    (heq_t : A (φ x (t₀ + h)) x (t₀ + h) 0 * deriv (fun y => φ y (t₀ + h)) x
      + f (φ x (t₀ + h)) x (t₀ + h) 0 = 0)
    (heq_0 : A (φ x t₀) x t₀ 0 * deriv (fun y => φ y t₀) x
      + f (φ x t₀) x t₀ 0 = 0)
    (hsign_t : A (φ x (t₀ + h)) x (t₀ + h) 0 ≠ 0)
    (hsign_0 : A (φ x t₀) x t₀ 0 ≠ 0)
    (hsplit : Gred A f (φ x (t₀ + h), (x, (t₀ + h, 0))) - Gred A f (φ x t₀, (x, (t₀, 0)))
      = (∫ u in φ x t₀..φ x (t₀ + h), GredDy A f (u, (x, (t₀ + h, 0))))
        + (∫ s in t₀..t₀ + h, GredDt A f (φ x t₀, (x, (s, 0))))) :
    HasDerivAt (fun y => (φ y (t₀ + h) - φ y t₀) / h)
      ((if φ x (t₀ + h) - φ x t₀ = 0 then GredDy A f (φ x t₀, (x, (t₀ + h, 0)))
          else (∫ u in φ x t₀..φ x (t₀ + h), GredDy A f (u, (x, (t₀ + h, 0))))
            / (φ x (t₀ + h) - φ x t₀))
        * ((φ x (t₀ + h) - φ x t₀) / h)
        + (∫ s in t₀..t₀ + h, GredDt A f (φ x t₀, (x, (s, 0)))) / h) x := by
  have hd : HasDerivAt (fun y => (φ y (t₀ + h) - φ y t₀) / h)
      ((Gred A f (φ x (t₀ + h), (x, (t₀ + h, 0))) - Gred A f (φ x t₀, (x, (t₀, 0)))) / h)
      x := by
    have hsub := ((hdiff_t.hasDerivAt).sub hdiff_0.hasDerivAt).div_const h
    have hvt : deriv (fun y => φ y (t₀ + h)) x
        = Gred A f (φ x (t₀ + h), (x, (t₀ + h, 0))) := by
      have hred := heq_t
      have hne := hsign_t
      show deriv (fun y => φ y (t₀ + h)) x
          = -f (φ x (t₀ + h)) x (t₀ + h) 0 / A (φ x (t₀ + h)) x (t₀ + h) 0
      rw [eq_div_iff hne, mul_comm]
      linarith [hred]
    have hv0 : deriv (fun y => φ y t₀) x = Gred A f (φ x t₀, (x, (t₀, 0))) := by
      have hred := heq_0
      have hne := hsign_0
      show deriv (fun y => φ y t₀) x = -f (φ x t₀) x t₀ 0 / A (φ x t₀) x t₀ 0
      rw [eq_div_iff hne, mul_comm]
      linarith [hred]
    convert hsub using 1
    rw [hvt, hv0]
  convert hd using 1
  rw [hsplit]
  by_cases hΔ : φ x (t₀ + h) - φ x t₀ = 0
  · rw [ite_eq_left hΔ]
    have hY : (∫ u in φ x t₀..φ x (t₀ + h), GredDy A f (u, (x, (t₀ + h, 0)))) = 0 := by
      rw [show φ x (t₀ + h) = φ x t₀ from by linarith [hΔ]]
      exact intervalIntegral.integral_same
    rw [hY, hΔ, zero_div]
    ring
  · rw [ite_eq_right hΔ]
    have hY2 : (∫ u in φ x t₀..φ x (t₀ + h), GredDy A f (u, (x, (t₀ + h, 0))))
        / (φ x (t₀ + h) - φ x t₀) * ((φ x (t₀ + h) - φ x t₀) / h)
        = (∫ u in φ x t₀..φ x (t₀ + h), GredDy A f (u, (x, (t₀ + h, 0)))) / h := by
      field_simp [hh, hΔ]
    rw [hY2, ← add_div]
end DiplomEngine.FirstOrderGeneral.VariationalPrep
