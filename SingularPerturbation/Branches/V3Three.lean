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
theorem Acurve_hasDerivAt_at (A : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t s0 : ℝ) (U0 U' dAu dAx dAe : ℝ)
    (hU0 : U s0 = U0)
    (hU : HasDerivAt U U' s0)
    (hF : HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      (k1ACLM dAu dAx dAe) (U0, x0 t + s0 * ξ, s0)) :
    HasDerivAt (fun s => A (U s) (x0 t + s * ξ) t s)
      (dAu * U' + dAx * ξ + dAe) s0 := by
  have hx : HasDerivAt (fun s : ℝ => x0 t + s * ξ) ξ s0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * ξ) ξ s0 := by
      simpa using (hasDerivAt_id s0).mul_const ξ
    exact h1.const_add (x0 t)
  have hc : HasDerivAt (fun s : ℝ => (U s, x0 t + s * ξ, s)) (U', ξ, 1) s0 :=
    hU.prodMk (hx.prodMk (hasDerivAt_id s0))
  have hF' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      (k1ACLM dAu dAx dAe) (U s0, x0 t + s0 * ξ, s0) := by
    simpa [hU0] using hF
  have hcomp := hF'.comp_hasDerivAt s0 hc
  have hval : (k1ACLM dAu dAx dAe) (U', ξ, 1) = dAu * U' + dAx * ξ + dAe := by
    rw [k1ACLM_apply]
    ring
  simpa [Function.comp_def, hval] using hcomp
noncomputable def duFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun u' => A u' x t e) u
noncomputable def dxFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun x' => A u x' t e) x
noncomputable def deFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun e' => A u x t e') e
end Diplom
namespace Diplom
private theorem hasDerivAt_add_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  exact hf.add hg
private theorem hasDerivAt_mul_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f' * g x + f x * g') x := by
  exact hf.mul hg
noncomputable def dduuFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun u' => duFun A t u' x e) u
noncomputable def dduxFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun x' => duFun A t u x' e) x
noncomputable def ddueFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun e' => duFun A t u x e') e
noncomputable def ddxuFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun u' => dxFun A t u' x e) u
noncomputable def ddxxFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun x' => dxFun A t u x' e) x
noncomputable def ddxeFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun e' => dxFun A t u x e') e
noncomputable def ddeuFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun u' => deFun A t u' x e) u
noncomputable def ddexFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun x' => deFun A t u x' e) x
noncomputable def ddeeFun (A : ℝ → ℝ → ℝ → ℝ → ℝ) (t u x e : ℝ) : ℝ :=
  deriv (fun e' => deFun A t u x e') e
theorem Acurve_hasDerivAt2 (A : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) (U0 u1 u2 : ℝ)
    (dduu ddux ddue ddxu ddxx ddxe ddeu ddex ddee : ℝ)
    (hU0 : U 0 = U0)
    (hU : HasDerivAt U u1 0)
    (hU2 : HasDerivAt (deriv U) u2 0)
    (hFdu : HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun A t q.1 q.2.1 q.2.2)
      (k1ACLM dduu ddux ddue) (U0, x0 t, 0))
    (hFdx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun A t q.1 q.2.1 q.2.2)
      (k1ACLM ddxu ddxx ddxe) (U0, x0 t, 0))
    (hFde : HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun A t q.1 q.2.1 q.2.2)
      (k1ACLM ddeu ddex ddee) (U0, x0 t, 0)) :
    HasDerivAt
      (fun s => duFun A t (U s) (x0 t + s * ξ) s * deriv U s
        + dxFun A t (U s) (x0 t + s * ξ) s * ξ
        + deFun A t (U s) (x0 t + s * ξ) s)
      ((dduu * u1 + ddux * ξ + ddue) * u1
        + duFun A t U0 (x0 t) 0 * u2
        + (ddxu * u1 + ddxx * ξ + ddxe) * ξ
        + (ddeu * u1 + ddex * ξ + ddee)) 0 := by
  have hdu := Acurve_hasDerivAt_at (fun u x _ e => duFun A t u x e) U x0 ξ t 0 U0 u1 dduu ddux ddue
    hU0 hU (by simpa using hFdu)
  have hdx := Acurve_hasDerivAt_at (fun u x _ e => dxFun A t u x e) U x0 ξ t 0 U0 u1 ddxu ddxx ddxe
    hU0 hU (by simpa using hFdx)
  have hde := Acurve_hasDerivAt_at (fun u x _ e => deFun A t u x e) U x0 ξ t 0 U0 u1 ddeu ddex ddee
    hU0 hU (by simpa using hFde)
  have hp1 := hasDerivAt_mul_fun hdu hU2
  have hp1' : HasDerivAt
      (fun s => duFun A t (U s) (x0 t + s * ξ) s * deriv U s)
      ((dduu * u1 + ddux * ξ + ddue) * u1 + duFun A t U0 (x0 t) 0 * u2) 0 := by
    simpa [hU.deriv, hU0] using hp1
  have hp2 : HasDerivAt
      (fun s => dxFun A t (U s) (x0 t + s * ξ) s * ξ)
      ((ddxu * u1 + ddxx * ξ + ddxe) * ξ) 0 := hdx.mul_const ξ
  have hp3 : HasDerivAt
      (fun s => deFun A t (U s) (x0 t + s * ξ) s)
      (ddeu * u1 + ddex * ξ + ddee) 0 := hde
  have hsum := hasDerivAt_add_fun (hasDerivAt_add_fun hp1' hp2) hp3
  simpa [add_assoc] using hsum
end Diplom
namespace Diplom
noncomputable def layerOpGen (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => Q k z' t) z) ξ
    - k1A0 A phi Q x0 ξ t * deriv (fun z => Q k z t) ξ
    - k1dAu A phi Q x0 ξ t * k1Uxi0 Q ξ t * Q k ξ t
noncomputable def k2Aderiv2 (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (V2 : ℝ) (ξ t : ℝ) : ℝ :=
  (dduuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0 * k1V1 phi ubar Q x0 ξ t
      + dduxFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0 * ξ
      + ddueFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0) * k1V1 phi ubar Q x0 ξ t
    + k1dAu A phi Q x0 ξ t * V2
    + (ddxuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0 * k1V1 phi ubar Q x0 ξ t
      + ddxxFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0 * ξ
      + ddxeFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0) * ξ
    + (ddeuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0 * k1V1 phi ubar Q x0 ξ t
      + ddexFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0 * ξ
      + ddeeFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
noncomputable def k2Fderiv (f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  duFun f t (k1V0 phi Q x0 ξ t) (x0 t) 0 * k1V1 phi ubar Q x0 ξ t
    + dxFun f t (k1V0 phi Q x0 ξ t) (x0 t) 0 * ξ
    + deFun f t (k1V0 phi Q x0 ξ t) (x0 t) 0
noncomputable def k2G2eps (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (V2reg X2reg Y2reg W0 : ℝ) (ξ t : ℝ) : ℝ :=
  (2 * deriv (fun z => deriv (fun z' => Q 2 z' t) z) ξ + X2reg)
    - (k2Aderiv2 A phi ubar Q x0 (2 * Q 2 ξ t + V2reg) ξ t * k1Uxi0 Q ξ t
      + 2 * k1Aderiv A phi ubar Q x0 ξ t * k1Uxi1 phi Q x0 ξ t
      + k1A0 A phi Q x0 ξ t * (2 * deriv (fun z => Q 2 z t) ξ + Y2reg))
    + 2 * deriv x0 t * k1Uxi1 phi Q x0 ξ t
    - 2 * W0
    - 2 * k2Fderiv f phi ubar Q x0 ξ t
noncomputable def k2Known (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (V2reg X2reg Y2reg W0 : ℝ) (ξ t : ℝ) : ℝ :=
  X2reg
    - (k2Aderiv2 A phi ubar Q x0 V2reg ξ t * k1Uxi0 Q ξ t
      + 2 * k1Aderiv A phi ubar Q x0 ξ t * k1Uxi1 phi Q x0 ξ t
      + k1A0 A phi Q x0 ξ t * Y2reg)
    + 2 * deriv x0 t * k1Uxi1 phi Q x0 ξ t
    - 2 * W0
    - 2 * k2Fderiv f phi ubar Q x0 ξ t
noncomputable def k2QhDef (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (V2reg X2reg Y2reg W0 : ℝ) (ξ t : ℝ) : ℝ :=
  -(k2Known A f phi ubar Q x0 V2reg X2reg Y2reg W0 ξ t) / 2
theorem k2G2eps_eq (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (V2reg X2reg Y2reg W0 : ℝ) (ξ t : ℝ) :
    k2G2eps A f phi ubar Q x0 V2reg X2reg Y2reg W0 ξ t
      = 2 * layerOpGen A phi Q 2 x0 ξ t
        + k2Known A f phi ubar Q x0 V2reg X2reg Y2reg W0 ξ t := by
  unfold k2G2eps k2Known k2Aderiv2 layerOpGen k1V0 k1A0 k1dAu k1Uxi0 k1Uxi1
    k1Aderiv k1V1 k1V1reg k1Phix k2Fderiv duFun dxFun deFun
    dduuFun dduxFun ddueFun ddxuFun ddxxFun ddxeFun ddeuFun ddexFun ddeeFun
  ring
theorem k2_cancel (A f : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (V2reg X2reg Y2reg W0 : ℝ) (ξ t : ℝ)
    (h : layerOpGen A phi Q 2 x0 ξ t
      = k2QhDef A f phi ubar Q x0 V2reg X2reg Y2reg W0 ξ t) :
    k2G2eps A f phi ubar Q x0 V2reg X2reg Y2reg W0 ξ t = 0 := by
  rw [k2G2eps_eq]
  unfold k2QhDef at h
  linarith
end Diplom
namespace Diplom
structure IsPaperNthApproxEq9 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  V2regM : ℝ → ℝ → ℝ

  X2regM : ℝ → ℝ → ℝ

  Y2regM : ℝ → ℝ → ℝ

  W0M : ℝ → ℝ → ℝ

  V2regP : ℝ → ℝ → ℝ

  X2regP : ℝ → ℝ → ℝ

  Y2regP : ℝ → ℝ → ℝ

  W0P : ℝ → ℝ → ℝ

  hQ2m : ∀ ξ t,
    layerOpGen Aminus phiM QM 2 x0 ξ t
      = k2QhDef Aminus fminus phiM ubarM QM x0
          (V2regM ξ t) (X2regM ξ t) (Y2regM ξ t) (W0M ξ t) ξ t

  hQ2p : ∀ ξ t,
    layerOpGen Aplus phiP QP 2 x0 ξ t
      = k2QhDef Aplus fplus phiP ubarP QP x0
          (V2regP ξ t) (X2regP ξ t) (Y2regP ξ t) (W0P ξ t) ξ t

  hG2eps2m : ∀ ξ t,
    iteratedDeriv 2 (fun ε => G2 Aminus fminus ubarM QM n x0 ξ t ε) 0
      = k2G2eps Aminus fminus phiM ubarM QM x0
          (V2regM ξ t) (X2regM ξ t) (Y2regM ξ t) (W0M ξ t) ξ t

  hG2eps2p : ∀ ξ t,
    iteratedDeriv 2 (fun ε => G2 Aplus fplus ubarP QP n x0 ξ t ε) 0
      = k2G2eps Aplus fplus phiP ubarP QP x0
          (V2regP ξ t) (X2regP ξ t) (Y2regP ξ t) (W0P ξ t) ξ t
theorem k2_hcancel_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq9 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aminus fminus h.ubarM h.QM n x0 ξ t ε) 0 = 0 := by
  rw [h.hG2eps2m ξ t]
  exact k2_cancel Aminus fminus h.phiM h.ubarM h.QM x0
    (h.V2regM ξ t) (h.X2regM ξ t) (h.Y2regM ξ t) (h.W0M ξ t) ξ t (h.hQ2m ξ t)
theorem k2_hcancel_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq9 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aplus fplus h.ubarP h.QP n x0 ξ t ε) 0 = 0 := by
  rw [h.hG2eps2p ξ t]
  exact k2_cancel Aplus fplus h.phiP h.ubarP h.QP x0
    (h.V2regP ξ t) (h.X2regP ξ t) (h.Y2regP ξ t) (h.W0P ξ t) ξ t (h.hQ2p ξ t)
end Diplom
namespace Diplom
theorem iteratedDeriv_two_sum {ι : Type*} (s : Finset ι) (T : ι → ℝ → ℝ) (x : ℝ)
    (h1 : ∀ i ∈ s, ∀ y, DifferentiableAt ℝ (T i) y)
    (h2 : ∀ i ∈ s, ∀ y, DifferentiableAt ℝ (deriv (T i)) y) :
    iteratedDeriv 2 (fun ε => ∑ i ∈ s, T i ε) x = ∑ i ∈ s, iteratedDeriv 2 (T i) x := by
  have hderiv : deriv (fun ε => ∑ i ∈ s, T i ε) =ᶠ[𝓝 x]
      (fun ε => ∑ i ∈ s, deriv (T i) ε) :=
    Filter.Eventually.of_forall fun ε => deriv_fun_sum (fun i hi => h1 i hi ε)
  have h2' : iteratedDeriv 2 (fun ε => ∑ i ∈ s, T i ε) x
      = deriv (fun ε => ∑ i ∈ s, deriv (T i) ε) x := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
    exact hderiv.deriv_eq
  rw [h2']
  have hderiv2 : deriv (fun ε => ∑ i ∈ s, deriv (T i) ε) x
      = ∑ i ∈ s, deriv (deriv (T i)) x :=
    deriv_fun_sum (fun i hi => h2 i hi x)
  rw [hderiv2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
end Diplom
namespace Diplom
theorem iteratedDeriv_two_ubar_shift (ubar : ℕ → ℝ → ℝ → ℝ) (k : ℕ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (h1 : ∀ y, DifferentiableAt ℝ (fun x => ubar k x t) y)
    (h2 : ∀ y, DifferentiableAt ℝ (fun x => deriv (fun y' => ubar k y' t) x) y) :
    iteratedDeriv 2 (fun s => ubar k (x0 t + s * ξ) t) 0
      = ξ ^ 2 * deriv (fun x => deriv (fun y => ubar k y t) x) (x0 t) := by
  have hlin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x0 t + s * ξ) ξ s := fun s => by
    have h := (hasDerivAt_id s).mul_const ξ
    simpa [mul_comm] using h.const_add (x0 t)
  have hderiv : deriv (fun s => ubar k (x0 t + s * ξ) t) =ᶠ[𝓝 0]
      (fun s => ξ * deriv (fun x => ubar k x t) (x0 t + s * ξ)) :=
    Filter.Eventually.of_forall fun s => by
      have h := ((h1 (x0 t + s * ξ)).hasDerivAt).comp s (hlin s)
      simpa [mul_comm, Function.comp_def] using h.deriv
  have hsec : HasDerivAt (fun s => ξ * deriv (fun x => ubar k x t) (x0 t + s * ξ))
      (ξ * (ξ * deriv (fun x => deriv (fun y => ubar k y t) x) (x0 t))) 0 := by
    have hg0 : HasDerivAt (fun x => deriv (fun y => ubar k y t) x)
        (deriv (fun x => deriv (fun y => ubar k y t) x) (x0 t)) (x0 t) :=
      (h2 (x0 t)).hasDerivAt
    have hpt : (fun s : ℝ => x0 t + s * ξ) 0 = x0 t := by simp
    have hg0' : HasDerivAt (fun x => deriv (fun y => ubar k y t) x)
        (deriv (fun x => deriv (fun y => ubar k y t) x) (x0 t))
        ((fun s : ℝ => x0 t + s * ξ) 0) := by
      simpa [hpt] using hg0
    have hcomp := hg0'.comp 0 (hlin 0)
    have hg : HasDerivAt (fun s => deriv (fun x => ubar k x t) (x0 t + s * ξ))
        (deriv (fun x => deriv (fun y => ubar k y t) x) (x0 t) * ξ) 0 := by
      simpa [Function.comp_def] using hcomp
    simpa [mul_comm, mul_left_comm, mul_assoc] using hg.const_mul ξ
  have hmain : iteratedDeriv 2 (fun s => ubar k (x0 t + s * ξ) t) 0
      = deriv (fun s => ξ * deriv (fun x => ubar k x t) (x0 t + s * ξ)) 0 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
    exact hderiv.deriv_eq
  rw [hmain, hsec.deriv]
  ring
end Diplom
namespace Diplom
theorem deriv_ubar_shift_zero (ubar : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) (h1 : DifferentiableAt ℝ (fun x => ubar k x t) (x0 t)) :
    deriv (fun ε => ubar k (x0 t + ε * ξ) t) 0
      = ξ * deriv (fun x => ubar k x t) (x0 t) := by
  have hlin : HasDerivAt (fun ε : ℝ => x0 t + ε * ξ) ξ 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const ξ
    simpa [mul_comm] using h.const_add (x0 t)
  have hpt : (fun ε : ℝ => x0 t + ε * ξ) 0 = x0 t := by simp
  have h1' : HasDerivAt (fun x => ubar k x t) (deriv (fun x => ubar k x t) (x0 t))
      ((fun ε : ℝ => x0 t + ε * ξ) 0) := by
    simpa [hpt] using h1.hasDerivAt
  have h := h1'.comp 0 hlin
  simpa [Function.comp_def, mul_comm] using h.deriv
theorem iteratedDeriv_two_ubar_shift_add_const (ubar : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t c : ℝ)
    (h1 : ∀ y, DifferentiableAt ℝ (fun x => ubar 0 x t) y)
    (h2 : ∀ y, DifferentiableAt ℝ (fun x => deriv (fun y' => ubar 0 y' t) x) y) :
    iteratedDeriv 2 (fun ε => ubar 0 (x0 t + ε * ξ) t + c) 0
      = ξ ^ 2 * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t) := by
  rw [show (fun ε => ubar 0 (x0 t + ε * ξ) t + c)
      = (fun ε => c + (fun ε' => ubar 0 (x0 t + ε' * ξ) t) ε) by
    funext ε
    ring]
  rw [iteratedDeriv_const_add (by norm_num : (0 : ℕ) < 2)]
  exact iteratedDeriv_two_ubar_shift ubar 0 x0 ξ t h1 h2
end Diplom
namespace Diplom
theorem iteratedDeriv_two_mul_id (g : ℝ → ℝ)
    (h1 : ∀ y, DifferentiableAt ℝ g y)
    (h2 : ∀ y, DifferentiableAt ℝ (deriv g) y) :
    iteratedDeriv 2 (fun ε => ε * g ε) 0 = 2 * deriv g 0 := by
  have hderiv : deriv (fun ε => ε * g ε) =ᶠ[𝓝 0]
      (fun ε => g ε + ε * deriv g ε) := by
    have hfun : (fun ε : ℝ => ε * g ε) = (id : ℝ → ℝ) * g := rfl
    refine Filter.Eventually.of_forall fun ε => ?_
    rw [hfun, deriv_mul differentiableAt_id (h1 ε), deriv_id]
    simp
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hderiv.deriv_eq]
  have hd : deriv (fun ε => g ε + ε * deriv g ε) 0 = deriv g 0 + deriv g 0 := by
    rw [show (fun ε => g ε + ε * deriv g ε) = g + ((id : ℝ → ℝ) * deriv g) from rfl]
    rw [deriv_add (h1 0) (differentiableAt_id.mul (h2 0))]
    congr 1
    rw [deriv_mul differentiableAt_id (h2 0), deriv_id]
    simp
  rw [hd]
  ring
end Diplom
namespace Diplom
theorem iteratedDeriv_two_mul_id_sq (g : ℝ → ℝ)
    (h1 : ∀ y, DifferentiableAt ℝ g y)
    (h2 : ∀ y, DifferentiableAt ℝ (deriv g) y) :
    iteratedDeriv 2 (fun ε => ε ^ 2 * g ε) 0 = 2 * g 0 := by
  have hderiv : deriv (fun ε => ε ^ 2 * g ε) =ᶠ[𝓝 0]
      (fun ε => 2 * ε * g ε + ε ^ 2 * deriv g ε) := by
    refine Filter.Eventually.of_forall fun ε => ?_
    have hfun : (fun ε : ℝ => ε ^ 2 * g ε) = ((id : ℝ → ℝ) ^ 2) * g := rfl
    rw [hfun, deriv_mul (differentiableAt_id.pow 2) (h1 ε)]
    have hp : deriv ((id : ℝ → ℝ) ^ 2) ε = 2 * ε := by
      norm_num
    rw [hp]
    simp [Pi.pow_apply]
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hderiv.deriv_eq]
  have d1 : deriv ((fun y : ℝ => 2 * id y) * g) 0 = 2 * g 0 := by
    rw [deriv_mul (differentiableAt_id.const_mul (2 : ℝ)) (h1 0)]
    have hp : deriv (fun y : ℝ => 2 * id y) 0 = 2 := by
      norm_num
    rw [hp]
    simp
  have d2 : deriv (((id : ℝ → ℝ) ^ 2) * deriv g) 0 = 0 := by
    rw [deriv_mul (differentiableAt_id.pow 2) (h2 0)]
    have hp : deriv ((id : ℝ → ℝ) ^ 2) 0 = 0 := by
      norm_num
    rw [hp]
    simp [Pi.pow_apply]
  have hd : deriv (fun ε => 2 * ε * g ε + ε ^ 2 * deriv g ε) 0 = 2 * g 0 := by
    rw [show (fun ε => 2 * ε * g ε + ε ^ 2 * deriv g ε)
        = ((fun y : ℝ => 2 * id y) * g) + (((id : ℝ → ℝ) ^ 2) * deriv g) by
      funext ε
      simp [Pi.pow_apply]]
    rw [deriv_add (((differentiableAt_id.const_mul (2 : ℝ))).mul (h1 0))
      ((differentiableAt_id.pow 2).mul (h2 0))]
    rw [d1, d2]
    ring
  rw [hd]
end Diplom
namespace Diplom
theorem V2_two (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ
        (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y)
    (h10 : ∀ y, DifferentiableAt ℝ (fun x => ubar 0 x t) y)
    (h20 : ∀ y, DifferentiableAt ℝ (fun x => deriv (fun y' => ubar 0 y' t) x) y)
    (h11 : DifferentiableAt ℝ (fun x => ubar 1 x t) (x0 t))
    (hg1 : ∀ y,
      DifferentiableAt ℝ (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) y)
    (hg1' : ∀ y,
      DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y)
    (hg2 : ∀ y,
      DifferentiableAt ℝ (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t) y)
    (hg2' : ∀ y,
      DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y) :
    iteratedDeriv 2 (fun ε => UintFun ubar Q 2 x0 ξ t ε) 0
      = ξ ^ 2 * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)
        + 2 * ξ * deriv (fun x => ubar 1 x t) (x0 t)
        + 2 * (ubar 2 (x0 t) t + Q 2 ξ t) := by
  have hUnfold : (fun ε => UintFun ubar Q 2 x0 ξ t ε)
      = fun ε => ∑ k ∈ Finset.range 3,
          ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t) := by
    funext ε
    simp [UintFun]
  rw [hUnfold]
  rw [iteratedDeriv_two_sum (s := Finset.range 3)
    (T := fun k ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) (x := 0) hT hT']
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : iteratedDeriv 2
      (fun ε => ε ^ 0 * (ubar 0 (x0 t + ε * ξ) t + Q 0 ξ t)) 0
      = ξ ^ 2 * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t) := by
    have hbase := iteratedDeriv_two_ubar_shift_add_const ubar x0 ξ t (Q 0 ξ t) h10 h20
    simpa [pow_zero, one_mul] using hbase
  have h1t : iteratedDeriv 2
      (fun ε => ε ^ 1 * (ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) 0
      = 2 * ξ * deriv (fun x => ubar 1 x t) (x0 t) := by
    have hderiv : deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) 0
        = ξ * deriv (fun x => ubar 1 x t) (x0 t) := by
      rw [show (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)
          = (fun ε => ubar 1 (x0 t + ε * ξ) t) + fun _ => Q 1 ξ t from rfl]
      have hpt : (fun ε : ℝ => x0 t + ε * ξ) 0 = x0 t := by simp
      have hlinD : DifferentiableAt ℝ (fun ε : ℝ => x0 t + ε * ξ) 0 :=
        (differentiableAt_const (x0 t)).add (differentiableAt_id.mul (differentiableAt_const ξ))
      have hdiff : DifferentiableAt ℝ (fun ε => ubar 1 (x0 t + ε * ξ) t) 0 := by
        have h := (show DifferentiableAt ℝ (fun x => ubar 1 x t)
            ((fun ε : ℝ => x0 t + ε * ξ) 0) from by simpa [hpt] using h11).comp 0 hlinD
        simpa [Function.comp_def] using h
      rw [deriv_add hdiff (differentiableAt_const _), deriv_const, add_zero]
      exact deriv_ubar_shift_zero ubar 1 x0 ξ t h11
    have hmul := iteratedDeriv_two_mul_id
      (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) hg1 hg1'
    have hconvert : (fun ε => ε ^ 1 * (ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t))
        = (fun ε => ε * (ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) := by
      funext ε
      rw [pow_one]
    rw [hconvert, hmul, hderiv]
    ring
  have h2t : iteratedDeriv 2
      (fun ε => ε ^ 2 * (ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) 0
      = 2 * (ubar 2 (x0 t) t + Q 2 ξ t) := by
    have h := iteratedDeriv_two_mul_id_sq
      (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t) hg2 hg2'
    simpa using h
  rw [h0, h1t, h2t]
  ring
end Diplom
namespace Diplom
theorem UintFun_zero_eps (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t s : ℝ) :
    UintFun ubar Q n x0 ξ t 0 = ubar 0 (x0 t) t + Q 0 ξ t := by
  unfold UintFun
  rw [Finset.sum_eq_single (0 : ℕ)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    simp at h
theorem W0_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ)
    (h1 : DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t)
    (h2 : DifferentiableAt ℝ (fun s => Q 0 ξ s) t) :
    Ut2 ubar Q n x0 ξ t 0
      = deriv (fun s => ubar 0 (x0 s) s) t + deriv (fun s => Q 0 ξ s) t := by
  unfold Ut2
  have hfun : (fun s => UintFun ubar Q n x0 ξ s 0)
      = fun s => ubar 0 (x0 s) s + Q 0 ξ s := by
    funext s
    exact UintFun_zero_eps ubar Q n x0 ξ s 0
  rw [hfun]
  rw [show (fun s => ubar 0 (x0 s) s + Q 0 ξ s)
      = (fun s => ubar 0 (x0 s) s) + (fun s => Q 0 ξ s) from rfl]
  rw [deriv_add h1 h2]
end Diplom
namespace Diplom
theorem iteratedDeriv_two_pow_mul_zero (g : ℝ → ℝ) {k : ℕ} (hk : 3 ≤ k)
    (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun ε : ℝ => ε ^ k * g ε) 0 = 0 := by
  have hp : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ k) 0 := by fun_prop
  have hfun : (fun ε : ℝ => ε ^ k * g ε) = (fun ε : ℝ => ε ^ k) * g := rfl
  rw [hfun, iteratedDeriv_mul hp hg]
  have h0 : iteratedDeriv 0 (fun ε : ℝ => ε ^ k) 0 = 0 := by
    simp [show k ≠ 0 by omega]
  have h1 : iteratedDeriv 1 (fun ε : ℝ => ε ^ k) 0 = 0 := by
    simp only [iteratedDeriv_pow]
    rw [zero_pow (show k - 1 ≠ 0 by omega)]
    ring
  have h2 : iteratedDeriv 2 (fun ε : ℝ => ε ^ k) 0 = 0 := by
    simp only [iteratedDeriv_pow]
    rw [zero_pow (show k - 2 ≠ 0 by omega)]
    ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h0, h1, h2]
  norm_num
end Diplom
namespace Diplom
theorem iteratedDeriv_two_sq_mul_add_const (f : ℝ → ℝ) (c : ℝ)
    (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * f ε + c) 0 = 2 * f 0 := by
  have hp : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 2) 0 := by fun_prop
  have hprod : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 2 * f ε) 0 := hp.mul hf
  have hc : ContDiffAt ℝ 2 (fun _ : ℝ => c) 0 := contDiffAt_const
  have hsq : iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * f ε) 0 = 2 * f 0 := by
    have hfun : (fun ε : ℝ => ε ^ 2 * f ε) = (fun ε : ℝ => ε ^ 2) * f := rfl
    rw [hfun, iteratedDeriv_mul hp hf]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  have hadd : iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * f ε + c) 0
      = iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * f ε) 0 + iteratedDeriv 2 (fun _ : ℝ => c) 0 := by
    rw [show (fun ε : ℝ => ε ^ 2 * f ε + c)
        = (fun ε : ℝ => ε ^ 2 * f ε) + (fun _ => c) from rfl]
    rw [iteratedDeriv_add hprod hc]
  rw [hadd, hsq, iteratedDeriv_const]
  norm_num
theorem iteratedDeriv_two_cube_mul_add_linear (f : ℝ → ℝ) (c : ℝ)
    (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun ε : ℝ => ε ^ 3 * f ε + ε * c) 0 = 0 := by
  have hcub : iteratedDeriv 2 (fun ε : ℝ => ε ^ 3 * f ε) 0 = 0 :=
    iteratedDeriv_two_pow_mul_zero f (k := 3) (by norm_num) hf
  have hlin : iteratedDeriv 2 (fun ε : ℝ => ε * c) 0 = 0 := by
    rw [iteratedDeriv_mul_const_field]
    simp [iteratedDeriv_fun_id_zero]
  have hp3 : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 3 * f ε) 0 := by
    exact (by fun_prop : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 3) 0).mul hf
  have hc2 : ContDiffAt ℝ 2 (fun ε : ℝ => ε * c) 0 := by
    exact (by fun_prop : ContDiffAt ℝ 2 (fun ε : ℝ => ε) 0).mul contDiffAt_const
  have hadd : iteratedDeriv 2 (fun ε : ℝ => ε ^ 3 * f ε + ε * c) 0
      = iteratedDeriv 2 (fun ε : ℝ => ε ^ 3 * f ε) 0
        + iteratedDeriv 2 (fun ε : ℝ => ε * c) 0 := by
    rw [show (fun ε : ℝ => ε ^ 3 * f ε + ε * c)
        = (fun ε : ℝ => ε ^ 3 * f ε) + (fun ε : ℝ => ε * c) from rfl]
    rw [iteratedDeriv_add hp3 hc2]
  rw [hadd, hcub, hlin]
  ring
end Diplom
namespace Diplom
theorem iteratedDeriv_two_sq_mul_sum (A : ℝ → ℝ) (c : ℝ)
    (hA : ContDiffAt ℝ 2 A 0) :
    iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * (ε ^ 2 * A ε + c)) 0 = 2 * c := by
  have hp4 : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 4 * A ε) 0 :=
    (by fun_prop : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 4) 0).mul hA
  have hp2 : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 2 * c) 0 :=
    (by fun_prop : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 2) 0).mul contDiffAt_const
  have hz : iteratedDeriv 2 (fun ε : ℝ => ε ^ 4 * A ε) 0 = 0 :=
    iteratedDeriv_two_pow_mul_zero A (k := 4) (by norm_num) hA
  have hc : iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * c) 0 = 2 * c := by
    have h := iteratedDeriv_mul_const_field (n := 2) (x := (0 : ℝ)) (f := fun ε : ℝ => ε ^ 2) c
    have hp : iteratedDeriv 2 (fun ε : ℝ => ε ^ 2) 0 = 2 := by
      rw [iteratedDeriv_pow]
      norm_num
    rw [hp] at h
    exact h
  have hadd : iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * (ε ^ 2 * A ε + c)) 0
      = iteratedDeriv 2 (fun ε : ℝ => ε ^ 4 * A ε) 0
        + iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * c) 0 := by
    rw [show (fun ε : ℝ => ε ^ 2 * (ε ^ 2 * A ε + c))
        = (fun ε : ℝ => ε ^ 4 * A ε) + (fun ε : ℝ => ε ^ 2 * c) by
      funext ε
      simp only [Pi.add_apply]
      ring]
    rw [iteratedDeriv_add hp4 hp2]
  rw [hadd, hz, hc]
  ring
end Diplom
namespace Diplom
theorem X2_two (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => ubar k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => Q k z'' t) z') y)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε =>
        ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
          (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (deriv (fun ε =>
        ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
          (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y)
    (hA0 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0)
    (hA1 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0)
    (hA2 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0) :
    iteratedDeriv 2 (fun ε => Uxixi ubar Q 2 x0 ξ t ε) 0
      = 2 * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)
        + 2 * deriv (fun z => deriv (fun z' => Q 2 z' t) z) ξ := by
  have hUnfold : (fun ε => Uxixi ubar Q 2 x0 ξ t ε)
      = fun ε => ∑ k ∈ Finset.range 3,
          ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
              (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) := by
    funext ε
    exact Uxixi_eq_sum ubar Q 2 x0 ξ t ε hd hdQ hd2 hdQ2
  rw [hUnfold]
  rw [iteratedDeriv_two_sum (s := Finset.range 3)
    (T := fun k ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) (x := 0) hT hT']
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : iteratedDeriv 2 (fun ε =>
      ε ^ 0 * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)
        + deriv (fun z => deriv (fun z' => Q 0 z' t) z) ξ)) 0
      = 2 * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t) := by
    have hbase := iteratedDeriv_two_sq_mul_add_const
      (fun ε => deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ))
      (deriv (fun z => deriv (fun z' => Q 0 z' t) z) ξ) hA0
    simpa [pow_zero, one_mul] using hbase
  have h1 : iteratedDeriv 2 (fun ε =>
      ε ^ 1 * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)
        + deriv (fun z => deriv (fun z' => Q 1 z' t) z) ξ)) 0 = 0 := by
    have hbase := iteratedDeriv_two_cube_mul_add_linear
      (fun ε => deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ))
      (deriv (fun z => deriv (fun z' => Q 1 z' t) z) ξ) hA1
    have hconv : (fun ε =>
        ε ^ 1 * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)
          + deriv (fun z => deriv (fun z' => Q 1 z' t) z) ξ))
        = (fun ε => ε ^ 3 * deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)
          + ε * deriv (fun z => deriv (fun z' => Q 1 z' t) z) ξ) := by
      funext ε
      ring
    rw [hconv]
    exact hbase
  have h2 : iteratedDeriv 2 (fun ε =>
      ε ^ 2 * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)
        + deriv (fun z => deriv (fun z' => Q 2 z' t) z) ξ)) 0
      = 2 * deriv (fun z => deriv (fun z' => Q 2 z' t) z) ξ :=
    iteratedDeriv_two_sq_mul_sum
      (fun ε => deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ))
      (deriv (fun z => deriv (fun z' => Q 2 z' t) z) ξ) hA2
  rw [h0, h1, h2]
  ring
end Diplom
namespace Diplom
theorem iteratedDeriv_two_id_mul_add_const (f : ℝ → ℝ) (c : ℝ)
    (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun ε : ℝ => ε * f ε + c) 0 = 2 * deriv f 0 := by
  have hid : ContDiffAt ℝ 2 (id : ℝ → ℝ) 0 := by fun_prop
  have hprod : ContDiffAt ℝ 2 (fun ε : ℝ => ε * f ε) 0 := hid.mul hf
  have hc : ContDiffAt ℝ 2 (fun _ : ℝ => c) 0 := contDiffAt_const
  have hmul : iteratedDeriv 2 (fun ε : ℝ => ε * f ε) 0 = 2 * deriv f 0 := by
    have hfun : (fun ε : ℝ => ε * f ε) = (id : ℝ → ℝ) * f := rfl
    rw [hfun, iteratedDeriv_mul hid hf]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_id]
    norm_num
  have hadd : iteratedDeriv 2 (fun ε : ℝ => ε * f ε + c) 0
      = iteratedDeriv 2 (fun ε : ℝ => ε * f ε) 0 + iteratedDeriv 2 (fun _ : ℝ => c) 0 := by
    rw [show (fun ε : ℝ => ε * f ε + c)
        = (fun ε : ℝ => ε * f ε) + (fun _ => c) from rfl]
    rw [iteratedDeriv_add hprod hc]
  rw [hadd, hmul, iteratedDeriv_const]
  norm_num
theorem iteratedDeriv_two_cube_mul_add_sq (f : ℝ → ℝ) (c : ℝ)
    (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun ε : ℝ => ε ^ 3 * f ε + ε ^ 2 * c) 0 = 2 * c := by
  have hz : iteratedDeriv 2 (fun ε : ℝ => ε ^ 3 * f ε) 0 = 0 :=
    iteratedDeriv_two_pow_mul_zero f (k := 3) (by norm_num) hf
  have hc : iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * c) 0 = 2 * c := by
    have h := iteratedDeriv_mul_const_field (n := 2) (x := (0 : ℝ)) (f := fun ε : ℝ => ε ^ 2) c
    have hp : iteratedDeriv 2 (fun ε : ℝ => ε ^ 2) 0 = 2 := by
      rw [iteratedDeriv_pow]
      norm_num
    rw [hp] at h
    exact h
  have hp3 : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 3 * f ε) 0 :=
    (by fun_prop : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 3) 0).mul hf
  have hp2 : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 2 * c) 0 :=
    (by fun_prop : ContDiffAt ℝ 2 (fun ε : ℝ => ε ^ 2) 0).mul contDiffAt_const
  have hadd : iteratedDeriv 2 (fun ε : ℝ => ε ^ 3 * f ε + ε ^ 2 * c) 0
      = iteratedDeriv 2 (fun ε : ℝ => ε ^ 3 * f ε) 0
        + iteratedDeriv 2 (fun ε : ℝ => ε ^ 2 * c) 0 := by
    rw [show (fun ε : ℝ => ε ^ 3 * f ε + ε ^ 2 * c)
        = (fun ε : ℝ => ε ^ 3 * f ε) + (fun ε : ℝ => ε ^ 2 * c) from rfl]
    rw [iteratedDeriv_add hp3 hp2]
  rw [hadd, hz, hc]
  ring
theorem Y2_two (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε =>
        ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (deriv (fun ε =>
        ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ))) y)
    (hA0 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0)
    (hA1 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0)
    (hA2 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0)
    (hd2' : DifferentiableAt ℝ (fun x => deriv (fun y => ubar 0 y t) x) (x0 t))
    (hdA1 : DifferentiableAt ℝ (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0)
    (hg1 : ∀ y, DifferentiableAt ℝ (fun ε =>
      ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) y)
    (hg1' : ∀ y, DifferentiableAt ℝ (deriv (fun ε =>
      ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y) :
    iteratedDeriv 2 (fun ε => Uxi ubar Q 2 x0 ξ t ε) 0
      = 2 * (ξ * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t))
        + 2 * deriv (fun x => ubar 1 x t) (x0 t)
        + 2 * deriv (fun z => Q 2 z t) ξ := by
  have hUnfold : (fun ε => Uxi ubar Q 2 x0 ξ t ε)
      = fun ε => ∑ k ∈ Finset.range 3,
          ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
            + deriv (fun z => Q k z t) ξ) := by
    funext ε
    exact Uxi_eq_sum ubar Q 2 x0 ξ t ε hd hdQ
  rw [hUnfold]
  rw [iteratedDeriv_two_sum (s := Finset.range 3)
    (T := fun k ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
      + deriv (fun z => Q k z t) ξ)) (x := 0) hT hT']
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : iteratedDeriv 2 (fun ε =>
      ε ^ 0 * (ε * deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)
        + deriv (fun z => Q 0 z t) ξ)) 0
      = 2 * (ξ * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)) := by
    have hbase := iteratedDeriv_two_id_mul_add_const
      (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ))
      (deriv (fun z => Q 0 z t) ξ) hA0
    have hd0 : deriv (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0
        = ξ * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t) :=
      deriv_ubar_shift_zero (ubar := fun k x t => deriv (fun y => ubar k y t) x)
        (k := 0) (x0 := x0) (ξ := ξ) (t := t) hd2'
    simpa [pow_zero, one_mul, hd0] using hbase
  have h1 : iteratedDeriv 2 (fun ε =>
      ε ^ 1 * (ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)
        + deriv (fun z => Q 1 z t) ξ)) 0
      = 2 * deriv (fun x => ubar 1 x t) (x0 t) := by
    have hm := iteratedDeriv_two_mul_id
      (fun ε => ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) hg1 hg1'
    have hderiv : deriv (fun ε =>
        ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) 0
        = deriv (fun x => ubar 1 x t) (x0 t) := by
      rw [show (fun ε => ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)
          + deriv (fun z => Q 1 z t) ξ)
          = (id : ℝ → ℝ) * (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ))
            + (fun _ => deriv (fun z => Q 1 z t) ξ) from rfl]
      rw [deriv_add (differentiableAt_id.mul hdA1) (differentiableAt_const _)]
      rw [deriv_const, add_zero]
      rw [deriv_mul differentiableAt_id hdA1, deriv_id]
      simp
    have hconv : (fun ε =>
        ε ^ 1 * (ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)
          + deriv (fun z => Q 1 z t) ξ))
        = (fun ε => ε * (ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)
          + deriv (fun z => Q 1 z t) ξ)) := by
      funext ε
      ring
    rw [hconv, hm, hderiv]
  have h2 : iteratedDeriv 2 (fun ε =>
      ε ^ 2 * (ε * deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)
        + deriv (fun z => Q 2 z t) ξ)) 0
      = 2 * deriv (fun z => Q 2 z t) ξ := by
    have hbase := iteratedDeriv_two_cube_mul_add_sq
      (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ))
      (deriv (fun z => Q 2 z t) ξ) hA2
    have hconv : (fun ε =>
        ε ^ 2 * (ε * deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)
          + deriv (fun z => Q 2 z t) ξ))
        = (fun ε => ε ^ 3 * deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)
          + ε ^ 2 * deriv (fun z => Q 2 z t) ξ) := by
      funext ε
      ring
    rw [hconv]
    exact hbase
  rw [h0, h1, h2]
  ring
end Diplom
namespace Diplom
theorem iteratedDeriv_one_eq_of_hasDerivAt {g : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt g d 0) : iteratedDeriv 1 g 0 = d := by
  rw [iteratedDeriv_one, h.deriv]
theorem iteratedDeriv_two_eq_of_eventuallyEq_deriv {g g' : ℝ → ℝ} {d : ℝ}
    (hgg : g' =ᶠ[𝓝 (0:ℝ)] deriv g) (h : HasDerivAt g' d 0) :
    iteratedDeriv 2 g 0 = d := by
  rw [show (2:ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [← hgg.deriv_eq]
  exact h.deriv
theorem hasDerivAt_deriv_of_iteratedDeriv_two {g : ℝ → ℝ} {d : ℝ}
    (hd : DifferentiableAt ℝ (deriv g) 0) (h : iteratedDeriv 2 g 0 = d) :
    HasDerivAt (deriv g) d 0 := by
  have h1 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hasDerivAt_deriv_iff.mpr hd
  have h2 : deriv (deriv g) 0 = d := by
    rw [← h, show (2:ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rwa [h2] at h1
theorem iteratedDeriv_two_mul {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun s => f s * g s) 0
      = iteratedDeriv 2 f 0 * g 0 + 2 * iteratedDeriv 1 f 0 * iteratedDeriv 1 g 0
        + f 0 * iteratedDeriv 2 g 0 := by
  have hfun : (fun s : ℝ => f s * g s) = f * g := rfl
  rw [hfun, iteratedDeriv_mul hf hg]
  simp only [Finset.sum_range_succ, Nat.choose_self, Nat.choose_one_right,
    Nat.choose_zero_right, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero, tsub_self]
  norm_num
  ring
theorem iteratedDeriv_two_five_term (F1 F2 F3 F4 F5 : ℝ → ℝ)
    (h1 : ContDiffAt ℝ 2 F1 0) (h2 : ContDiffAt ℝ 2 F2 0) (h3 : ContDiffAt ℝ 2 F3 0)
    (h4 : ContDiffAt ℝ 2 F4 0) (h5 : ContDiffAt ℝ 2 F5 0) :
    iteratedDeriv 2 (F1 - F2 + F3 - F4 - F5) 0
      = iteratedDeriv 2 F1 0 - iteratedDeriv 2 F2 0 + iteratedDeriv 2 F3 0
        - iteratedDeriv 2 F4 0 - iteratedDeriv 2 F5 0 := by
  have h12 : ContDiffAt ℝ 2 (F1 - F2) 0 := h1.sub h2
  have h123 : ContDiffAt ℝ 2 (F1 - F2 + F3) 0 := h12.add h3
  have h1234 : ContDiffAt ℝ 2 (F1 - F2 + F3 - F4) 0 := h123.sub h4
  rw [iteratedDeriv_sub h1234 h5, iteratedDeriv_sub h123 h4,
    iteratedDeriv_add h12 h3, iteratedDeriv_sub h1 h2]
theorem iteratedDeriv_one_linear (c : ℝ) :
    iteratedDeriv 1 (fun s : ℝ => s * c) 0 = c := by
  rw [iteratedDeriv_one]
  simp
theorem iteratedDeriv_two_linear (c : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => s * c) 0 = 0 := by
  have hder : deriv (fun s : ℝ => s * c) = fun _ => c := by
    funext x
    simp
  rw [show (2:ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one, hder]
  simp
theorem iteratedDeriv_one_sq :
    iteratedDeriv 1 (fun s : ℝ => s ^ (2:ℕ)) 0 = 0 := by
  rw [iteratedDeriv_fun_pow_zero]
  norm_num
theorem iteratedDeriv_two_sq :
    iteratedDeriv 2 (fun s : ℝ => s ^ (2:ℕ)) 0 = 2 := by
  rw [iteratedDeriv_fun_pow_zero]
  norm_num
theorem iteratedDeriv_one_self :
    iteratedDeriv 1 (fun s : ℝ => s) 0 = 1 := by
  rw [iteratedDeriv_one]
  simp
theorem iteratedDeriv_two_self :
    iteratedDeriv 2 (fun s : ℝ => s) 0 = 0 := by
  have hder : deriv (fun s : ℝ => s) = fun _ => 1 := by
    funext x
    simp
  rw [show (2:ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one, hder]
  simp
end Diplom
namespace Diplom
theorem iteratedDeriv_one_Acurve (A : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t d : ℝ)
    (hA : HasDerivAt (fun s => A (U s) (x0 t + s * ξ) t s) d 0) :
    iteratedDeriv 1 (fun s => A (U s) (x0 t + s * ξ) t s) 0 = d :=
  iteratedDeriv_one_eq_of_hasDerivAt hA
theorem iteratedDeriv_two_Acurve (A : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) (U0 u1 u2 : ℝ)
    (dduu ddux ddue ddxu ddxx ddxe ddeu ddex ddee : ℝ)
    (hU0 : U 0 = U0)
    (hU : HasDerivAt U u1 0)
    (hU2 : HasDerivAt (deriv U) u2 0)
    (hUdiff : ∀ s, DifferentiableAt ℝ U s)
    (hFall : ∀ s, HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      (k1ACLM (duFun A t (U s) (x0 t + s * ξ) s) (dxFun A t (U s) (x0 t + s * ξ) s)
        (deFun A t (U s) (x0 t + s * ξ) s)) (U s, x0 t + s * ξ, s))
    (hFdu : HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun A t q.1 q.2.1 q.2.2)
      (k1ACLM dduu ddux ddue) (U0, x0 t, 0))
    (hFdx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun A t q.1 q.2.1 q.2.2)
      (k1ACLM ddxu ddxx ddxe) (U0, x0 t, 0))
    (hFde : HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun A t q.1 q.2.1 q.2.2)
      (k1ACLM ddeu ddex ddee) (U0, x0 t, 0)) :
    iteratedDeriv 2 (fun s => A (U s) (x0 t + s * ξ) t s) 0
      = ((dduu * u1 + ddux * ξ + ddue) * u1
        + duFun A t U0 (x0 t) 0 * u2
        + (ddxu * u1 + ddxx * ξ + ddxe) * ξ
        + (ddeu * u1 + ddex * ξ + ddee)) := by
  have hgg : (fun s => duFun A t (U s) (x0 t + s * ξ) s * deriv U s
        + dxFun A t (U s) (x0 t + s * ξ) s * ξ
        + deFun A t (U s) (x0 t + s * ξ) s)
      =ᶠ[𝓝 (0:ℝ)] deriv (fun s => A (U s) (x0 t + s * ξ) t s) := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hd : HasDerivAt (fun s => A (U s) (x0 t + s * ξ) t s)
        (duFun A t (U s) (x0 t + s * ξ) s * deriv U s
          + dxFun A t (U s) (x0 t + s * ξ) s * ξ
          + deFun A t (U s) (x0 t + s * ξ) s) s :=
      Acurve_hasDerivAt_at A U x0 ξ t s (U s) (deriv U s)
        (duFun A t (U s) (x0 t + s * ξ) s) (dxFun A t (U s) (x0 t + s * ξ) s)
        (deFun A t (U s) (x0 t + s * ξ) s) rfl
        (hasDerivAt_deriv_iff.mpr (hUdiff s)) (hFall s)
    exact hd.deriv.symm
  have hderiv : HasDerivAt (fun s => duFun A t (U s) (x0 t + s * ξ) s * deriv U s
        + dxFun A t (U s) (x0 t + s * ξ) s * ξ
        + deFun A t (U s) (x0 t + s * ξ) s)
      ((dduu * u1 + ddux * ξ + ddue) * u1
        + duFun A t U0 (x0 t) 0 * u2
        + (ddxu * u1 + ddxx * ξ + ddxe) * ξ
        + (ddeu * u1 + ddex * ξ + ddee)) 0 :=
    Acurve_hasDerivAt2 A U x0 ξ t U0 u1 u2 dduu ddux ddue ddxu ddxx ddxe ddeu ddex ddee
      hU0 hU hU2 hFdu hFdx hFde
  exact iteratedDeriv_two_eq_of_eventuallyEq_deriv hgg hderiv
theorem iteratedDeriv_two_Acurve_eq_k2Aderiv2
    (A : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (x0 : ℝ → ℝ)
    (ξ t V2 : ℝ)
    (hphi : ∀ x t, ubar 0 x t = phi x t)
    (hU1 : HasDerivAt (fun s => UintFun ubar Q n x0 ξ t s) (k1V1 phi ubar Q x0 ξ t) 0)
    (hU2 : HasDerivAt (deriv (fun s => UintFun ubar Q n x0 ξ t s)) V2 0)
    (hUdiff : ∀ s, DifferentiableAt ℝ (fun s => UintFun ubar Q n x0 ξ t s) s)
    (hFall : ∀ s, HasFDerivAt (fun q : ℝ × ℝ × ℝ => A q.1 q.2.1 t q.2.2)
      (k1ACLM (duFun A t (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) s)
        (dxFun A t (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) s)
        (deFun A t (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) s))
      (UintFun ubar Q n x0 ξ t s, x0 t + s * ξ, s))
    (hFdu : HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun A t q.1 q.2.1 q.2.2)
      (k1ACLM (dduuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
        (dduxFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
        (ddueFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0))
    (hFdx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun A t q.1 q.2.1 q.2.2)
      (k1ACLM (ddxuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
        (ddxxFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
        (ddxeFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0))
    (hFde : HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun A t q.1 q.2.1 q.2.2)
      (k1ACLM (ddeuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
        (ddexFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
        (ddeeFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)) :
    iteratedDeriv 2 (fun s => A (UintFun ubar Q n x0 ξ t s) (x0 t + s * ξ) t s) 0
      = k2Aderiv2 A phi ubar Q x0 V2 ξ t := by
  have hU0 : UintFun ubar Q n x0 ξ t 0 = k1V0 phi Q x0 ξ t := by
    rw [UintFun_zero]
    unfold k1V0
    rw [hphi (x0 t) t]
  have h := iteratedDeriv_two_Acurve A (fun s => UintFun ubar Q n x0 ξ t s) x0 ξ t
    (k1V0 phi Q x0 ξ t) (k1V1 phi ubar Q x0 ξ t) V2
    (dduuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    (dduxFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    (ddueFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    (ddxuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    (ddxxFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    (ddxeFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    (ddeuFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    (ddexFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    (ddeeFun A t (k1V0 phi Q x0 ξ t) (x0 t) 0)
    hU0 hU1 hU2 hUdiff hFall hFdu hFdx hFde
  rw [h]
  unfold k2Aderiv2 k1dAu duFun
  ring
end Diplom
namespace Diplom
theorem iteratedDeriv_two_mul_pi {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (f * g) 0
      = iteratedDeriv 2 f 0 * g 0 + 2 * iteratedDeriv 1 f 0 * iteratedDeriv 1 g 0
        + f 0 * iteratedDeriv 2 g 0 := by
  exact iteratedDeriv_two_mul hf hg
theorem k2_G2eps2_of_derivs (A f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (phi : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (n : ℕ) (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hphi : ∀ x t, ubar 0 x t = phi x t)
    (hdQ0 : ∀ y, DifferentiableAt ℝ (fun z => Q 0 z t) y)
    (V2reg X2reg Y2reg W0 : ℝ)
    (hV2 : iteratedDeriv 2 (fun ε => UintFun ubar Q n x0 ξ t ε) 0
      = 2 * Q 2 ξ t + V2reg)
    (hX2 : iteratedDeriv 2 (fun ε => Uxixi ubar Q n x0 ξ t ε) 0
      = 2 * deriv (fun z => deriv (fun z' => Q 2 z' t) z) ξ + X2reg)
    (hY2 : iteratedDeriv 2 (fun ε => Uxi ubar Q n x0 ξ t ε) 0
      = 2 * deriv (fun z => Q 2 z t) ξ + Y2reg)
    (hW0 : Ut2 ubar Q n x0 ξ t 0 = W0)
    (hUxi1 : HasDerivAt (fun ε => Uxi ubar Q n x0 ξ t ε) (k1Uxi1 phi Q x0 ξ t) 0)
    (hA : HasDerivAt (fun ε => A (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k1Aderiv A phi ubar Q x0 ξ t) 0)
    (hA2 : iteratedDeriv 2 (fun ε => A (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0
      = k2Aderiv2 A phi ubar Q x0 (2 * Q 2 ξ t + V2reg) ξ t)
    (hf : HasDerivAt (fun ε => f (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv f phi ubar Q x0 ξ t) 0)
    (hCa : ContDiffAt ℝ 2
      (fun ε => A (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0)
    (hCu : ContDiffAt ℝ 2 (fun ε => Uxi ubar Q n x0 ξ t ε) 0)
    (hCx : ContDiffAt ℝ 2 (fun ε => Uxixi ubar Q n x0 ξ t ε) 0)
    (hCt : ContDiffAt ℝ 2 (fun ε => Ut2 ubar Q n x0 ξ t ε) 0)
    (hCf : ContDiffAt ℝ 2
      (fun ε => f (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0) :
    iteratedDeriv 2 (fun ε => G2 A f ubar Q n x0 ξ t ε) 0
      = k2G2eps A f phi ubar Q x0 V2reg X2reg Y2reg W0 ξ t := by

  let Uc : ℝ → ℝ := fun ε => Uxi ubar Q n x0 ξ t ε
  let Ac : ℝ → ℝ := fun ε => A (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε
  let Uxc : ℝ → ℝ := fun ε => Uxixi ubar Q n x0 ξ t ε
  let Tc : ℝ → ℝ := fun ε => Ut2 ubar Q n x0 ξ t ε
  let Fc : ℝ → ℝ := fun ε => f (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε

  have hGfun : (fun ε => G2 A f ubar Q n x0 ξ t ε)
      = Uxc - (Ac * Uc) + ((fun s : ℝ => s * deriv x0 t) * Uc)
        - ((fun s : ℝ => s ^ (2:ℕ)) * Tc) - ((fun s : ℝ => s) * Fc) := by
    funext ε
    unfold G2
    rfl

  have hUc0 : Uxi ubar Q n x0 ξ t 0 = k1Uxi0 Q ξ t := by
    rw [Uxi_zero ubar Q n x0 ξ t hdQ0]
    unfold k1Uxi0
    rfl
  have hV0 : UintFun ubar Q n x0 ξ t 0 = k1V0 phi Q x0 ξ t := by
    rw [UintFun_zero]
    unfold k1V0
    rw [hphi (x0 t) t]
  have hAc0 : A (UintFun ubar Q n x0 ξ t 0) (x0 t + 0 * ξ) t 0
      = k1A0 A phi Q x0 ξ t := by
    rw [hV0]
    unfold k1A0
    simp
  have hA1v : iteratedDeriv 1 (fun ε => A (UintFun ubar Q n x0 ξ t ε)
      (x0 t + ε * ξ) t ε) 0 = k1Aderiv A phi ubar Q x0 ξ t :=
    iteratedDeriv_one_eq_of_hasDerivAt hA
  have hUxi1v : iteratedDeriv 1 (fun ε => Uxi ubar Q n x0 ξ t ε) 0
      = k1Uxi1 phi Q x0 ξ t :=
    iteratedDeriv_one_eq_of_hasDerivAt hUxi1
  have hfv : iteratedDeriv 1 (fun ε => f (UintFun ubar Q n x0 ξ t ε)
      (x0 t + ε * ξ) t ε) 0 = k2Fderiv f phi ubar Q x0 ξ t :=
    iteratedDeriv_one_eq_of_hasDerivAt hf

  have hlin : ContDiffAt ℝ 2 (fun s : ℝ => s * deriv x0 t) 0 := by fun_prop
  have hsq : ContDiffAt ℝ 2 (fun s : ℝ => s ^ (2:ℕ)) 0 := by fun_prop
  have hself : ContDiffAt ℝ 2 (fun s : ℝ => s) 0 := by fun_prop

  rw [hGfun]
  rw [iteratedDeriv_two_five_term Uxc (Ac * Uc) ((fun s : ℝ => s * deriv x0 t) * Uc)
    ((fun s : ℝ => s ^ (2:ℕ)) * Tc) ((fun s : ℝ => s) * Fc)
    hCx (hCa.mul hCu) (hlin.mul hCu) (hsq.mul hCt) (hself.mul hCf)]
  rw [iteratedDeriv_two_mul_pi hCa hCu, iteratedDeriv_two_mul_pi hlin hCu,
    iteratedDeriv_two_mul_pi hsq hCt, iteratedDeriv_two_mul_pi hself hCf]
  rw [hX2, hY2, hA2, hA1v, hUxi1v, hfv, hW0, hUc0, hAc0]
  rw [iteratedDeriv_two_linear, iteratedDeriv_one_linear, iteratedDeriv_one_sq,
    iteratedDeriv_two_sq, iteratedDeriv_one_self, iteratedDeriv_two_self]
  unfold k2G2eps
  ring
end Diplom
namespace Diplom
structure IsPaperNthApproxEq10 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    extends IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U where

  V2regM : ℝ → ℝ → ℝ

  X2regM : ℝ → ℝ → ℝ

  Y2regM : ℝ → ℝ → ℝ

  W0M : ℝ → ℝ → ℝ

  V2regP : ℝ → ℝ → ℝ

  X2regP : ℝ → ℝ → ℝ

  Y2regP : ℝ → ℝ → ℝ

  W0P : ℝ → ℝ → ℝ

  hQdM : ∀ t y, DifferentiableAt ℝ (fun z => QM 0 z t) y

  hQdP : ∀ t y, DifferentiableAt ℝ (fun z => QP 0 z t) y

  hV2m : ∀ ξ t,
    iteratedDeriv 2 (fun ε => UintFun ubarM QM n x0 ξ t ε) 0
      = 2 * QM 2 ξ t + V2regM ξ t

  hX2m : ∀ ξ t,
    iteratedDeriv 2 (fun ε => Uxixi ubarM QM n x0 ξ t ε) 0
      = 2 * deriv (fun z => deriv (fun z' => QM 2 z' t) z) ξ + X2regM ξ t

  hY2m : ∀ ξ t,
    iteratedDeriv 2 (fun ε => Uxi ubarM QM n x0 ξ t ε) 0
      = 2 * deriv (fun z => QM 2 z t) ξ + Y2regM ξ t

  hW0m : ∀ ξ t, Ut2 ubarM QM n x0 ξ t 0 = W0M ξ t

  hUxi1m : ∀ ξ t,
    HasDerivAt (fun ε => Uxi ubarM QM n x0 ξ t ε) (k1Uxi1 phiM QM x0 ξ t) 0

  hAm : ∀ ξ t,
    HasDerivAt (fun ε => Aminus (UintFun ubarM QM n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k1Aderiv Aminus phiM ubarM QM x0 ξ t) 0

  hA2m : ∀ ξ t,
    iteratedDeriv 2 (fun ε => Aminus (UintFun ubarM QM n x0 ξ t ε)
      (x0 t + ε * ξ) t ε) 0
      = k2Aderiv2 Aminus phiM ubarM QM x0 (2 * QM 2 ξ t + V2regM ξ t) ξ t

  hfm : ∀ ξ t,
    HasDerivAt (fun ε => fminus (UintFun ubarM QM n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv fminus phiM ubarM QM x0 ξ t) 0

  hCam : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => Aminus (UintFun ubarM QM n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hCum : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxi ubarM QM n x0 ξ t ε) 0

  hCxm : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxixi ubarM QM n x0 ξ t ε) 0

  hCtm : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Ut2 ubarM QM n x0 ξ t ε) 0

  hCfm : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => fminus (UintFun ubarM QM n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hV2p : ∀ ξ t,
    iteratedDeriv 2 (fun ε => UintFun ubarP QP n x0 ξ t ε) 0
      = 2 * QP 2 ξ t + V2regP ξ t

  hX2p : ∀ ξ t,
    iteratedDeriv 2 (fun ε => Uxixi ubarP QP n x0 ξ t ε) 0
      = 2 * deriv (fun z => deriv (fun z' => QP 2 z' t) z) ξ + X2regP ξ t

  hY2p : ∀ ξ t,
    iteratedDeriv 2 (fun ε => Uxi ubarP QP n x0 ξ t ε) 0
      = 2 * deriv (fun z => QP 2 z t) ξ + Y2regP ξ t

  hW0p : ∀ ξ t, Ut2 ubarP QP n x0 ξ t 0 = W0P ξ t

  hUxi1p : ∀ ξ t,
    HasDerivAt (fun ε => Uxi ubarP QP n x0 ξ t ε) (k1Uxi1 phiP QP x0 ξ t) 0

  hAp : ∀ ξ t,
    HasDerivAt (fun ε => Aplus (UintFun ubarP QP n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k1Aderiv Aplus phiP ubarP QP x0 ξ t) 0

  hA2p : ∀ ξ t,
    iteratedDeriv 2 (fun ε => Aplus (UintFun ubarP QP n x0 ξ t ε)
      (x0 t + ε * ξ) t ε) 0
      = k2Aderiv2 Aplus phiP ubarP QP x0 (2 * QP 2 ξ t + V2regP ξ t) ξ t

  hfp : ∀ ξ t,
    HasDerivAt (fun ε => fplus (UintFun ubarP QP n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv fplus phiP ubarP QP x0 ξ t) 0

  hCap : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => Aplus (UintFun ubarP QP n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hCup : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxi ubarP QP n x0 ξ t ε) 0

  hCxp : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxixi ubarP QP n x0 ξ t ε) 0

  hCtp : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Ut2 ubarP QP n x0 ξ t ε) 0

  hCfp : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => fplus (UintFun ubarP QP n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hQ2m : ∀ ξ t,
    layerOpGen Aminus phiM QM 2 x0 ξ t
      = k2QhDef Aminus fminus phiM ubarM QM x0
          (V2regM ξ t) (X2regM ξ t) (Y2regM ξ t) (W0M ξ t) ξ t

  hQ2p : ∀ ξ t,
    layerOpGen Aplus phiP QP 2 x0 ξ t
      = k2QhDef Aplus fplus phiP ubarP QP x0
          (V2regP ξ t) (X2regP ξ t) (Y2regP ξ t) (W0P ξ t) ξ t
theorem hG2eps2m_of_eq10 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aminus fminus h.ubarM h.QM n x0 ξ t ε) 0
      = k2G2eps Aminus fminus h.phiM h.ubarM h.QM x0
          (h.V2regM ξ t) (h.X2regM ξ t) (h.Y2regM ξ t) (h.W0M ξ t) ξ t :=
  k2_G2eps2_of_derivs Aminus fminus h.phiM h.ubarM h.QM n x0 ξ t h.ubar0M
    (h.hQdM t) (h.V2regM ξ t) (h.X2regM ξ t) (h.Y2regM ξ t) (h.W0M ξ t)
    (h.hV2m ξ t) (h.hX2m ξ t) (h.hY2m ξ t) (h.hW0m ξ t)
    (h.hUxi1m ξ t) (h.hAm ξ t) (h.hA2m ξ t) (h.hfm ξ t)
    (h.hCam ξ t) (h.hCum ξ t) (h.hCxm ξ t) (h.hCtm ξ t) (h.hCfm ξ t)
theorem hG2eps2p_of_eq10 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aplus fplus h.ubarP h.QP n x0 ξ t ε) 0
      = k2G2eps Aplus fplus h.phiP h.ubarP h.QP x0
          (h.V2regP ξ t) (h.X2regP ξ t) (h.Y2regP ξ t) (h.W0P ξ t) ξ t :=
  k2_G2eps2_of_derivs Aplus fplus h.phiP h.ubarP h.QP n x0 ξ t h.ubar0P
    (h.hQdP t) (h.V2regP ξ t) (h.X2regP ξ t) (h.Y2regP ξ t) (h.W0P ξ t)
    (h.hV2p ξ t) (h.hX2p ξ t) (h.hY2p ξ t) (h.hW0p ξ t)
    (h.hUxi1p ξ t) (h.hAp ξ t) (h.hA2p ξ t) (h.hfp ξ t)
    (h.hCap ξ t) (h.hCup ξ t) (h.hCxp ξ t) (h.hCtp ξ t) (h.hCfp ξ t)
theorem k2_hcancel10_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aminus fminus h.ubarM h.QM n x0 ξ t ε) 0 = 0 := by
  rw [hG2eps2m_of_eq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h ξ t]
  exact k2_cancel Aminus fminus h.phiM h.ubarM h.QM x0
    (h.V2regM ξ t) (h.X2regM ξ t) (h.Y2regM ξ t) (h.W0M ξ t) ξ t (h.hQ2m ξ t)
theorem k2_hcancel10_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aplus fplus h.ubarP h.QP n x0 ξ t ε) 0 = 0 := by
  rw [hG2eps2p_of_eq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h ξ t]
  exact k2_cancel Aplus fplus h.phiP h.ubarP h.QP x0
    (h.V2regP ξ t) (h.X2regP ξ t) (h.Y2regP ξ t) (h.W0P ξ t) ξ t (h.hQ2p ξ t)
def eq9_of_eq10 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U) :
    IsPaperNthApproxEq9 Aminus Aplus fminus fplus x0 uMinus uPlus T n U :=
  { h.toIsPaperNthApproxEq7 with
    V2regM := h.V2regM
    X2regM := h.X2regM
    Y2regM := h.Y2regM
    W0M := h.W0M
    V2regP := h.V2regP
    X2regP := h.X2regP
    Y2regP := h.Y2regP
    W0P := h.W0P
    hQ2m := h.hQ2m
    hQ2p := h.hQ2p
    hG2eps2m := fun ξ t => hG2eps2m_of_eq10 Aminus Aplus fminus fplus x0 uMinus uPlus
      T n U hn h ξ t
    hG2eps2p := fun ξ t => hG2eps2p_of_eq10 Aminus Aplus fminus fplus x0 uMinus uPlus
      T n U hn h ξ t }
end Diplom
namespace Diplom
noncomputable def k2V2reg (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) : ℝ :=
  ξ ^ 2 * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)
    + 2 * ξ * deriv (fun x => ubar 1 x t) (x0 t) + 2 * ubar 2 (x0 t) t
noncomputable def k2X2reg (ubar : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  2 * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)
noncomputable def k2Y2reg (ubar : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  2 * (ξ * deriv (fun x => deriv (fun y => ubar 0 y t) x) (x0 t))
    + 2 * deriv (fun x => ubar 1 x t) (x0 t)
noncomputable def k2W0 (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ)
    (ξ t : ℝ) : ℝ :=
  deriv (fun s => ubar 0 (x0 s) s) t + deriv (fun s => Q 0 ξ s) t
theorem hV2_two_smooth (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ
        (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y)
    (h10 : ∀ y, DifferentiableAt ℝ (fun x => ubar 0 x t) y)
    (h20 : ∀ y, DifferentiableAt ℝ (fun x => deriv (fun y' => ubar 0 y' t) x) y)
    (h11 : DifferentiableAt ℝ (fun x => ubar 1 x t) (x0 t))
    (hg1 : ∀ y,
      DifferentiableAt ℝ (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) y)
    (hg1' : ∀ y,
      DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y)
    (hg2 : ∀ y,
      DifferentiableAt ℝ (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t) y)
    (hg2' : ∀ y,
      DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y) :
    iteratedDeriv 2 (fun ε => UintFun ubar Q 2 x0 ξ t ε) 0
      = 2 * Q 2 ξ t + k2V2reg ubar Q x0 ξ t := by
  rw [V2_two ubar Q x0 ξ t hT hT' h10 h20 h11 hg1 hg1' hg2 hg2']
  unfold k2V2reg
  ring
theorem hX2_two_smooth (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => ubar k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => Q k z'' t) z') y)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε =>
        ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
          (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (deriv (fun ε =>
        ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
          (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y)
    (hA0 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0)
    (hA1 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0)
    (hA2 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0) :
    iteratedDeriv 2 (fun ε => Uxixi ubar Q 2 x0 ξ t ε) 0
      = 2 * deriv (fun z => deriv (fun z' => Q 2 z' t) z) ξ + k2X2reg ubar x0 ξ t := by
  rw [X2_two ubar Q x0 ξ t hd hdQ hd2 hdQ2 hT hT' hA0 hA1 hA2]
  unfold k2X2reg
  ring
theorem hY2_two_smooth (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε =>
        ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (deriv (fun ε =>
        ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ))) y)
    (hA0 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0)
    (hA1 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0)
    (hA2 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0)
    (hd2' : DifferentiableAt ℝ (fun x => deriv (fun y => ubar 0 y t) x) (x0 t))
    (hdA1 : DifferentiableAt ℝ (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0)
    (hg1 : ∀ y, DifferentiableAt ℝ (fun ε =>
      ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) y)
    (hg1' : ∀ y, DifferentiableAt ℝ (deriv (fun ε =>
      ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y) :
    iteratedDeriv 2 (fun ε => Uxi ubar Q 2 x0 ξ t ε) 0
      = 2 * deriv (fun z => Q 2 z t) ξ + k2Y2reg ubar x0 ξ t := by
  rw [Y2_two ubar Q x0 ξ t hd hdQ hT hT' hA0 hA1 hA2 hd2' hdA1 hg1 hg1']
  unfold k2Y2reg
  ring
theorem hW0_two_smooth (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (h1 : DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t)
    (h2 : DifferentiableAt ℝ (fun s => Q 0 ξ s) t) :
    Ut2 ubar Q 2 x0 ξ t 0 = k2W0 ubar Q x0 ξ t :=
  W0_zero ubar Q 2 x0 ξ t h1 h2
end Diplom
namespace Diplom
theorem differentiableAt_UintFun (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (n : ℕ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y) :
    ∀ s, DifferentiableAt ℝ (fun s => UintFun ubar Q n x0 ξ t s) s := by
  intro s
  unfold UintFun
  refine DifferentiableAt.fun_sum (fun k _ => ?_)
  have hlin : DifferentiableAt ℝ (fun s : ℝ => x0 t + s * ξ) s := by fun_prop
  have hu1 : DifferentiableAt ℝ ((fun z => ubar k z t) ∘ (fun s : ℝ => x0 t + s * ξ)) s :=
    (hd k (x0 t + s * ξ)).comp (f := fun s : ℝ => x0 t + s * ξ) s hlin
  have hu : DifferentiableAt ℝ (fun s : ℝ => ubar k (x0 t + s * ξ) t) s := hu1
  have hq : DifferentiableAt ℝ (fun _ : ℝ => Q k ξ t) s := differentiableAt_const _
  exact (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s ^ k) s).mul (hu.add hq)
theorem hFall_of_eq7_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    ∀ s, HasFDerivAt (fun q : ℝ × ℝ × ℝ => Aminus q.1 q.2.1 t q.2.2)
      (k1ACLM (duFun Aminus t (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) s)
        (dxFun Aminus t (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) s)
        (deFun Aminus t (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) s))
      (UintFun h.ubarM h.QM n x0 ξ t s, x0 t + s * ξ, s) := by
  intro s
  have hF := hasFDerivAt_ternary Aminus t (UintFun h.ubarM h.QM n x0 ξ t s) (x0 t + s * ξ) s
    (fun u x e => h.hduM u x e t) (fun u x e => h.hdxM u x e t) (fun u x e => h.hdeM u x e t)
    (h.hcuM t) (h.hcxM t) (h.hceM t) (h.hcf2M t)
  simpa [k1ACLM, duFun, dxFun, deFun] using hF
theorem hFall_of_eq7_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (ξ t : ℝ) :
    ∀ s, HasFDerivAt (fun q : ℝ × ℝ × ℝ => Aplus q.1 q.2.1 t q.2.2)
      (k1ACLM (duFun Aplus t (UintFun h.ubarP h.QP n x0 ξ t s) (x0 t + s * ξ) s)
        (dxFun Aplus t (UintFun h.ubarP h.QP n x0 ξ t s) (x0 t + s * ξ) s)
        (deFun Aplus t (UintFun h.ubarP h.QP n x0 ξ t s) (x0 t + s * ξ) s))
      (UintFun h.ubarP h.QP n x0 ξ t s, x0 t + s * ξ, s) := by
  intro s
  have hF := hasFDerivAt_ternary Aplus t (UintFun h.ubarP h.QP n x0 ξ t s) (x0 t + s * ξ) s
    (fun u x e => h.hduP u x e t) (fun u x e => h.hdxP u x e t) (fun u x e => h.hdeP u x e t)
    (h.hcuP t) (h.hcxP t) (h.hceP t) (h.hcf2P t)
  simpa [k1ACLM, duFun, dxFun, deFun] using hF
end Diplom
namespace Diplom
structure K2SmoothMinus (Aminus fminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) where

  hphi : ∀ x t, ubar 0 x t = phi x t

  hd : ∀ t k y, DifferentiableAt ℝ (fun z => ubar k z t) y

  hd2 : ∀ t k y, DifferentiableAt ℝ (fun y' => deriv (fun y'' => ubar k y'' t) y') y

  hdQ : ∀ t k y, DifferentiableAt ℝ (fun z => Q k z t) y

  hdQ2 : ∀ t k y, DifferentiableAt ℝ (fun z' => deriv (fun z'' => Q k z'' t) z') y

  hTv2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y

  hTv2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hg1 : ∀ ξ t y,
    DifferentiableAt ℝ (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) y

  hg1' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y

  hg2 : ∀ ξ t y,
    DifferentiableAt ℝ (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t) y

  hg2' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y

  hTx2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y

  hTx2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hAx0 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0

  hAx1 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0

  hAx2 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0

  hTy2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ)) y

  hTy2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ))) y

  hAy0 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0

  hAy1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hAy2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0

  hd2' : ∀ t, DifferentiableAt ℝ (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)

  hdA1 : ∀ ξ t, DifferentiableAt ℝ
    (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hgy1 : ∀ ξ t y, DifferentiableAt ℝ (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) y

  hgy1' : ∀ ξ t y, DifferentiableAt ℝ (deriv (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y

  hW1 : ∀ t, DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t

  hW2 : ∀ ξ t, DifferentiableAt ℝ (fun s => Q 0 ξ s) t

  hAc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => Aminus (UintFun ubar Q 2 x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hUc1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxi ubar Q 2 x0 ξ t ε) 0

  hUc2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxixi ubar Q 2 x0 ξ t ε) 0

  hUt2c : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Ut2 ubar Q 2 x0 ξ t ε) 0

  hFc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => fminus (UintFun ubar Q 2 x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hfCurve : ∀ ξ t,
    HasDerivAt (fun ε => fminus (UintFun ubar Q 2 x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv fminus phi ubar Q x0 ξ t) 0

  hUd2 : ∀ ξ t, DifferentiableAt ℝ (deriv (fun s => UintFun ubar Q 2 x0 ξ t s)) 0

  hFdu : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (dduuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (dduxFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddueFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFdx : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddxuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxxFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxeFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFde : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddeuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddexFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddeeFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hQ2 : ∀ ξ t,
    layerOpGen Aminus phi Q 2 x0 ξ t
      = k2QhDef Aminus fminus phi ubar Q x0
          (k2V2reg ubar Q x0 ξ t) (k2X2reg ubar x0 ξ t)
          (k2Y2reg ubar x0 ξ t) (k2W0 ubar Q x0 ξ t) ξ t
end Diplom
namespace Diplom
structure K2SmoothPlus (Aplus fplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) where

  hphi : ∀ x t, ubar 0 x t = phi x t

  hd : ∀ t k y, DifferentiableAt ℝ (fun z => ubar k z t) y

  hd2 : ∀ t k y, DifferentiableAt ℝ (fun y' => deriv (fun y'' => ubar k y'' t) y') y

  hdQ : ∀ t k y, DifferentiableAt ℝ (fun z => Q k z t) y

  hdQ2 : ∀ t k y, DifferentiableAt ℝ (fun z' => deriv (fun z'' => Q k z'' t) z') y

  hTv2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y

  hTv2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hg1 : ∀ ξ t y,
    DifferentiableAt ℝ (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) y

  hg1' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y

  hg2 : ∀ ξ t y,
    DifferentiableAt ℝ (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t) y

  hg2' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y

  hTx2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y

  hTx2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hAx0 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0

  hAx1 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0

  hAx2 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0

  hTy2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ)) y

  hTy2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ))) y

  hAy0 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0

  hAy1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hAy2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0

  hd2' : ∀ t, DifferentiableAt ℝ (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)

  hdA1 : ∀ ξ t, DifferentiableAt ℝ
    (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hgy1 : ∀ ξ t y, DifferentiableAt ℝ (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) y

  hgy1' : ∀ ξ t y, DifferentiableAt ℝ (deriv (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y

  hW1 : ∀ t, DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t

  hW2 : ∀ ξ t, DifferentiableAt ℝ (fun s => Q 0 ξ s) t

  hAc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => Aplus (UintFun ubar Q 2 x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hUc1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxi ubar Q 2 x0 ξ t ε) 0

  hUc2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxixi ubar Q 2 x0 ξ t ε) 0

  hUt2c : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Ut2 ubar Q 2 x0 ξ t ε) 0

  hFc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => fplus (UintFun ubar Q 2 x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hfCurve : ∀ ξ t,
    HasDerivAt (fun ε => fplus (UintFun ubar Q 2 x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv fplus phi ubar Q x0 ξ t) 0

  hUd2 : ∀ ξ t, DifferentiableAt ℝ (deriv (fun s => UintFun ubar Q 2 x0 ξ t s)) 0

  hFdu : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (dduuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (dduxFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddueFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFdx : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddxuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxxFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxeFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFde : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddeuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddexFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddeeFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hQ2 : ∀ ξ t,
    layerOpGen Aplus phi Q 2 x0 ξ t
      = k2QhDef Aplus fplus phi ubar Q x0
          (k2V2reg ubar Q x0 ξ t) (k2X2reg ubar x0 ξ t)
          (k2Y2reg ubar x0 ξ t) (k2W0 ubar Q x0 ξ t) ξ t
end Diplom
namespace Diplom
noncomputable def eq10_of_smooth_2 (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hsM : K2SmoothMinus Aminus fminus h.phiM h.ubarM h.QM x0)
    (hsP : K2SmoothPlus Aplus fplus h.phiP h.ubarP h.QP x0) :
    IsPaperNthApproxEq10 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U := by
  have hV2M : ∀ ξ t, iteratedDeriv 2 (fun ε => UintFun h.ubarM h.QM 2 x0 ξ t ε) 0
      = 2 * h.QM 2 ξ t + k2V2reg h.ubarM h.QM x0 ξ t := by
    intro ξ t
    exact hV2_two_smooth h.ubarM h.QM x0 ξ t (hsM.hTv2 ξ t) (hsM.hTv2' ξ t)
      (hsM.hd t 0) (hsM.hd2 t 0) (hsM.hd t 1 (x0 t)) (hsM.hg1 ξ t) (hsM.hg1' ξ t)
      (hsM.hg2 ξ t) (hsM.hg2' ξ t)
  have hV2P : ∀ ξ t, iteratedDeriv 2 (fun ε => UintFun h.ubarP h.QP 2 x0 ξ t ε) 0
      = 2 * h.QP 2 ξ t + k2V2reg h.ubarP h.QP x0 ξ t := by
    intro ξ t
    exact hV2_two_smooth h.ubarP h.QP x0 ξ t (hsP.hTv2 ξ t) (hsP.hTv2' ξ t)
      (hsP.hd t 0) (hsP.hd2 t 0) (hsP.hd t 1 (x0 t)) (hsP.hg1 ξ t) (hsP.hg1' ξ t)
      (hsP.hg2 ξ t) (hsP.hg2' ξ t)
  exact
    { toIsPaperNthApproxEq7 := h
      V2regM := k2V2reg h.ubarM h.QM x0
      X2regM := k2X2reg h.ubarM x0
      Y2regM := k2Y2reg h.ubarM x0
      W0M := k2W0 h.ubarM h.QM x0
      V2regP := k2V2reg h.ubarP h.QP x0
      X2regP := k2X2reg h.ubarP x0
      Y2regP := k2Y2reg h.ubarP x0
      W0P := k2W0 h.ubarP h.QP x0
      hQdM := fun t y => hsM.hdQ t 0 y
      hQdP := fun t y => hsP.hdQ t 0 y
      hV2m := fun ξ t => hV2M ξ t
      hX2m := fun ξ t => hX2_two_smooth h.ubarM h.QM x0 ξ t (hsM.hd t) (hsM.hdQ t)
        (hsM.hd2 t) (hsM.hdQ2 t) (hsM.hTx2 ξ t) (hsM.hTx2' ξ t)
        (hsM.hAx0 ξ t) (hsM.hAx1 ξ t) (hsM.hAx2 ξ t)
      hY2m := fun ξ t => hY2_two_smooth h.ubarM h.QM x0 ξ t (hsM.hd t) (hsM.hdQ t)
        (hsM.hTy2 ξ t) (hsM.hTy2' ξ t) (hsM.hAy0 ξ t) (hsM.hAy1 ξ t) (hsM.hAy2 ξ t)
        (hsM.hd2' t) (hsM.hdA1 ξ t) (hsM.hgy1 ξ t) (hsM.hgy1' ξ t)
      hW0m := fun ξ t => hW0_two_smooth h.ubarM h.QM x0 ξ t (hsM.hW1 t) (hsM.hW2 ξ t)
      hUxi1m := fun ξ t => HasDerivAt_Uxi_zero h.ubarM h.QM 2 x0 h.phiM ξ t
        (by norm_num) hsM.hphi (hsM.hd t) (hsM.hdQ t) (hsM.hd2 t)
      hAm := fun ξ t => hA_minus_of_eq6 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U
        (by norm_num)
        (eq6_of_eq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U h) ξ t
        (hsM.hd t) (hsM.hdQ t)
      hA2m := fun ξ t => iteratedDeriv_two_Acurve_eq_k2Aderiv2 Aminus h.phiM h.ubarM h.QM
        2 x0 ξ t (2 * h.QM 2 ξ t + k2V2reg h.ubarM h.QM x0 ξ t) hsM.hphi
        (HasDerivAt_UintFun_zero h.ubarM h.QM 2 x0 h.phiM ξ t (by norm_num) hsM.hphi
          (hsM.hd t) (hsM.hdQ t))
        (hasDerivAt_deriv_of_iteratedDeriv_two (hsM.hUd2 ξ t) (hV2M ξ t))
        (differentiableAt_UintFun h.ubarM h.QM 2 x0 ξ t (hsM.hd t))
        (hFall_of_eq7_minus Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U h ξ t)
        (hsM.hFdu ξ t) (hsM.hFdx ξ t) (hsM.hFde ξ t)
      hfm := fun ξ t => hsM.hfCurve ξ t
      hCam := fun ξ t => hsM.hAc ξ t
      hCum := fun ξ t => hsM.hUc1 ξ t
      hCxm := fun ξ t => hsM.hUc2 ξ t
      hCtm := fun ξ t => hsM.hUt2c ξ t
      hCfm := fun ξ t => hsM.hFc ξ t
      hV2p := fun ξ t => hV2P ξ t
      hX2p := fun ξ t => hX2_two_smooth h.ubarP h.QP x0 ξ t (hsP.hd t) (hsP.hdQ t)
        (hsP.hd2 t) (hsP.hdQ2 t) (hsP.hTx2 ξ t) (hsP.hTx2' ξ t)
        (hsP.hAx0 ξ t) (hsP.hAx1 ξ t) (hsP.hAx2 ξ t)
      hY2p := fun ξ t => hY2_two_smooth h.ubarP h.QP x0 ξ t (hsP.hd t) (hsP.hdQ t)
        (hsP.hTy2 ξ t) (hsP.hTy2' ξ t) (hsP.hAy0 ξ t) (hsP.hAy1 ξ t) (hsP.hAy2 ξ t)
        (hsP.hd2' t) (hsP.hdA1 ξ t) (hsP.hgy1 ξ t) (hsP.hgy1' ξ t)
      hW0p := fun ξ t => hW0_two_smooth h.ubarP h.QP x0 ξ t (hsP.hW1 t) (hsP.hW2 ξ t)
      hUxi1p := fun ξ t => HasDerivAt_Uxi_zero h.ubarP h.QP 2 x0 h.phiP ξ t
        (by norm_num) hsP.hphi (hsP.hd t) (hsP.hdQ t) (hsP.hd2 t)
      hAp := fun ξ t => hA_plus_of_eq6 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U
        (by norm_num)
        (eq6_of_eq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U h) ξ t
        (hsP.hd t) (hsP.hdQ t)
      hA2p := fun ξ t => iteratedDeriv_two_Acurve_eq_k2Aderiv2 Aplus h.phiP h.ubarP h.QP
        2 x0 ξ t (2 * h.QP 2 ξ t + k2V2reg h.ubarP h.QP x0 ξ t) hsP.hphi
        (HasDerivAt_UintFun_zero h.ubarP h.QP 2 x0 h.phiP ξ t (by norm_num) hsP.hphi
          (hsP.hd t) (hsP.hdQ t))
        (hasDerivAt_deriv_of_iteratedDeriv_two (hsP.hUd2 ξ t) (hV2P ξ t))
        (differentiableAt_UintFun h.ubarP h.QP 2 x0 ξ t (hsP.hd t))
        (hFall_of_eq7_plus Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U h ξ t)
        (hsP.hFdu ξ t) (hsP.hFdx ξ t) (hsP.hFde ξ t)
      hfp := fun ξ t => hsP.hfCurve ξ t
      hCap := fun ξ t => hsP.hAc ξ t
      hCup := fun ξ t => hsP.hUc1 ξ t
      hCxp := fun ξ t => hsP.hUc2 ξ t
      hCtp := fun ξ t => hsP.hUt2c ξ t
      hCfp := fun ξ t => hsP.hFc ξ t
      hQ2m := fun ξ t => hsM.hQ2 ξ t
      hQ2p := fun ξ t => hsP.hQ2 ξ t }
theorem k2_hcancel11_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hsM : K2SmoothMinus Aminus fminus h.phiM h.ubarM h.QM x0)
    (hsP : K2SmoothPlus Aplus fplus h.phiP h.ubarP h.QP x0)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aminus fminus h.ubarM h.QM 2 x0 ξ t ε) 0 = 0 :=
  k2_hcancel10_minus Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U (by norm_num)
    (eq10_of_smooth_2 Aminus Aplus fminus fplus x0 uMinus uPlus T U h hsM hsP) ξ t
theorem k2_hcancel11_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hsM : K2SmoothMinus Aminus fminus h.phiM h.ubarM h.QM x0)
    (hsP : K2SmoothPlus Aplus fplus h.phiP h.ubarP h.QP x0)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aplus fplus h.ubarP h.QP 2 x0 ξ t ε) 0 = 0 :=
  k2_hcancel10_plus Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U (by norm_num)
    (eq10_of_smooth_2 Aminus Aplus fminus fplus x0 uMinus uPlus T U h hsM hsP) ξ t
end Diplom
namespace Diplom
theorem iteratedDeriv_two_sum_trunc (T : ℕ → ℝ → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (h1 : ∀ k, ∀ y, DifferentiableAt ℝ (T k) y)
    (h2 : ∀ k, ∀ y, DifferentiableAt ℝ (deriv (T k)) y)
    (h3 : ∀ k, 3 ≤ k → iteratedDeriv 2 (T k) 0 = 0) :
    iteratedDeriv 2 (fun ε => ∑ k ∈ Finset.range (n + 1), T k ε) 0
      = ∑ k ∈ Finset.range 3, iteratedDeriv 2 (T k) 0 := by
  rw [iteratedDeriv_two_sum (Finset.range (n + 1)) T 0 (fun k _ => h1 k) (fun k _ => h2 k)]
  have hsplit : ∑ k ∈ Finset.range (n + 1), iteratedDeriv 2 (T k) 0
      = ∑ k ∈ Finset.range 3, iteratedDeriv 2 (T k) 0
        + ∑ k ∈ Finset.range (n - 2), iteratedDeriv 2 (T (3 + k)) 0 := by
    have h := Finset.sum_range_add (fun k => iteratedDeriv 2 (T k) 0) 3 (n - 2)
    rw [show 3 + (n - 2) = n + 1 by omega] at h
    linarith
  rw [hsplit]
  have htail : ∑ k ∈ Finset.range (n - 2), iteratedDeriv 2 (T (3 + k)) 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    exact h3 (3 + k) (by omega)
  rw [htail, add_zero]
theorem iteratedDeriv_two_UintFun_eq (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (h1 : ∀ k, ∀ y, DifferentiableAt ℝ
      (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y)
    (h2 : ∀ k, ∀ y, DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y)
    (hcont : ∀ k, 3 ≤ k →
      ContDiffAt ℝ 2 (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) 0) :
    iteratedDeriv 2 (fun ε => UintFun ubar Q n x0 ξ t ε) 0
      = iteratedDeriv 2 (fun ε => UintFun ubar Q 2 x0 ξ t ε) 0 := by
  have hmain : ∀ m, 2 ≤ m →
      iteratedDeriv 2 (fun ε => UintFun ubar Q m x0 ξ t ε) 0
        = ∑ k ∈ Finset.range 3, iteratedDeriv 2
            (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) 0 := by
    intro m hm
    have hfun : (fun ε => UintFun ubar Q m x0 ξ t ε)
        = fun ε => ∑ k ∈ Finset.range (m + 1),
            ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t) := rfl
    rw [hfun, iteratedDeriv_two_sum_trunc
      (fun k ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) m hm h1 h2
      (fun k hk => iteratedDeriv_two_pow_mul_zero
        (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) hk (hcont k hk))]
  rw [hmain n hn, hmain 2 (by norm_num)]
theorem iteratedDeriv_two_Uxi_eq (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (h1 : ∀ k, ∀ y, DifferentiableAt ℝ
      (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ)) y)
    (h2 : ∀ k, ∀ y, DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ))) y)
    (hcont : ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
      ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ) + deriv (fun z => Q k z t) ξ) 0) :
    iteratedDeriv 2 (fun ε => Uxi ubar Q n x0 ξ t ε) 0
      = iteratedDeriv 2 (fun ε => Uxi ubar Q 2 x0 ξ t ε) 0 := by
  have hmain : ∀ m, 2 ≤ m →
      iteratedDeriv 2 (fun ε => Uxi ubar Q m x0 ξ t ε) 0
        = ∑ k ∈ Finset.range 3, iteratedDeriv 2
            (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
              + deriv (fun z => Q k z t) ξ)) 0 := by
    intro m hm
    have hfun : (fun ε => Uxi ubar Q m x0 ξ t ε)
        = fun ε => ∑ k ∈ Finset.range (m + 1),
            ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
              + deriv (fun z => Q k z t) ξ) := by
      funext ε
      exact Uxi_eq_sum ubar Q m x0 ξ t ε hd hdQ
    rw [hfun, iteratedDeriv_two_sum_trunc
      (fun k ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ)) m hm h1 h2
      (fun k hk => iteratedDeriv_two_pow_mul_zero
        (fun ε => ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ) hk (hcont k hk))]
  rw [hmain n hn, hmain 2 (by norm_num)]
theorem iteratedDeriv_two_Uxixi_eq (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => ubar k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => Q k z'' t) z') y)
    (h1 : ∀ k, ∀ y, DifferentiableAt ℝ
      (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y)
    (h2 : ∀ k, ∀ y, DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y)
    (hcont : ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
      ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
        + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) 0) :
    iteratedDeriv 2 (fun ε => Uxixi ubar Q n x0 ξ t ε) 0
      = iteratedDeriv 2 (fun ε => Uxixi ubar Q 2 x0 ξ t ε) 0 := by
  have hmain : ∀ m, 2 ≤ m →
      iteratedDeriv 2 (fun ε => Uxixi ubar Q m x0 ξ t ε) 0
        = ∑ k ∈ Finset.range 3, iteratedDeriv 2
            (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
              (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) 0 := by
    intro m hm
    have hfun : (fun ε => Uxixi ubar Q m x0 ξ t ε)
        = fun ε => ∑ k ∈ Finset.range (m + 1),
            ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
              (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) := by
      funext ε
      exact Uxixi_eq_sum ubar Q m x0 ξ t ε hd hdQ hd2 hdQ2
    rw [hfun, iteratedDeriv_two_sum_trunc
      (fun k ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) m hm h1 h2
      (fun k hk => iteratedDeriv_two_pow_mul_zero
        (fun ε => ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
          (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) hk (hcont k hk))]
  rw [hmain n hn, hmain 2 (by norm_num)]
end Diplom
namespace Diplom
theorem hV2_two_smooth_gen (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ
        (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y)
    (h10 : ∀ y, DifferentiableAt ℝ (fun x => ubar 0 x t) y)
    (h20 : ∀ y, DifferentiableAt ℝ (fun x => deriv (fun y' => ubar 0 y' t) x) y)
    (h11 : DifferentiableAt ℝ (fun x => ubar 1 x t) (x0 t))
    (hg1 : ∀ y,
      DifferentiableAt ℝ (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) y)
    (hg1' : ∀ y,
      DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y)
    (hg2 : ∀ y,
      DifferentiableAt ℝ (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t) y)
    (hg2' : ∀ y,
      DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y)
    (h1 : ∀ k, ∀ y, DifferentiableAt ℝ
      (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y)
    (h2 : ∀ k, ∀ y, DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y)
    (hcont : ∀ k, 3 ≤ k →
      ContDiffAt ℝ 2 (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) 0) :
    iteratedDeriv 2 (fun ε => UintFun ubar Q n x0 ξ t ε) 0
      = 2 * Q 2 ξ t + k2V2reg ubar Q x0 ξ t := by
  rw [iteratedDeriv_two_UintFun_eq ubar Q x0 ξ t hn h1 h2 hcont]
  exact hV2_two_smooth ubar Q x0 ξ t hT hT' h10 h20 h11 hg1 hg1' hg2 hg2'
theorem hX2_two_smooth_gen (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hd2 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => ubar k y'' t) y') y)
    (hdQ2 : ∀ k y, DifferentiableAt ℝ
      (fun z' => deriv (fun z'' => Q k z'' t) z') y)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε =>
        ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
          (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (deriv (fun ε =>
        ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
          (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y)
    (hA0 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0)
    (hA1 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0)
    (hA2 : ContDiffAt ℝ 2 (fun ε =>
      deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0)
    (h1 : ∀ k, ∀ y, DifferentiableAt ℝ
      (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y)
    (h2 : ∀ k, ∀ y, DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y)
    (hcont : ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
      ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
        + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) 0) :
    iteratedDeriv 2 (fun ε => Uxixi ubar Q n x0 ξ t ε) 0
      = 2 * deriv (fun z => deriv (fun z' => Q 2 z' t) z) ξ + k2X2reg ubar x0 ξ t := by
  rw [iteratedDeriv_two_Uxixi_eq ubar Q x0 ξ t hn hd hdQ hd2 hdQ2 h1 h2 hcont]
  exact hX2_two_smooth ubar Q x0 ξ t hd hdQ hd2 hdQ2 hT hT' hA0 hA1 hA2
theorem hY2_two_smooth_gen (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y)
    (hT : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (fun ε =>
        ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ)) y)
    (hT' : ∀ k ∈ Finset.range 3, ∀ y,
      DifferentiableAt ℝ (deriv (fun ε =>
        ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ))) y)
    (hA0 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0)
    (hA1 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0)
    (hA2 : ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0)
    (hd2' : DifferentiableAt ℝ (fun x => deriv (fun y => ubar 0 y t) x) (x0 t))
    (hdA1 : DifferentiableAt ℝ (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0)
    (hg1 : ∀ y, DifferentiableAt ℝ (fun ε =>
      ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) y)
    (hg1' : ∀ y, DifferentiableAt ℝ (deriv (fun ε =>
      ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y)
    (h1 : ∀ k, ∀ y, DifferentiableAt ℝ
      (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ)) y)
    (h2 : ∀ k, ∀ y, DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ))) y)
    (hcont : ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
      ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ) + deriv (fun z => Q k z t) ξ) 0) :
    iteratedDeriv 2 (fun ε => Uxi ubar Q n x0 ξ t ε) 0
      = 2 * deriv (fun z => Q 2 z t) ξ + k2Y2reg ubar x0 ξ t := by
  rw [iteratedDeriv_two_Uxi_eq ubar Q x0 ξ t hn hd hdQ h1 h2 hcont]
  exact hY2_two_smooth ubar Q x0 ξ t hd hdQ hT hT' hA0 hA1 hA2 hd2' hdA1 hg1 hg1'
theorem hW0_two_smooth_gen (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) (n : ℕ)
    (h1 : DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t)
    (h2 : DifferentiableAt ℝ (fun s => Q 0 ξ s) t) :
    Ut2 ubar Q n x0 ξ t 0 = k2W0 ubar Q x0 ξ t :=
  W0_zero ubar Q n x0 ξ t h1 h2
end Diplom
namespace Diplom
structure K2SmoothGenMinus (Aminus fminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (n : ℕ) where

  hphi : ∀ x t, ubar 0 x t = phi x t

  hd : ∀ t k y, DifferentiableAt ℝ (fun z => ubar k z t) y

  hd2 : ∀ t k y, DifferentiableAt ℝ (fun y' => deriv (fun y'' => ubar k y'' t) y') y

  hdQ : ∀ t k y, DifferentiableAt ℝ (fun z => Q k z t) y

  hdQ2 : ∀ t k y, DifferentiableAt ℝ (fun z' => deriv (fun z'' => Q k z'' t) z') y

  hTv2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y

  hTv2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hg1 : ∀ ξ t y,
    DifferentiableAt ℝ (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) y

  hg1' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y

  hg2 : ∀ ξ t y,
    DifferentiableAt ℝ (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t) y

  hg2' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y

  hTx2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y

  hTx2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hAx0 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0

  hAx1 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0

  hAx2 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0

  hTy2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ)) y

  hTy2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ))) y

  hAy0 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0

  hAy1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hAy2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0

  hd2' : ∀ t, DifferentiableAt ℝ (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)

  hdA1 : ∀ ξ t, DifferentiableAt ℝ
    (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hgy1 : ∀ ξ t y, DifferentiableAt ℝ (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) y

  hgy1' : ∀ ξ t y, DifferentiableAt ℝ (deriv (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y

  hW1 : ∀ t, DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t

  hW2 : ∀ ξ t, DifferentiableAt ℝ (fun s => Q 0 ξ s) t

  hAc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => Aminus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hUc1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxi ubar Q n x0 ξ t ε) 0

  hUc2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxixi ubar Q n x0 ξ t ε) 0

  hUt2c : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Ut2 ubar Q n x0 ξ t ε) 0

  hFc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => fminus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hfCurve : ∀ ξ t,
    HasDerivAt (fun ε => fminus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv fminus phi ubar Q x0 ξ t) 0

  hUd2 : ∀ ξ t, DifferentiableAt ℝ (deriv (fun s => UintFun ubar Q n x0 ξ t s)) 0

  hFdu : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (dduuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (dduxFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddueFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFdx : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddxuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxxFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxeFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFde : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddeuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddexFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddeeFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hQ2 : ∀ ξ t,
    layerOpGen Aminus phi Q 2 x0 ξ t
      = k2QhDef Aminus fminus phi ubar Q x0
          (k2V2reg ubar Q x0 ξ t) (k2X2reg ubar x0 ξ t)
          (k2Y2reg ubar x0 ξ t) (k2W0 ubar Q x0 ξ t) ξ t

  hUintT : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y

  hUintT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hUintC : ∀ ξ t, ∀ k, 3 ≤ k →
    ContDiffAt ℝ 2 (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) 0

  hUxiT : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
      + deriv (fun z => Q k z t) ξ)) y

  hUxiT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
      + deriv (fun z => Q k z t) ξ))) y

  hUxiC : ∀ ξ t, ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
    ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ) + deriv (fun z => Q k z t) ξ) 0

  hUxixiT : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y

  hUxixiT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hUxixiC : ∀ ξ t, ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
    ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
      + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) 0
structure K2SmoothGenPlus (Aplus fplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (n : ℕ) where

  hphi : ∀ x t, ubar 0 x t = phi x t

  hd : ∀ t k y, DifferentiableAt ℝ (fun z => ubar k z t) y

  hd2 : ∀ t k y, DifferentiableAt ℝ (fun y' => deriv (fun y'' => ubar k y'' t) y') y

  hdQ : ∀ t k y, DifferentiableAt ℝ (fun z => Q k z t) y

  hdQ2 : ∀ t k y, DifferentiableAt ℝ (fun z' => deriv (fun z'' => Q k z'' t) z') y

  hTv2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y

  hTv2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hg1 : ∀ ξ t y,
    DifferentiableAt ℝ (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t) y

  hg1' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y

  hg2 : ∀ ξ t y,
    DifferentiableAt ℝ (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t) y

  hg2' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y

  hTx2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y

  hTx2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hAx0 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0

  hAx1 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0

  hAx2 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0

  hTy2 : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ)) y

  hTy2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ))) y

  hAy0 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0

  hAy1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hAy2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0

  hd2' : ∀ t, DifferentiableAt ℝ (fun x => deriv (fun y => ubar 0 y t) x) (x0 t)

  hdA1 : ∀ ξ t, DifferentiableAt ℝ
    (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hgy1 : ∀ ξ t y, DifferentiableAt ℝ (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ) y

  hgy1' : ∀ ξ t y, DifferentiableAt ℝ (deriv (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y

  hW1 : ∀ t, DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t

  hW2 : ∀ ξ t, DifferentiableAt ℝ (fun s => Q 0 ξ s) t

  hAc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => Aplus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hUc1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxi ubar Q n x0 ξ t ε) 0

  hUc2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxixi ubar Q n x0 ξ t ε) 0

  hUt2c : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Ut2 ubar Q n x0 ξ t ε) 0

  hFc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => fplus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hfCurve : ∀ ξ t,
    HasDerivAt (fun ε => fplus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv fplus phi ubar Q x0 ξ t) 0

  hUd2 : ∀ ξ t, DifferentiableAt ℝ (deriv (fun s => UintFun ubar Q n x0 ξ t s)) 0

  hFdu : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (dduuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (dduxFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddueFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFdx : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddxuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxxFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxeFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFde : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddeuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddexFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddeeFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hQ2 : ∀ ξ t,
    layerOpGen Aplus phi Q 2 x0 ξ t
      = k2QhDef Aplus fplus phi ubar Q x0
          (k2V2reg ubar Q x0 ξ t) (k2X2reg ubar x0 ξ t)
          (k2Y2reg ubar x0 ξ t) (k2W0 ubar Q x0 ξ t) ξ t

  hUintT : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t)) y

  hUintT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hUintC : ∀ ξ t, ∀ k, 3 ≤ k →
    ContDiffAt ℝ 2 (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) 0

  hUxiT : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
      + deriv (fun z => Q k z t) ξ)) y

  hUxiT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
      + deriv (fun z => Q k z t) ξ))) y

  hUxiC : ∀ ξ t, ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
    ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ) + deriv (fun z => Q k z t) ξ) 0

  hUxixiT : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ)) y

  hUxixiT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hUxixiC : ∀ ξ t, ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
    ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
      + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) 0
end Diplom
namespace Diplom
noncomputable def eq10_of_smooth_gen (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (hsM : K2SmoothGenMinus Aminus fminus h.phiM h.ubarM h.QM x0 n)
    (hsP : K2SmoothGenPlus Aplus fplus h.phiP h.ubarP h.QP x0 n) :
    IsPaperNthApproxEq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U := by
  have hV2M : ∀ ξ t, iteratedDeriv 2 (fun ε => UintFun h.ubarM h.QM n x0 ξ t ε) 0
      = 2 * h.QM 2 ξ t + k2V2reg h.ubarM h.QM x0 ξ t := by
    intro ξ t
    exact hV2_two_smooth_gen h.ubarM h.QM x0 ξ t hn (hsM.hTv2 ξ t) (hsM.hTv2' ξ t)
      (hsM.hd t 0) (hsM.hd2 t 0) (hsM.hd t 1 (x0 t)) (hsM.hg1 ξ t) (hsM.hg1' ξ t)
      (hsM.hg2 ξ t) (hsM.hg2' ξ t) (hsM.hUintT ξ t) (hsM.hUintT' ξ t) (hsM.hUintC ξ t)
  have hV2P : ∀ ξ t, iteratedDeriv 2 (fun ε => UintFun h.ubarP h.QP n x0 ξ t ε) 0
      = 2 * h.QP 2 ξ t + k2V2reg h.ubarP h.QP x0 ξ t := by
    intro ξ t
    exact hV2_two_smooth_gen h.ubarP h.QP x0 ξ t hn (hsP.hTv2 ξ t) (hsP.hTv2' ξ t)
      (hsP.hd t 0) (hsP.hd2 t 0) (hsP.hd t 1 (x0 t)) (hsP.hg1 ξ t) (hsP.hg1' ξ t)
      (hsP.hg2 ξ t) (hsP.hg2' ξ t) (hsP.hUintT ξ t) (hsP.hUintT' ξ t) (hsP.hUintC ξ t)
  exact
    { toIsPaperNthApproxEq7 := h
      V2regM := k2V2reg h.ubarM h.QM x0
      X2regM := k2X2reg h.ubarM x0
      Y2regM := k2Y2reg h.ubarM x0
      W0M := k2W0 h.ubarM h.QM x0
      V2regP := k2V2reg h.ubarP h.QP x0
      X2regP := k2X2reg h.ubarP x0
      Y2regP := k2Y2reg h.ubarP x0
      W0P := k2W0 h.ubarP h.QP x0
      hQdM := fun t y => hsM.hdQ t 0 y
      hQdP := fun t y => hsP.hdQ t 0 y
      hV2m := fun ξ t => hV2M ξ t
      hX2m := fun ξ t => hX2_two_smooth_gen h.ubarM h.QM x0 ξ t hn (hsM.hd t) (hsM.hdQ t)
        (hsM.hd2 t) (hsM.hdQ2 t) (hsM.hTx2 ξ t) (hsM.hTx2' ξ t)
        (hsM.hAx0 ξ t) (hsM.hAx1 ξ t) (hsM.hAx2 ξ t)
        (hsM.hUxixiT ξ t) (hsM.hUxixiT' ξ t) (hsM.hUxixiC ξ t)
      hY2m := fun ξ t => hY2_two_smooth_gen h.ubarM h.QM x0 ξ t hn (hsM.hd t) (hsM.hdQ t)
        (hsM.hTy2 ξ t) (hsM.hTy2' ξ t) (hsM.hAy0 ξ t) (hsM.hAy1 ξ t) (hsM.hAy2 ξ t)
        (hsM.hd2' t) (hsM.hdA1 ξ t) (hsM.hgy1 ξ t) (hsM.hgy1' ξ t)
        (hsM.hUxiT ξ t) (hsM.hUxiT' ξ t) (hsM.hUxiC ξ t)
      hW0m := fun ξ t => hW0_two_smooth_gen h.ubarM h.QM x0 ξ t n (hsM.hW1 t) (hsM.hW2 ξ t)
      hUxi1m := fun ξ t => HasDerivAt_Uxi_zero h.ubarM h.QM n x0 h.phiM ξ t
        (by omega) hsM.hphi (hsM.hd t) (hsM.hdQ t) (hsM.hd2 t)
      hAm := fun ξ t => hA_minus_of_eq6 Aminus Aplus fminus fplus x0 uMinus uPlus T n U
        (by omega)
        (eq6_of_eq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U h) ξ t
        (hsM.hd t) (hsM.hdQ t)
      hA2m := fun ξ t => iteratedDeriv_two_Acurve_eq_k2Aderiv2 Aminus h.phiM h.ubarM h.QM
        n x0 ξ t (2 * h.QM 2 ξ t + k2V2reg h.ubarM h.QM x0 ξ t) hsM.hphi
        (HasDerivAt_UintFun_zero h.ubarM h.QM n x0 h.phiM ξ t (by omega) hsM.hphi
          (hsM.hd t) (hsM.hdQ t))
        (hasDerivAt_deriv_of_iteratedDeriv_two (hsM.hUd2 ξ t) (hV2M ξ t))
        (differentiableAt_UintFun h.ubarM h.QM n x0 ξ t (hsM.hd t))
        (hFall_of_eq7_minus Aminus Aplus fminus fplus x0 uMinus uPlus T n U h ξ t)
        (hsM.hFdu ξ t) (hsM.hFdx ξ t) (hsM.hFde ξ t)
      hfm := fun ξ t => hsM.hfCurve ξ t
      hCam := fun ξ t => hsM.hAc ξ t
      hCum := fun ξ t => hsM.hUc1 ξ t
      hCxm := fun ξ t => hsM.hUc2 ξ t
      hCtm := fun ξ t => hsM.hUt2c ξ t
      hCfm := fun ξ t => hsM.hFc ξ t
      hV2p := fun ξ t => hV2P ξ t
      hX2p := fun ξ t => hX2_two_smooth_gen h.ubarP h.QP x0 ξ t hn (hsP.hd t) (hsP.hdQ t)
        (hsP.hd2 t) (hsP.hdQ2 t) (hsP.hTx2 ξ t) (hsP.hTx2' ξ t)
        (hsP.hAx0 ξ t) (hsP.hAx1 ξ t) (hsP.hAx2 ξ t)
        (hsP.hUxixiT ξ t) (hsP.hUxixiT' ξ t) (hsP.hUxixiC ξ t)
      hY2p := fun ξ t => hY2_two_smooth_gen h.ubarP h.QP x0 ξ t hn (hsP.hd t) (hsP.hdQ t)
        (hsP.hTy2 ξ t) (hsP.hTy2' ξ t) (hsP.hAy0 ξ t) (hsP.hAy1 ξ t) (hsP.hAy2 ξ t)
        (hsP.hd2' t) (hsP.hdA1 ξ t) (hsP.hgy1 ξ t) (hsP.hgy1' ξ t)
        (hsP.hUxiT ξ t) (hsP.hUxiT' ξ t) (hsP.hUxiC ξ t)
      hW0p := fun ξ t => hW0_two_smooth_gen h.ubarP h.QP x0 ξ t n (hsP.hW1 t) (hsP.hW2 ξ t)
      hUxi1p := fun ξ t => HasDerivAt_Uxi_zero h.ubarP h.QP n x0 h.phiP ξ t
        (by omega) hsP.hphi (hsP.hd t) (hsP.hdQ t) (hsP.hd2 t)
      hAp := fun ξ t => hA_plus_of_eq6 Aminus Aplus fminus fplus x0 uMinus uPlus T n U
        (by omega)
        (eq6_of_eq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U h) ξ t
        (hsP.hd t) (hsP.hdQ t)
      hA2p := fun ξ t => iteratedDeriv_two_Acurve_eq_k2Aderiv2 Aplus h.phiP h.ubarP h.QP
        n x0 ξ t (2 * h.QP 2 ξ t + k2V2reg h.ubarP h.QP x0 ξ t) hsP.hphi
        (HasDerivAt_UintFun_zero h.ubarP h.QP n x0 h.phiP ξ t (by omega) hsP.hphi
          (hsP.hd t) (hsP.hdQ t))
        (hasDerivAt_deriv_of_iteratedDeriv_two (hsP.hUd2 ξ t) (hV2P ξ t))
        (differentiableAt_UintFun h.ubarP h.QP n x0 ξ t (hsP.hd t))
        (hFall_of_eq7_plus Aminus Aplus fminus fplus x0 uMinus uPlus T n U h ξ t)
        (hsP.hFdu ξ t) (hsP.hFdx ξ t) (hsP.hFde ξ t)
      hfp := fun ξ t => hsP.hfCurve ξ t
      hCap := fun ξ t => hsP.hAc ξ t
      hCup := fun ξ t => hsP.hUc1 ξ t
      hCxp := fun ξ t => hsP.hUc2 ξ t
      hCtp := fun ξ t => hsP.hUt2c ξ t
      hCfp := fun ξ t => hsP.hFc ξ t
      hQ2m := fun ξ t => hsM.hQ2 ξ t
      hQ2p := fun ξ t => hsP.hQ2 ξ t }
theorem k2_hcancel11_gen_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (hsM : K2SmoothGenMinus Aminus fminus h.phiM h.ubarM h.QM x0 n)
    (hsP : K2SmoothGenPlus Aplus fplus h.phiP h.ubarP h.QP x0 n)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aminus fminus h.ubarM h.QM n x0 ξ t ε) 0 = 0 :=
  k2_hcancel10_minus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn
    (eq10_of_smooth_gen Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h hsM hsP) ξ t
theorem k2_hcancel11_gen_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (hsM : K2SmoothGenMinus Aminus fminus h.phiM h.ubarM h.QM x0 n)
    (hsP : K2SmoothGenPlus Aplus fplus h.phiP h.ubarP h.QP x0 n)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aplus fplus h.ubarP h.QP n x0 ξ t ε) 0 = 0 :=
  k2_hcancel10_plus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn
    (eq10_of_smooth_gen Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h hsM hsP) ξ t
end Diplom
namespace Diplom
theorem hasDerivAt_comp_affine (φ : ℝ → ℝ) (x0 ξ y : ℝ)
    (hφ : DifferentiableAt ℝ φ (x0 + y * ξ)) :
    HasDerivAt (fun ε => φ (x0 + ε * ξ)) (ξ * deriv φ (x0 + y * ξ)) y := by
  have h2 : HasDerivAt (fun ε : ℝ => ε * ξ) ξ y := by
    simpa using (hasDerivAt_id y).mul_const ξ
  have h1 : HasDerivAt (fun ε : ℝ => x0 + ε * ξ) ξ y := h2.const_add x0
  have := (hφ.hasDerivAt).comp y h1
  simpa [Function.comp_def, mul_comm] using this
theorem differentiableAt_comp_affine (φ : ℝ → ℝ) (x0 ξ y : ℝ)
    (hφ : DifferentiableAt ℝ φ (x0 + y * ξ)) :
    DifferentiableAt ℝ (fun ε => φ (x0 + ε * ξ)) y :=
  (hasDerivAt_comp_affine φ x0 ξ y hφ).differentiableAt
theorem differentiableAt_deriv_comp_affine (φ : ℝ → ℝ) (x0 ξ y : ℝ)
    (hφ' : ∀ z, DifferentiableAt ℝ (deriv φ) z) :
    DifferentiableAt ℝ (fun ε => deriv φ (x0 + ε * ξ)) y :=
  differentiableAt_comp_affine (deriv φ) x0 ξ y (hφ' (x0 + y * ξ))
theorem differentiableAt_pow_mul (g : ℝ → ℝ) (k : ℕ) (hg : ∀ y, DifferentiableAt ℝ g y) (y : ℝ) :
    DifferentiableAt ℝ (fun ε => ε ^ k * g ε) y :=
  ((hasDerivAt_pow k y).mul (hg y).hasDerivAt).differentiableAt
theorem gV2_diff (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y) (k : ℕ) :
    ∀ y, DifferentiableAt ℝ (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) y := by
  intro y
  exact (differentiableAt_comp_affine (fun z => ubar k z t) (x0 t) ξ y (hd k _)).add
    (differentiableAt_const _)
theorem gUxi_diff (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hd2 : ∀ k y, DifferentiableAt ℝ (fun y' => deriv (fun y'' => ubar k y'' t) y') y) (k : ℕ) :
    ∀ y, DifferentiableAt ℝ (fun ε => ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
      + deriv (fun z => Q k z t) ξ) y := by
  intro y
  have hc : DifferentiableAt ℝ (fun _ : ℝ => deriv (fun z => Q k z t) ξ) y := differentiableAt_const _
  have hp : DifferentiableAt ℝ (fun ε => ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)) y :=
    differentiableAt_id.mul (differentiableAt_comp_affine (fun z => deriv (fun y'' => ubar k y'' t) z)
      (x0 t) ξ y (hd2 k (x0 t + y * ξ)))
  exact hp.add hc
theorem gUxixi_diff (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hd3 : ∀ k y, DifferentiableAt ℝ
      (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y') y) (k : ℕ) :
    ∀ y, DifferentiableAt ℝ (fun ε => ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) y := by
  intro y
  have hc : DifferentiableAt ℝ (fun _ : ℝ => deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) y :=
    differentiableAt_const _
  have hdφ : DifferentiableAt ℝ
      (fun z => deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) z) (x0 t + y * ξ) :=
    hd3 k (x0 t + y * ξ)
  have hp : DifferentiableAt ℝ (fun ε => ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ)) y :=
    (by fun_prop : DifferentiableAt ℝ (fun ε : ℝ => ε ^ 2) y).mul
      (differentiableAt_comp_affine (fun z => deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) z)
        (x0 t) ξ y hdφ)
  exact hp.add hc
end Diplom
namespace Diplom
structure K2CoreMinus (Aminus fminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (n : ℕ) where

  hphi : ∀ x t, ubar 0 x t = phi x t

  hd : ∀ t k y, DifferentiableAt ℝ (fun z => ubar k z t) y

  hd2 : ∀ t k y, DifferentiableAt ℝ (fun y' => deriv (fun y'' => ubar k y'' t) y') y

  hd3 : ∀ t k y, DifferentiableAt ℝ
    (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y') y

  hdQ : ∀ t k y, DifferentiableAt ℝ (fun z => Q k z t) y

  hdQ2 : ∀ t k y, DifferentiableAt ℝ (fun z' => deriv (fun z'' => Q k z'' t) z') y

  hTv2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hg1' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y

  hg2' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y

  hTx2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hAx0 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0

  hAx1 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0

  hAx2 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0

  hTy2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ))) y

  hAy0 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0

  hAy1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hAy2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0

  hgy1' : ∀ ξ t y, DifferentiableAt ℝ (deriv (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y

  hW1 : ∀ t, DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t

  hW2 : ∀ ξ t, DifferentiableAt ℝ (fun s => Q 0 ξ s) t

  hAc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => Aminus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hUc1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxi ubar Q n x0 ξ t ε) 0

  hUc2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxixi ubar Q n x0 ξ t ε) 0

  hUt2c : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Ut2 ubar Q n x0 ξ t ε) 0

  hFc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => fminus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hfCurve : ∀ ξ t,
    HasDerivAt (fun ε => fminus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv fminus phi ubar Q x0 ξ t) 0

  hUd2 : ∀ ξ t, DifferentiableAt ℝ (deriv (fun s => UintFun ubar Q n x0 ξ t s)) 0

  hFdu : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (dduuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (dduxFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddueFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFdx : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddxuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxxFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxeFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFde : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun Aminus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddeuFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddexFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddeeFun Aminus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hQ2 : ∀ ξ t,
    layerOpGen Aminus phi Q 2 x0 ξ t
      = k2QhDef Aminus fminus phi ubar Q x0
          (k2V2reg ubar Q x0 ξ t) (k2X2reg ubar x0 ξ t)
          (k2Y2reg ubar x0 ξ t) (k2W0 ubar Q x0 ξ t) ξ t

  hUintT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hUintC : ∀ ξ t, ∀ k, 3 ≤ k →
    ContDiffAt ℝ 2 (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) 0

  hUxiT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
      + deriv (fun z => Q k z t) ξ))) y

  hUxiC : ∀ ξ t, ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
    ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ) + deriv (fun z => Q k z t) ξ) 0

  hUxixiT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hUxixiC : ∀ ξ t, ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
    ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
      + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) 0
structure K2CorePlus (Aplus fplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (n : ℕ) where

  hphi : ∀ x t, ubar 0 x t = phi x t

  hd : ∀ t k y, DifferentiableAt ℝ (fun z => ubar k z t) y

  hd2 : ∀ t k y, DifferentiableAt ℝ (fun y' => deriv (fun y'' => ubar k y'' t) y') y

  hd3 : ∀ t k y, DifferentiableAt ℝ
    (fun y' => deriv (fun y'' => deriv (fun y''' => ubar k y''' t) y'') y') y

  hdQ : ∀ t k y, DifferentiableAt ℝ (fun z => Q k z t) y

  hdQ2 : ∀ t k y, DifferentiableAt ℝ (fun z' => deriv (fun z'' => Q k z'' t) z') y

  hTv2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ
      (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hg1' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 1 (x0 t + ε * ξ) t + Q 1 ξ t)) y

  hg2' : ∀ ξ t y,
    DifferentiableAt ℝ (deriv (fun ε => ubar 2 (x0 t + ε * ξ) t + Q 2 ξ t)) y

  hTx2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
        (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hAx0 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 0 y' t) y1) (x0 t + ε * ξ)) 0

  hAx1 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 1 y' t) y1) (x0 t + ε * ξ)) 0

  hAx2 : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => deriv (fun y1 => deriv (fun y' => ubar 2 y' t) y1) (x0 t + ε * ξ)) 0

  hTy2' : ∀ ξ t, ∀ k ∈ Finset.range 3, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε =>
      ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
        + deriv (fun z => Q k z t) ξ))) y

  hAy0 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 0 x t) (x0 t + ε * ξ)) 0

  hAy1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 1 x t) (x0 t + ε * ξ)) 0

  hAy2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => deriv (fun x => ubar 2 x t) (x0 t + ε * ξ)) 0

  hgy1' : ∀ ξ t y, DifferentiableAt ℝ (deriv (fun ε =>
    ε * deriv (fun x => ubar 1 x t) (x0 t + ε * ξ) + deriv (fun z => Q 1 z t) ξ)) y

  hW1 : ∀ t, DifferentiableAt ℝ (fun s => ubar 0 (x0 s) s) t

  hW2 : ∀ ξ t, DifferentiableAt ℝ (fun s => Q 0 ξ s) t

  hAc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => Aplus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hUc1 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxi ubar Q n x0 ξ t ε) 0

  hUc2 : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Uxixi ubar Q n x0 ξ t ε) 0

  hUt2c : ∀ ξ t, ContDiffAt ℝ 2 (fun ε => Ut2 ubar Q n x0 ξ t ε) 0

  hFc : ∀ ξ t, ContDiffAt ℝ 2
    (fun ε => fplus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε) 0

  hfCurve : ∀ ξ t,
    HasDerivAt (fun ε => fplus (UintFun ubar Q n x0 ξ t ε) (x0 t + ε * ξ) t ε)
      (k2Fderiv fplus phi ubar Q x0 ξ t) 0

  hUd2 : ∀ ξ t, DifferentiableAt ℝ (deriv (fun s => UintFun ubar Q n x0 ξ t s)) 0

  hFdu : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => duFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (dduuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (dduxFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddueFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFdx : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => dxFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddxuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxxFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddxeFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hFde : ∀ ξ t, HasFDerivAt (fun q : ℝ × ℝ × ℝ => deFun Aplus t q.1 q.2.1 q.2.2)
    (k1ACLM (ddeuFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddexFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)
      (ddeeFun Aplus t (k1V0 phi Q x0 ξ t) (x0 t) 0)) (k1V0 phi Q x0 ξ t, x0 t, 0)

  hQ2 : ∀ ξ t,
    layerOpGen Aplus phi Q 2 x0 ξ t
      = k2QhDef Aplus fplus phi ubar Q x0
          (k2V2reg ubar Q x0 ξ t) (k2X2reg ubar x0 ξ t)
          (k2Y2reg ubar x0 ξ t) (k2W0 ubar Q x0 ξ t) ξ t

  hUintT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ubar k (x0 t + ε * ξ) t + Q k ξ t))) y

  hUintC : ∀ ξ t, ∀ k, 3 ≤ k →
    ContDiffAt ℝ 2 (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) 0

  hUxiT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
      + deriv (fun z => Q k z t) ξ))) y

  hUxiC : ∀ ξ t, ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
    ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ) + deriv (fun z => Q k z t) ξ) 0

  hUxixiT' : ∀ ξ t, ∀ k, ∀ y,
    DifferentiableAt ℝ (deriv (fun ε => ε ^ k * (ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1)
      (x0 t + ε * ξ) + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ))) y

  hUxixiC : ∀ ξ t, ∀ k, 3 ≤ k → ContDiffAt ℝ 2 (fun ε =>
    ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
      + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) 0
end Diplom
namespace Diplom
theorem k2SmoothGen_of_core_minus (Aminus fminus : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (n : ℕ)
    (hc : K2CoreMinus Aminus fminus phi ubar Q x0 n) :
    K2SmoothGenMinus Aminus fminus phi ubar Q x0 n :=
  { hphi := hc.hphi
    hd := hc.hd
    hd2 := hc.hd2
    hdQ := hc.hdQ
    hdQ2 := hc.hdQ2
    hTv2 := fun ξ t k _ y =>
      differentiableAt_pow_mul (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) k
        (gV2_diff ubar Q x0 ξ t (hc.hd t) k) y
    hTv2' := hc.hTv2'
    hg1 := fun ξ t y => gV2_diff ubar Q x0 ξ t (hc.hd t) 1 y
    hg1' := hc.hg1'
    hg2 := fun ξ t y => gV2_diff ubar Q x0 ξ t (hc.hd t) 2 y
    hg2' := hc.hg2'
    hTx2 := fun ξ t k _ y =>
      differentiableAt_pow_mul
        (fun ε => ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
          + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) k
        (gUxixi_diff ubar Q x0 ξ t (hc.hd3 t) k) y
    hTx2' := hc.hTx2'
    hAx0 := hc.hAx0
    hAx1 := hc.hAx1
    hAx2 := hc.hAx2
    hTy2 := fun ξ t k _ y =>
      differentiableAt_pow_mul
        (fun ε => ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ) k
        (gUxi_diff ubar Q x0 ξ t (hc.hd2 t) k) y
    hTy2' := hc.hTy2'
    hAy0 := hc.hAy0
    hAy1 := hc.hAy1
    hAy2 := hc.hAy2
    hd2' := fun t => hc.hd2 t 0 (x0 t)
    hdA1 := fun ξ t =>
      differentiableAt_deriv_comp_affine (fun x => ubar 1 x t) (x0 t) ξ 0
        (fun z => hc.hd2 t 1 z)
    hgy1 := fun ξ t y => gUxi_diff ubar Q x0 ξ t (hc.hd2 t) 1 y
    hgy1' := hc.hgy1'
    hW1 := hc.hW1
    hW2 := hc.hW2
    hAc := hc.hAc
    hUc1 := hc.hUc1
    hUc2 := hc.hUc2
    hUt2c := hc.hUt2c
    hFc := hc.hFc
    hfCurve := hc.hfCurve
    hUd2 := hc.hUd2
    hFdu := hc.hFdu
    hFdx := hc.hFdx
    hFde := hc.hFde
    hQ2 := hc.hQ2
    hUintT := fun ξ t k y =>
      differentiableAt_pow_mul (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) k
        (gV2_diff ubar Q x0 ξ t (hc.hd t) k) y
    hUintT' := hc.hUintT'
    hUintC := hc.hUintC
    hUxiT := fun ξ t k y =>
      differentiableAt_pow_mul
        (fun ε => ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ) k
        (gUxi_diff ubar Q x0 ξ t (hc.hd2 t) k) y
    hUxiT' := hc.hUxiT'
    hUxiC := hc.hUxiC
    hUxixiT := fun ξ t k y =>
      differentiableAt_pow_mul
        (fun ε => ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
          + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) k
        (gUxixi_diff ubar Q x0 ξ t (hc.hd3 t) k) y
    hUxixiT' := hc.hUxixiT'
    hUxixiC := hc.hUxixiC }
theorem k2SmoothGen_of_core_plus (Aplus fplus : ℝ → ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (n : ℕ)
    (hc : K2CorePlus Aplus fplus phi ubar Q x0 n) :
    K2SmoothGenPlus Aplus fplus phi ubar Q x0 n :=
  { hphi := hc.hphi
    hd := hc.hd
    hd2 := hc.hd2
    hdQ := hc.hdQ
    hdQ2 := hc.hdQ2
    hTv2 := fun ξ t k _ y =>
      differentiableAt_pow_mul (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) k
        (gV2_diff ubar Q x0 ξ t (hc.hd t) k) y
    hTv2' := hc.hTv2'
    hg1 := fun ξ t y => gV2_diff ubar Q x0 ξ t (hc.hd t) 1 y
    hg1' := hc.hg1'
    hg2 := fun ξ t y => gV2_diff ubar Q x0 ξ t (hc.hd t) 2 y
    hg2' := hc.hg2'
    hTx2 := fun ξ t k _ y =>
      differentiableAt_pow_mul
        (fun ε => ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
          + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) k
        (gUxixi_diff ubar Q x0 ξ t (hc.hd3 t) k) y
    hTx2' := hc.hTx2'
    hAx0 := hc.hAx0
    hAx1 := hc.hAx1
    hAx2 := hc.hAx2
    hTy2 := fun ξ t k _ y =>
      differentiableAt_pow_mul
        (fun ε => ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ) k
        (gUxi_diff ubar Q x0 ξ t (hc.hd2 t) k) y
    hTy2' := hc.hTy2'
    hAy0 := hc.hAy0
    hAy1 := hc.hAy1
    hAy2 := hc.hAy2
    hd2' := fun t => hc.hd2 t 0 (x0 t)
    hdA1 := fun ξ t =>
      differentiableAt_deriv_comp_affine (fun x => ubar 1 x t) (x0 t) ξ 0
        (fun z => hc.hd2 t 1 z)
    hgy1 := fun ξ t y => gUxi_diff ubar Q x0 ξ t (hc.hd2 t) 1 y
    hgy1' := hc.hgy1'
    hW1 := hc.hW1
    hW2 := hc.hW2
    hAc := hc.hAc
    hUc1 := hc.hUc1
    hUc2 := hc.hUc2
    hUt2c := hc.hUt2c
    hFc := hc.hFc
    hfCurve := hc.hfCurve
    hUd2 := hc.hUd2
    hFdu := hc.hFdu
    hFdx := hc.hFdx
    hFde := hc.hFde
    hQ2 := hc.hQ2
    hUintT := fun ξ t k y =>
      differentiableAt_pow_mul (fun ε => ubar k (x0 t + ε * ξ) t + Q k ξ t) k
        (gV2_diff ubar Q x0 ξ t (hc.hd t) k) y
    hUintT' := hc.hUintT'
    hUintC := hc.hUintC
    hUxiT := fun ξ t k y =>
      differentiableAt_pow_mul
        (fun ε => ε * deriv (fun x => ubar k x t) (x0 t + ε * ξ)
          + deriv (fun z => Q k z t) ξ) k
        (gUxi_diff ubar Q x0 ξ t (hc.hd2 t) k) y
    hUxiT' := hc.hUxiT'
    hUxiC := hc.hUxiC
    hUxixiT := fun ξ t k y =>
      differentiableAt_pow_mul
        (fun ε => ε ^ 2 * deriv (fun y1 => deriv (fun y' => ubar k y' t) y1) (x0 t + ε * ξ)
          + deriv (fun z => deriv (fun z' => Q k z' t) z) ξ) k
        (gUxixi_diff ubar Q x0 ξ t (hc.hd3 t) k) y
    hUxixiT' := hc.hUxixiT'
    hUxixiC := hc.hUxixiC }
noncomputable def eq10_of_core_gen (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 n)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 n) :
    IsPaperNthApproxEq10 Aminus Aplus fminus fplus x0 uMinus uPlus T n U :=
  eq10_of_smooth_gen Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h
    (k2SmoothGen_of_core_minus Aminus fminus h.phiM h.ubarM h.QM x0 n hcM)
    (k2SmoothGen_of_core_plus Aplus fplus h.phiP h.ubarP h.QP x0 n hcP)
theorem k2_hcancel12_gen_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 n)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 n)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aminus fminus h.ubarM h.QM n x0 ξ t ε) 0 = 0 :=
  k2_hcancel10_minus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn
    (eq10_of_core_gen Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h hcM hcP) ξ t
theorem k2_hcancel12_gen_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (n : ℕ) (U : ℝ → ℝ → ℝ → ℝ)
    (hn : 2 ≤ n)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T n U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 n)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 n)
    (ξ t : ℝ) :
    iteratedDeriv 2 (fun ε => G2 Aplus fplus h.ubarP h.QP n x0 ξ t ε) 0 = 0 :=
  k2_hcancel10_plus Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn
    (eq10_of_core_gen Aminus Aplus fminus fplus x0 uMinus uPlus T n U hn h hcM hcP) ξ t
end Diplom
namespace Diplom
theorem k2_hcancel_all (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 2)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 2)
    (ξ t : ℝ) :
    ∀ k, k ≤ 2 → iteratedDeriv k (G2 Aminus fminus h.ubarM h.QM 2 x0 ξ t) 0 = 0 := by
  intro k hk
  interval_cases k
  · simpa using G2_zero Aminus fminus h.ubarM h.QM 2 x0 h.phiM ξ t
      (hcM.hdQ t 0) (h.ubar0M (x0 t) t) (h.Q0_eq_m ξ t)
  · exact k1_hcancel7_minus Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U (by norm_num) h ξ t
      (hcM.hd t) (hcM.hdQ t) (hcM.hd2 t) (hcM.hdQ2 t) (hcM.hd3 t)
      ((hcM.hUt2c ξ t).differentiableAt (by norm_num))
      ((hcM.hFc ξ t).differentiableAt (by norm_num))
  · exact k2_hcancel12_gen_minus Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U (by norm_num)
      h hcM hcP ξ t
theorem k2_residual_bound (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 2)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 2)
    (ξ t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ContDiff ℝ 3 (G2 Aminus fminus h.ubarM h.QM 2 x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin 3 (G2 Aminus fminus h.ubarM h.QM 2 x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun h.ubarM h.QM 2 x0 ξ'' t ε) ξ')
    (hd2 : DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun h.ubarM h.QM 2 x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun h.ubarM h.QM 2 x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    |ResidualSide Aminus fminus (fun x t e => PaperUint h.ubarM h.QM 2 x0 e x t)
        ε (x0 t + ε * ξ) t|
      ≤ C * ε ^ 2 / (Nat.factorial 2 : ℝ) :=
  G2_residual_bound Aminus fminus h.ubarM h.QM 2 x0 ξ t hε0 hG hC
    (k2_hcancel_all Aminus Aplus fminus fplus x0 uMinus uPlus T U h hcM hcP ξ t)
    hε hd1 hd2 hCont hx0
end Diplom
namespace Diplom
theorem k2_hcancel_all_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 2)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 2)
    (ξ t : ℝ) :
    ∀ k, k ≤ 2 → iteratedDeriv k (G2 Aplus fplus h.ubarP h.QP 2 x0 ξ t) 0 = 0 := by
  intro k hk
  interval_cases k
  · simpa using G2_zero Aplus fplus h.ubarP h.QP 2 x0 h.phiP ξ t
      (hcP.hdQ t 0) (h.ubar0P (x0 t) t) (h.Q0_eq_p ξ t)
  · exact k1_hcancel7_plus Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U (by norm_num) h ξ t
      (hcP.hd t) (hcP.hdQ t) (hcP.hd2 t) (hcP.hdQ2 t) (hcP.hd3 t)
      ((hcP.hUt2c ξ t).differentiableAt (by norm_num))
      ((hcP.hFc ξ t).differentiableAt (by norm_num))
  · exact k2_hcancel12_gen_plus Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U (by norm_num)
      h hcM hcP ξ t
theorem k2_residual_bound_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 2)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 2)
    (ξ t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ContDiff ℝ 3 (G2 Aplus fplus h.ubarP h.QP 2 x0 ξ t))
    (hC : ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin 3 (G2 Aplus fplus h.ubarP h.QP 2 x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun h.ubarP h.QP 2 x0 ξ'' t ε) ξ')
    (hd2 : DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun h.ubarP h.QP 2 x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun h.ubarP h.QP 2 x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    |ResidualSide Aplus fplus (fun x t e => PaperUint h.ubarP h.QP 2 x0 e x t)
        ε (x0 t + ε * ξ) t|
      ≤ C * ε ^ 2 / (Nat.factorial 2 : ℝ) :=
  G2_residual_bound Aplus fplus h.ubarP h.QP 2 x0 ξ t hε0 hG hC
    (k2_hcancel_all_plus Aminus Aplus fminus fplus x0 uMinus uPlus T U h hcM hcP ξ t)
    hε hd1 hd2 hCont hx0
theorem k2_residual_bound_uniform_minus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 2)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 2)
    (t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ∀ ξ, ContDiff ℝ 3 (G2 Aminus fminus h.ubarM h.QM 2 x0 ξ t))
    (hC : ∀ ξ, ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin 3 (G2 Aminus fminus h.ubarM h.QM 2 x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun h.ubarM h.QM 2 x0 ξ'' t ε) ξ')
    (hd2g : ∀ ξ, DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun h.ubarM h.QM 2 x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun h.ubarM h.QM 2 x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ∀ ξ, |ResidualSide Aminus fminus (fun x t e => PaperUint h.ubarM h.QM 2 x0 e x t)
        ε (x0 t + ε * ξ) t| ≤ C * ε ^ 2 / (Nat.factorial 2 : ℝ) := by
  intro ξ
  exact k2_residual_bound Aminus Aplus fminus fplus x0 uMinus uPlus T U h hcM hcP ξ t hε0
    (hG ξ) (hC ξ) hε hd1 (hd2g ξ) hCont hx0
theorem k2_residual_bound_uniform_plus (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 2 U)
    (hcM : K2CoreMinus Aminus fminus h.phiM h.ubarM h.QM x0 2)
    (hcP : K2CorePlus Aplus fplus h.phiP h.ubarP h.QP x0 2)
    (t : ℝ) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hG : ∀ ξ, ContDiff ℝ 3 (G2 Aplus fplus h.ubarP h.QP 2 x0 ξ t))
    (hC : ∀ ξ, ∀ y ∈ Icc 0 ε0,
      |iteratedDerivWithin 3 (G2 Aplus fplus h.ubarP h.QP 2 x0 ξ t) (Icc 0 ε0) y| ≤ C)
    {ε : ℝ} (hε : ε ∈ Ioo 0 ε0)
    (hd1 : ∀ ξ', DifferentiableAt ℝ (fun ξ'' => UintFun h.ubarP h.QP 2 x0 ξ'' t ε) ξ')
    (hd2g : ∀ ξ, DifferentiableAt ℝ
      (fun ξ' => deriv (fun ξ'' => UintFun h.ubarP h.QP 2 x0 ξ'' t ε) ξ') ξ)
    (hCont : ContDiff ℝ 2 (fun q : ℝ × ℝ => UintFun h.ubarP h.QP 2 x0 q.1 q.2 ε))
    (hx0 : HasDerivAt x0 (deriv x0 t) t) :
    ∀ ξ, |ResidualSide Aplus fplus (fun x t e => PaperUint h.ubarP h.QP 2 x0 e x t)
        ε (x0 t + ε * ξ) t| ≤ C * ε ^ 2 / (Nat.factorial 2 : ℝ) := by
  intro ξ
  exact k2_residual_bound_plus Aminus Aplus fminus fplus x0 uMinus uPlus T U h hcM hcP ξ t hε0
    (hG ξ) (hC ξ) hε hd1 (hd2g ξ) hCont hx0
end Diplom
namespace Diplom
open scoped Topology
open Filter
theorem iteratedDeriv_three_eq_of_hasDerivAt {g : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt (fun ε => iteratedDeriv 2 g ε) d 0) :
    iteratedDeriv 3 g 0 = d := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ]
  exact h.deriv
theorem iteratedDeriv_three_eq_of_eventuallyEq_deriv {g g'' : ℝ → ℝ} {d : ℝ}
    (hgg : g'' =ᶠ[𝓝 ((0 : ℝ))] (fun ε => iteratedDeriv 2 g ε))
    (h : HasDerivAt g'' d 0) :
    iteratedDeriv 3 g 0 = d := by
  exact iteratedDeriv_three_eq_of_hasDerivAt (h.congr_of_eventuallyEq hgg.symm)
theorem iteratedDeriv_three_five_term (F1 F2 F3 F4 F5 : ℝ → ℝ)
    (h1 : ContDiffAt ℝ 3 F1 0) (h2 : ContDiffAt ℝ 3 F2 0) (h3 : ContDiffAt ℝ 3 F3 0)
    (h4 : ContDiffAt ℝ 3 F4 0) (h5 : ContDiffAt ℝ 3 F5 0) :
    iteratedDeriv 3 (F1 - F2 + F3 - F4 - F5) 0
      = iteratedDeriv 3 F1 0 - iteratedDeriv 3 F2 0 + iteratedDeriv 3 F3 0
        - iteratedDeriv 3 F4 0 - iteratedDeriv 3 F5 0 := by
  have h12 : ContDiffAt ℝ 3 (F1 - F2) 0 := h1.sub h2
  have h123 : ContDiffAt ℝ 3 (F1 - F2 + F3) 0 := h12.add h3
  have h1234 : ContDiffAt ℝ 3 (F1 - F2 + F3 - F4) 0 := h123.sub h4
  rw [iteratedDeriv_sub h1234 h5, iteratedDeriv_sub h123 h4,
    iteratedDeriv_add h12 h3, iteratedDeriv_sub h1 h2]
theorem iteratedDeriv_three_mul {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0) :
    iteratedDeriv 3 (fun s => f s * g s) 0
      = iteratedDeriv 3 f 0 * g 0 + 3 * iteratedDeriv 2 f 0 * iteratedDeriv 1 g 0
        + 3 * iteratedDeriv 1 f 0 * iteratedDeriv 2 g 0
        + f 0 * iteratedDeriv 3 g 0 := by
  have hfun : (fun s : ℝ => f s * g s) = f * g := rfl
  rw [hfun, iteratedDeriv_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_self,
    Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_ofNat,
    iteratedDeriv_zero, tsub_self]
  norm_num
  ring
def k3_hcancel_target (Aminus fminus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) : Prop :=
  iteratedDeriv 3 (G2 Aminus fminus ubar Q 3 x0 ξ t) 0 = 0
theorem k3_hcancel_of_bridge (Aminus Aplus fminus fplus : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x0 uMinus uPlus : ℝ → ℝ) (T : ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (h : IsPaperNthApproxEq7 Aminus Aplus fminus fplus x0 uMinus uPlus T 3 U)
    (ξ t : ℝ)
    (hbridge : HasDerivAt
      (fun ε => iteratedDeriv 2 (G2 Aminus fminus h.ubarM h.QM 3 x0 ξ t) ε) 0 0) :
    k3_hcancel_target Aminus fminus h.ubarM h.QM x0 ξ t :=
  iteratedDeriv_three_eq_of_hasDerivAt hbridge
end Diplom
namespace Diplom
open scoped Topology
open Filter
theorem iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) (y : ℝ) :
    iteratedDeriv 2 f y = deriv (deriv f) y := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
theorem iteratedDeriv_three_sum {ι : Type*} (s : Finset ι) (T : ι → ℝ → ℝ) (x : ℝ)
    (h1 : ∀ i ∈ s, ∀ y, DifferentiableAt ℝ (T i) y)
    (h2 : ∀ i ∈ s, ∀ y, DifferentiableAt ℝ (deriv (T i)) y)
    (h3 : ∀ i ∈ s, ∀ y, DifferentiableAt ℝ (deriv (deriv (T i))) y) :
    iteratedDeriv 3 (fun ε => ∑ i ∈ s, T i ε) x
      = ∑ i ∈ s, iteratedDeriv 3 (T i) x := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ]
  have hpt : iteratedDeriv 2 (fun ε => ∑ i ∈ s, T i ε)
      = fun y => ∑ i ∈ s, iteratedDeriv 2 (T i) y := by
    funext y
    exact iteratedDeriv_two_sum s T y h1 h2
  rw [hpt]
  have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (fun y => iteratedDeriv 2 (T i) y) x := by
    intro i hi
    have hfe : (fun y => iteratedDeriv 2 (T i) y) = deriv (deriv (T i)) := by
      funext y
      exact iteratedDeriv_two_eq_deriv_deriv (T i) y
    rw [hfe]
    exact h3 i hi x
  rw [deriv_fun_sum hdiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  show deriv (fun y => iteratedDeriv 2 (T i) y) x = iteratedDeriv (2 + 1) (T i) x
  conv_rhs => rw [iteratedDeriv_succ]
theorem iteratedDeriv_two_ubar_shift_at (ubar : ℕ → ℝ → ℝ → ℝ) (k : ℕ)
    (x0 : ℝ → ℝ) (ξ t y : ℝ)
    (h1 : ∀ z, DifferentiableAt ℝ (fun x => ubar k x t) z)
    (h2 : ∀ z, DifferentiableAt ℝ (fun x => deriv (fun y' => ubar k y' t) x) z) :
    iteratedDeriv 2 (fun s => ubar k (x0 t + s * ξ) t) y
      = ξ ^ 2 * deriv (fun x => deriv (fun y' => ubar k y' t) x) (x0 t + y * ξ) := by
  have hlin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x0 t + s * ξ) ξ s := fun s => by
    have h := (hasDerivAt_id s).mul_const ξ
    simpa [mul_comm] using h.const_add (x0 t)
  have hderiv : deriv (fun s => ubar k (x0 t + s * ξ) t) =ᶠ[𝓝 y]
      (fun s => ξ * deriv (fun x => ubar k x t) (x0 t + s * ξ)) :=
    Filter.Eventually.of_forall fun s => by
      have h := ((h1 (x0 t + s * ξ)).hasDerivAt).comp s (hlin s)
      simpa [mul_comm, Function.comp_def] using h.deriv
  have hsec : HasDerivAt (fun s => ξ * deriv (fun x => ubar k x t) (x0 t + s * ξ))
      (ξ * (ξ * deriv (fun x => deriv (fun y' => ubar k y' t) x) (x0 t + y * ξ))) y := by
    have hg0 : HasDerivAt (fun x => deriv (fun y' => ubar k y' t) x)
        (deriv (fun x => deriv (fun y' => ubar k y' t) x) (x0 t + y * ξ))
        (x0 t + y * ξ) := (h2 (x0 t + y * ξ)).hasDerivAt
    have hpt : (fun s : ℝ => x0 t + s * ξ) y = x0 t + y * ξ := rfl
    have hg0' : HasDerivAt (fun x => deriv (fun y' => ubar k y' t) x)
        (deriv (fun x => deriv (fun y' => ubar k y' t) x) (x0 t + y * ξ))
        ((fun s : ℝ => x0 t + s * ξ) y) := by
      simpa [hpt] using hg0
    have hcomp := hg0'.comp y (hlin y)
    have hg : HasDerivAt (fun s => deriv (fun x => ubar k x t) (x0 t + s * ξ))
        (deriv (fun x => deriv (fun y' => ubar k y' t) x) (x0 t + y * ξ) * ξ) y := by
      simpa [Function.comp_def] using hcomp
    simpa [mul_comm, mul_left_comm, mul_assoc] using hg.const_mul ξ
  have hmain : iteratedDeriv 2 (fun s => ubar k (x0 t + s * ξ) t) y
      = deriv (fun s => ξ * deriv (fun x => ubar k x t) (x0 t + s * ξ)) y := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
    exact hderiv.deriv_eq
  rw [hmain, hsec.deriv]
  ring
theorem iteratedDeriv_three_ubar_shift (ubar : ℕ → ℝ → ℝ → ℝ) (k : ℕ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (h1 : ∀ z, DifferentiableAt ℝ (fun x => ubar k x t) z)
    (h2 : ∀ z, DifferentiableAt ℝ (fun x => deriv (fun y' => ubar k y' t) x) z)
    (h3 : ∀ z, DifferentiableAt ℝ
      (fun x => deriv (fun x' => deriv (fun y' => ubar k y' t) x') x) z) :
    iteratedDeriv 3 (fun s => ubar k (x0 t + s * ξ) t) 0
      = ξ ^ 3 * deriv (fun x => deriv (fun x' => deriv (fun y => ubar k y t) x') x) (x0 t) := by
  have hlin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x0 t + s * ξ) ξ s := fun s => by
    have h := (hasDerivAt_id s).mul_const ξ
    simpa [mul_comm] using h.const_add (x0 t)
  have h2fun : iteratedDeriv 2 (fun s => ubar k (x0 t + s * ξ) t)
      = fun y => ξ ^ 2 * deriv (fun x => deriv (fun y' => ubar k y' t) x) (x0 t + y * ξ) := by
    funext y
    exact iteratedDeriv_two_ubar_shift_at ubar k x0 ξ t y h1 h2
  rw [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ, h2fun]
  have hpt : (fun y : ℝ => x0 t + y * ξ) 0 = x0 t := by simp
  have hg0 : HasDerivAt (fun x => deriv (fun x' => deriv (fun y' => ubar k y' t) x') x)
      (deriv (fun x => deriv (fun x' => deriv (fun y' => ubar k y' t) x') x) (x0 t)) (x0 t) :=
    (h3 (x0 t)).hasDerivAt
  have hg0' : HasDerivAt (fun x => deriv (fun x' => deriv (fun y' => ubar k y' t) x') x)
      (deriv (fun x => deriv (fun x' => deriv (fun y' => ubar k y' t) x') x) (x0 t))
      ((fun y : ℝ => x0 t + y * ξ) 0) := by
    simpa [hpt] using hg0
  have hcomp := hg0'.comp (0 : ℝ) (hlin 0)
  have hcomp' : HasDerivAt
      (fun y => deriv (fun x' => deriv (fun y' => ubar k y' t) x') (x0 t + y * ξ))
      (deriv (fun x => deriv (fun x' => deriv (fun y' => ubar k y' t) x') x) (x0 t) * ξ) 0 := by
    simpa [Function.comp_def, mul_comm] using hcomp
  have hscaled := hcomp'.const_mul (ξ ^ 2)
  have hfun : (fun y => ξ ^ 2 * deriv (fun x => deriv (fun y' => ubar k y' t) x) (x0 t + y * ξ))
      = fun y => ξ ^ 2 * deriv (fun x' => deriv (fun y' => ubar k y' t) x') (x0 t + y * ξ) := by
    funext y
    rfl
  rw [hfun, hscaled.deriv]
  ring
theorem iteratedDeriv_three_const_add (f : ℝ → ℝ) (c : ℝ) (hf : ContDiffAt ℝ 3 f 0) :
    iteratedDeriv 3 (fun ε => f ε + c) 0 = iteratedDeriv 3 f 0 := by
  rw [show (fun ε => f ε + c) = (f + fun _ => c) from rfl]
  rw [iteratedDeriv_add hf contDiffAt_const, iteratedDeriv_const]
  norm_num
theorem iteratedDeriv_three_eps_one {g : ℝ → ℝ} (hg : ContDiffAt ℝ 3 g 0) :
    iteratedDeriv 3 (fun ε => ε ^ 1 * g ε) 0 = 3 * iteratedDeriv 2 g 0 := by
  have hf : ContDiffAt ℝ 3 (fun ε : ℝ => ε ^ 1) 0 := by fun_prop
  rw [iteratedDeriv_three_mul hf hg]
  have h3 : iteratedDeriv 3 (fun ε : ℝ => ε ^ 1) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  have h2 : iteratedDeriv 2 (fun ε : ℝ => ε ^ 1) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  have h1 : iteratedDeriv 1 (fun ε : ℝ => ε ^ 1) 0 = 1 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  rw [h3, h2, h1]
  ring_nf
theorem iteratedDeriv_three_eps_two {g : ℝ → ℝ} (hg : ContDiffAt ℝ 3 g 0) :
    iteratedDeriv 3 (fun ε => ε ^ 2 * g ε) 0 = 6 * iteratedDeriv 1 g 0 := by
  have hf : ContDiffAt ℝ 3 (fun ε : ℝ => ε ^ 2) 0 := by fun_prop
  rw [iteratedDeriv_three_mul hf hg]
  have h3 : iteratedDeriv 3 (fun ε : ℝ => ε ^ 2) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  have h2 : iteratedDeriv 2 (fun ε : ℝ => ε ^ 2) 0 = 2 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  have h1 : iteratedDeriv 1 (fun ε : ℝ => ε ^ 2) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  rw [h3, h2, h1]
  ring_nf
theorem iteratedDeriv_three_eps_three {g : ℝ → ℝ} (hg : ContDiffAt ℝ 3 g 0) :
    iteratedDeriv 3 (fun ε => ε ^ 3 * g ε) 0 = 6 * g 0 := by
  have hf : ContDiffAt ℝ 3 (fun ε : ℝ => ε ^ 3) 0 := by fun_prop
  rw [iteratedDeriv_three_mul hf hg]
  have h3 : iteratedDeriv 3 (fun ε : ℝ => ε ^ 3) 0 = 6 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  have h2 : iteratedDeriv 2 (fun ε : ℝ => ε ^ 3) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  have h1 : iteratedDeriv 1 (fun ε : ℝ => ε ^ 3) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  rw [h3, h2, h1]
  ring_nf
def V3_target (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) : Prop :=
  iteratedDeriv 3 (fun ε => UintFun ubar Q 3 x0 ξ t ε) 0
    = ξ ^ 3 * deriv (fun x => deriv (fun x' => deriv (fun y => ubar 0 y t) x') x) (x0 t)
      + 3 * ξ ^ 2 * deriv (fun x => deriv (fun y => ubar 1 y t) x) (x0 t)
      + 6 * ξ * deriv (fun x => ubar 2 x t) (x0 t)
      + 6 * (ubar 3 (x0 t) t + Q 3 ξ t)
end Diplom
