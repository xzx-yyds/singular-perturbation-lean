import SingularPerturbation.FirstOrder.R22Both
import SingularPerturbation.FirstOrder.R33CorrTime
import SingularPerturbation.FirstOrder.Rev116Regular
import SingularPerturbation.FirstOrder.Rev19TimeDeriv
import SingularPerturbation.FirstOrder.Rev22UintFunTime
import SingularPerturbation.FirstOrder.Rev29RegGap
import SingularPerturbation.FirstOrder.Rev44MovingSide
import SingularPerturbation.FirstOrder.Rev78OneSub

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev117Ut2
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem VRight_eq_regSolP (P : EquationData) (E : ℝ) (φp : ℝ → ℝ → ℝ) :
    DiplomPhysical.Pullback.A1RightTime.VRight P E φp
      = fun p : ℝ × ℝ => regSolP P φp E p.1 p.2 := by
  funext p
  exact (DiplomPhysical.Pullback.ProtoR52.regSolP_eq_variation P φp E p.1 p.2).symm
theorem Ut2_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C, 0 ≤ C ∧ ∀ t ε ξ, 0 < ε → ε ≤ E → 0 < ξ → P.x0 t + ε * ξ ∈ Ioo (P.x0 t) 1 →
      |Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t ε| ≤ C := by

  have hFphi : ContDiffOn ℝ 1 (Function.uncurry φp) (rightClosed P.x0) :=
    (DiplomPhysical.Pullback.JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ 3)
  obtain ⟨Cphi, hCphi0, hCphi⟩ := Rev116Regular.right_fderiv_uniform (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i i.h.geometry.period_pos hFphi i.h.periodic_p

  have hVeq := VRight_eq_regSolP (P := P) (E := E) (φp := φp)
  have hFV : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => DiplomPhysical.Pullback.A1RightTime.VRight P E φp p) strip := by
    rw [hVeq]
    exact DiplomPhysical.Pullback.A1RightUxixi.regSolP_contDiffOn_one (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (E := E) i
  have hVper : ∀ p ∈ strip, DiplomPhysical.Pullback.A1RightTime.VRight P E φp (p.1, p.2 + P.T)
      = DiplomPhysical.Pullback.A1RightTime.VRight P E φp p := by
    intro p hp
    rw [hVeq]
    exact DiplomPhysical.Pullback.ProtoR39.regSolP_periodic (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) i p.1 hp.1 p.2
  obtain ⟨Cv, hCv0, hCv⟩ := Rev116Regular.strip_fderiv_uniform (P := P)
    i.h.geometry.period_pos hFV hVper

  obtain ⟨M, hM, hMbound⟩ := DiplomPhysical.Pullback.ProtoR33.x0_deriv_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨c, hc, hcbound⟩ := DiplomPhysical.Pullback.Rev78.one_sub_x0_lower (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i

  obtain ⟨Cd, hCd, lamd, hlamd, hdt⟩ := DiplomPhysical.Pullback.TailComparison.physical_dt_decay
    i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr q.L q.R q.pm q.pp i.ph

  obtain ⟨Cq, hCq, lamq, hlamq, hq⟩ := DiplomPhysical.Pullback.ProtoR22.a1_half_axes_prototype
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  let C : ℝ := Cphi * (M + 1) + Cd + E * (Cv * (2 * M / c ^ 2 + 1)) + E * Cq
  have hC0 : 0 ≤ C := by
    have hdiv : 0 ≤ 2 * M / c ^ 2 := div_nonneg (mul_nonneg (by norm_num) hM.le) (sq_nonneg c)
    have hcoef : 0 ≤ Cv * (2 * M / c ^ 2 + 1) + Cq := by nlinarith [hCv0, hCq, hdiv]
    dsimp only [C]
    nlinarith [hCphi0, hCv0, hCd, hcoef, i.hE.le]
  refine ⟨C, hC0, ?_⟩
  intro t ε ξ hε hεE hξ hX
  have hXle : P.x0 t + ε * ξ < 1 := hX.2
  have hsξ2 : ε * ξ ≤ 2 := by
    have hx0 : -1 < P.x0 t := (i.h.geometry.interface_inside t).1
    linarith
  have hx0M : |deriv P.x0 t| ≤ M := hMbound t
  have hc' : c ≤ 1 - P.x0 t := hcbound t

  have hUfun : (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε)
      = (fun τ => φp (P.x0 τ + ε * ξ) τ + Qp ξ τ
          + ε * (regP P φp E (P.x0 τ + ε * ξ) τ
            + DiplomPhysical.Pullback.HalfLineResponse.outwardY
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ τ)) := by
    funext τ
    exact DiplomPhysical.Pullback.A1RightBase.UintFun_actual_expand_right (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q τ ε
  have hder : deriv (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t
      = (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)
        + deriv (fun s => Qp ξ s) t
        + ε * ((fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
                DiplomPhysical.Pullback.JointVariation.strip
                (1 + ε * ξ / (P.x0 t - 1), t))
              (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
            + deriv (fun t' => DiplomPhysical.Pullback.HalfLineResponse.outwardY
                (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
                (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
                (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t') t) := by
    rw [hUfun]
    exact (DiplomPhysical.Pullback.Rev44.moving_side (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q hε hξ hX).deriv

  have hphi_bound : |(fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0)
      (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)| ≤ Cphi * (M + 1) := by
    have hmem : (P.x0 t + ε * ξ, t) ∈ rightClosed P.x0 := ⟨hX.1.le, hXle.le⟩
    have h := hCphi _ hmem
    have hv : ‖(deriv P.x0 t, (1 : ℝ))‖ ≤ M + 1 := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_one]
      exact max_le (hx0M.trans (le_add_of_nonneg_right zero_le_one))
        (le_add_of_nonneg_left hM.le)
    calc |(fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)|
        = ‖(fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ ‖fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)‖
            * ‖(deriv P.x0 t, (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cphi * (M + 1) := mul_le_mul h hv (norm_nonneg _) hCphi0
  have hq0_bound : |deriv (fun s => Qp ξ s) t| ≤ Cd := by
    have h := (hdt t ξ).2 hξ.le
    have he : Real.exp (-lamd * |ξ|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hlamd, abs_nonneg ξ]
    calc |deriv (fun s => Qp ξ s) t| ≤ Cd * Real.exp (-lamd * |ξ|) := h
      _ ≤ Cd * 1 := mul_le_mul_of_nonneg_left he (le_of_lt hCd)
      _ = Cd := by ring
  have hq1_bound : |deriv (fun t' => DiplomPhysical.Pullback.HalfLineResponse.outwardY
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
      (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
      (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t') t| ≤ Cq := by
    obtain ⟨d, hd, hb⟩ := (hq t).2 ξ hξ.le
    rw [hd.deriv]
    have he : Real.exp (-lamq * ξ) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hlamq, hξ]
    calc |d| ≤ Cq * Real.exp (-lamq * ξ) := by simpa only [abs_of_nonneg hξ.le] using hb
      _ ≤ Cq * 1 := mul_le_mul_of_nonneg_left he (le_of_lt hCq)
      _ = Cq := by ring
  have hV_bound : |(fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
      DiplomPhysical.Pullback.JointVariation.strip (1 + ε * ξ / (P.x0 t - 1), t))
      (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)| ≤ Cv * (2 * M / c ^ 2 + 1) := by
    have hden0 : P.x0 t - 1 < 0 := by linarith [(i.h.geometry.interface_inside t).2]
    have hmem : (1 + ε * ξ / (P.x0 t - 1), t) ∈ strip := by
      have hz := DiplomPhysical.Pullback.Rev29.z_mem_right (P := P) (φm := φm) (φp := φp)
        (p₀ := p₀) (E := E) i hX
      have hzeq : 1 + ε * ξ / (P.x0 t - 1) = (P.x0 t + ε * ξ - 1) / (P.x0 t - 1) := by
        field_simp [hden0.ne]
        ring
      refine ⟨?_, trivial⟩
      rw [hzeq]
      exact ⟨hz.1.le, hz.2.le⟩
    have h := hCv _ hmem
    have hv : ‖(-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, (1 : ℝ))‖ ≤ 2 * M / c ^ 2 + 1 := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_one]
      have hden : 0 < (P.x0 t - 1) ^ 2 := sq_pos_of_ne_zero hden0.ne
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have hnum : |-(ε * ξ) * deriv P.x0 t| ≤ 2 * M := by
        rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hε.le hξ.le)]
        exact mul_le_mul hsξ2 hx0M (abs_nonneg _) (by norm_num)
      have hden' : c ^ 2 ≤ (P.x0 t - 1) ^ 2 := by
        have h1 : 0 ≤ (1 - P.x0 t - c) * (1 - P.x0 t + c) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [show (P.x0 t - 1) ^ 2 - c ^ 2 = (1 - P.x0 t - c) * (1 - P.x0 t + c) by ring]
      have hv1 : |-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2| ≤ 2 * M / c ^ 2 := by
        rw [abs_div, abs_of_pos hden]
        calc |-(ε * ξ) * deriv P.x0 t| / (P.x0 t - 1) ^ 2
            ≤ (2 * M) / (P.x0 t - 1) ^ 2 := div_le_div_of_nonneg_right hnum hden.le
          _ ≤ (2 * M) / c ^ 2 := div_le_div_of_nonneg_left (by positivity) hc2 hden'
      have hdiv0 : 0 ≤ 2 * M / c ^ 2 := div_nonneg (mul_nonneg (by norm_num) hM.le) hc2.le
      exact max_le (hv1.trans (le_add_of_nonneg_right zero_le_one))
        (le_add_of_nonneg_left hdiv0)
    calc |(fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
          DiplomPhysical.Pullback.JointVariation.strip (1 + ε * ξ / (P.x0 t - 1), t))
          (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)|
        = ‖(fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
            DiplomPhysical.Pullback.JointVariation.strip (1 + ε * ξ / (P.x0 t - 1), t))
            (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ ‖fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
            DiplomPhysical.Pullback.JointVariation.strip (1 + ε * ξ / (P.x0 t - 1), t)‖
          * ‖(-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cv * (2 * M / c ^ 2 + 1) := mul_le_mul h hv (norm_nonneg _) hCv0
  rw [show Diplom.Ut2 (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t ε
      = deriv (fun τ => Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ τ ε) t from rfl,
    hder]
  let A : ℝ := (fderivWithin ℝ (Function.uncurry φp) (rightClosed P.x0) (P.x0 t + ε * ξ, t)) (deriv P.x0 t, 1)
  let B : ℝ := deriv (fun s => Qp ξ s) t
  let C' : ℝ := (fderivWithin ℝ (DiplomPhysical.Pullback.A1RightTime.VRight P E φp)
      DiplomPhysical.Pullback.JointVariation.strip (1 + ε * ξ / (P.x0 t - 1), t))
      (-(ε * ξ) * deriv P.x0 t / (P.x0 t - 1) ^ 2, 1)
  let D : ℝ := deriv (fun t' => DiplomPhysical.Pullback.HalfLineResponse.outwardY
      (DiplomPhysical.Pullback.FirstMatch.layerA P.Ap P.x0 φp Qp)
      (DiplomPhysical.Pullback.FirstMatch.Hp P E φp Qp)
      (DiplomPhysical.Pullback.ProtoR12.dPlus P φm φp Qm Qp E) ξ t') t
  change |A + B + ε * (C' + D)| ≤ C
  have hA : |A| ≤ Cphi * (M + 1) := by simpa only [A] using hphi_bound
  have hB : |B| ≤ Cd := by simpa only [B] using hq0_bound
  have hC' : |C'| ≤ Cv * (2 * M / c ^ 2 + 1) := by simpa only [C'] using hV_bound
  have hD : |D| ≤ Cq := by simpa only [D] using hq1_bound
  have htri : |A + B + ε * (C' + D)| ≤ |A| + |B| + ε * (|C'| + |D|) := by
    have h1 := abs_add_le (A + B) (ε * (C' + D))
    have h2 := abs_add_le A B
    have h3 := abs_add_le C' D
    have h4 : |ε * (C' + D)| = ε * |C' + D| := by rw [abs_mul, abs_of_pos hε]
    have h5 : ε * |C' + D| ≤ ε * (|C'| + |D|) :=
      mul_le_mul_of_nonneg_left h3 hε.le
    linarith
  calc |A + B + ε * (C' + D)| ≤ |A| + |B| + ε * (|C'| + |D|) := htri
    _ ≤ Cphi * (M + 1) + Cd + ε * (Cv * (2 * M / c ^ 2 + 1) + Cq) := by
        have hvv := mul_le_mul_of_nonneg_left (add_le_add hC' hD) hε.le
        linarith
    _ ≤ Cphi * (M + 1) + Cd + E * (Cv * (2 * M / c ^ 2 + 1) + Cq) := by
        have hcoef : 0 ≤ Cv * (2 * M / c ^ 2 + 1) + Cq := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hεE hcoef]
    _ = C := by dsimp only [C]; ring
end DiplomPhysical.Pullback.Rev117Ut2
