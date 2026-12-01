import SingularPerturbation.FirstOrder.Rev100CUDiff
import SingularPerturbation.FirstOrder.Rev101FP
import SingularPerturbation.FirstOrder.Rev112BGroup
import SingularPerturbation.FirstOrder.Rev114Scalar
import SingularPerturbation.FirstOrder.Rev91V1
import SingularPerturbation.FirstOrder.Rev97OuterHessian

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
open DiplomPhysical.Pullback.Rev98JcCompare
namespace DiplomPhysical.Pullback.Rev114BUniform
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem B_uniform_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 < s → s ≤ ε →
        |s * (P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
                * LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
              + P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
              - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                  (P.x0 t + s * ξ) t s
                * deriv (fun x => φp x t) (P.x0 t + s * ξ)
              - P.fp (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
                  (P.x0 t + s * ξ) t s)| ≤ C * s ^ 2 := by
  obtain ⟨Cg, κ, hCg, hκ, hgap⟩ := Rev97OuterHessian.layer_coeff_gap (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨K, hK0, hK⟩ := Rev97OuterHessian.outer_slope_gap (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  obtain ⟨Bp, hBp0, hBp⟩ := Rev96G2SecondOrder.poly_exp_bound hκ
  obtain ⟨M, hM0, hGR⟩ := ProtoR39.GR_bound (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  obtain ⟨CA, hCA0, εA, hεA, hεAE, hmixA⟩ := Rev100CUDiff.mixed_term_actual_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨Cf, hCf0, εf, hεf, hεfE, hmixf⟩ := Rev101FP.mixed_term_fp_actual_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨CdA, hCdA0, εdA, hεdA, hεdAE, hdelA⟩ := Rev113DeltaCoeff.delta_coeff_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hsm P.Ap i.hAp i.pAp
  obtain ⟨Cdf, hCdf0, εdf, hεdf, hεdfE, hdelf⟩ := Rev113DeltaCoeff.delta_coeff_bound
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hsm P.fp i.hfp i.pfp
  have hd_bound : ∀ t : ℝ,
      |LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t| ≤ M := by
    intro t
    have h1 : (1 : ℝ) ∈ ParameterDerivativeContract.spatialInterval := by
      simp only [ParameterDerivativeContract.spatialInterval]
      exact ⟨by norm_num, by norm_num⟩
    have h := hGR 1 h1 t
    rw [show -(ProtoR39.FR P φp 1 t / ProtoR39.AR P φp 1 t)
        = (-(ProtoR39.FR P φp 1 t)) / ProtoR39.AR P φp 1 t by ring] at h
    have hfirst : |-(ProtoR39.FR P φp 1 t) / ProtoR39.AR P φp 1 t| ≤ M :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) h
    rwa [Rev91.slope_eq_FR_AR] at hfirst
  let C : ℝ := Cg * K * Bp + CA * (M + 2 * K) + Cf + CdA * (M + 2 * K) + Cdf
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC0, min (min εA εf) (min εdA εdf), by positivity, ?_, ?_⟩
  · exact (min_le_left (min εA εf) (min εdA εdf)).trans ((min_le_left εA εf).trans hεAE)
  · intro t ε ξ s hε hεε hξ hX hs hse
    have hεA' : ε ≤ εA := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hεf' : ε ≤ εf := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hεdA' : ε ≤ εdA := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεdf' : ε ≤ εdf := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hseA : s ≤ εA := hse.trans hεA'
    have hsef : s ≤ εf := hse.trans hεf'
    have hsedA : s ≤ εdA := hse.trans hεdA'
    have hsedf : s ≤ εdf := hse.trans hεdf'
    have hsξle : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    have hXs : P.x0 t + s * ξ < 1 := by linarith
    let a : ℝ := P.x0 t
    let X : ℝ := a + s * ξ
    let p : ℝ := φp X t
    let e : ℝ := φp a t
    let qq : ℝ := Qp ξ t
    let d : ℝ := LayerSourceJet.slope P.Ap P.fp (φp a t) a t
    let dX : ℝ := deriv (fun x => φp x t) X
    let A0 : ℝ := P.Ap (e + qq) a t 0
    let f0 : ℝ := P.fp (e + qq) a t 0
    let As : ℝ := P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s) X t s
    let fs : ℝ := P.fp (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s) X t s
    let Aphi : ℝ := P.Ap (φp a t) a t 0
    let fphi : ℝ := P.fp (φp a t) a t 0
    let AX0 : ℝ := P.Ap (p + qq) X t 0
    let fX0 : ℝ := P.fp (p + qq) X t 0
    let App : ℝ := P.Ap p X t 0
    let fpp : ℝ := P.fp p X t 0
    have hBg := Rev112BGroup.B_group (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i t ξ s hξ hs hXs
    have hgap' := hgap t ξ hξ
    have hJ_Aa : |A0 - Aphi| ≤ Cg * Real.exp (-κ * ξ) := by
      simpa only [A0, Aphi, Rev95G2Residual.A0, Rev97OuterHessian.Aphi] using hgap'.1
    have hJ_fa : |f0 - fphi| ≤ Cg * Real.exp (-κ * ξ) := by
      simpa only [f0, fphi, Rev97OuterHessian.fphi] using hgap'.2
    have hdX_gap : |d - dX| ≤ K * (s * ξ) := by
      simpa only [d, dX, a, X] using hK t ε ξ s hε hξ hX hs hse
    have hdX_abs : |dX| ≤ M + 2 * K := by
      have hd : |d| ≤ M := by simpa only [d, a] using hd_bound t
      have hx0 : -1 < P.x0 t := (i.h.geometry.interface_inside t).1
      have hsξ2 : s * ξ ≤ 2 := by linarith
      have habs : |d - (d - dX)| ≤ |d| + |d - dX| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le d (-(d - dX))
      calc |dX| = |d - (d - dX)| := by ring_nf
        _ ≤ |d| + |d - dX| := habs
        _ ≤ M + K * (s * ξ) := add_le_add hd hdX_gap
        _ ≤ M + 2 * K := by nlinarith [hK0, mul_le_mul_of_nonneg_left hsξ2 hK0]
    have hxi_exp : ξ * Real.exp (-κ * ξ) ≤ Bp := by
      have h1 : ξ ≤ 1 + ξ := by linarith
      have he : 0 ≤ Real.exp (-κ * ξ) := (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_right h1 he).trans (hBp ξ hξ.le)
    have hmixA' : |s * ((AX0 - App) - (A0 - Aphi))| ≤ CA * s ^ 2 := by
      simpa only [AX0, App, A0, Aphi, p, e, qq, a, X, Rev98JcCompare.Jc] using
        hmixA t ε ξ s hε hεA' hξ hX hs hse hseA
    have hmixf' : |s * ((fX0 - fpp) - (f0 - fphi))| ≤ Cf * s ^ 2 := by
      simpa only [fX0, fpp, f0, fphi, p, e, qq, a, X, Rev98JcCompare.Jc] using
        hmixf t ε ξ s hε hεf' hξ hX hs hse hsef
    have hdelA' : |As - AX0| ≤ CdA * s := by
      simpa only [As, AX0, p, qq, a, X, RegularData.full] using
        hdelA t ε ξ s hε hεdA' hξ hX hs hse
    have hdelf' : |fs - fX0| ≤ Cdf * s := by
      simpa only [fs, fX0, p, qq, a, X, RegularData.full] using
        hdelf t ε ξ s hε hεdf' hξ hX hs hse
    have hAphi_eq : Rev97OuterHessian.Aphi P φp t = Aphi := rfl
    have hfphi_eq : Rev97OuterHessian.fphi P φp t = fphi := rfl
    rw [hAphi_eq, hfphi_eq] at hBg
    have hB_expr : A0 * d + f0 - As * dX - fs
        = (A0 - Aphi) * (d - dX) - ((AX0 - App) - (A0 - Aphi)) * dX
          - ((fX0 - fpp) - (f0 - fphi)) - (As - AX0) * dX - (fs - fX0) := by
      simpa only [a, X, p, e, qq, d, dX, A0, f0, As, fs, Aphi, fphi, AX0, fX0, App, fpp]
        using hBg
    let T1 : ℝ := s * ((A0 - Aphi) * (d - dX))
    let T2 : ℝ := s * ((AX0 - App) - (A0 - Aphi)) * dX
    let T3 : ℝ := s * ((fX0 - fpp) - (f0 - fphi))
    let T4 : ℝ := s * (As - AX0) * dX
    let T5 : ℝ := s * (fs - fX0)
    have hT1 : |T1| ≤ (Cg * K * Bp) * s ^ 2 := by
      dsimp only [T1]
      rw [abs_mul, abs_mul, abs_of_pos hs]
      calc s * (|A0 - Aphi| * |d - dX|)
          ≤ s * ((Cg * Real.exp (-κ * ξ)) * (K * (s * ξ))) := by
            have hmono : |A0 - Aphi| * |d - dX| ≤
                (Cg * Real.exp (-κ * ξ)) * (K * (s * ξ)) :=
              mul_le_mul hJ_Aa hdX_gap (abs_nonneg _) (mul_nonneg hCg (Real.exp_pos _).le)
            exact mul_le_mul_of_nonneg_left hmono hs.le
        _ = (Cg * K) * s ^ 2 * (ξ * Real.exp (-κ * ξ)) := by ring
        _ ≤ (Cg * K) * s ^ 2 * Bp := by
            exact mul_le_mul_of_nonneg_left hxi_exp (by positivity)
        _ = (Cg * K * Bp) * s ^ 2 := by ring
    have hT2 : |T2| ≤ (CA * (M + 2 * K)) * s ^ 2 := by
      dsimp only [T2]
      calc |s * ((AX0 - App) - (A0 - Aphi)) * dX|
          = |s * ((AX0 - App) - (A0 - Aphi))| * |dX| := by rw [abs_mul]
        _ ≤ (CA * s ^ 2) * (M + 2 * K) :=
            mul_le_mul hmixA' hdX_abs (abs_nonneg _) (by positivity)
        _ = (CA * (M + 2 * K)) * s ^ 2 := by ring
    have hT3 : |T3| ≤ Cf * s ^ 2 := by
      dsimp only [T3]
      simpa only using hmixf'
    have hT4 : |T4| ≤ (CdA * (M + 2 * K)) * s ^ 2 := by
      dsimp only [T4]
      calc |s * (As - AX0) * dX|
          = |s * (As - AX0)| * |dX| := by rw [abs_mul]
        _ = (s * |As - AX0|) * |dX| := by rw [abs_mul, abs_of_pos hs]
        _ ≤ (s * (CdA * s)) * (M + 2 * K) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdelA' hs.le) hdX_abs (abs_nonneg _) (by positivity)
        _ = (CdA * (M + 2 * K)) * s ^ 2 := by ring
    have hT5 : |T5| ≤ Cdf * s ^ 2 := by
      dsimp only [T5]
      calc |s * (fs - fX0)| = s * |fs - fX0| := by rw [abs_mul, abs_of_pos hs]
        _ ≤ s * (Cdf * s) := mul_le_mul_of_nonneg_left hdelf' hs.le
        _ = Cdf * s ^ 2 := by ring
    have hfive := DiplomPhysical.Pullback.Rev114Scalar.five_abs_le T1 T2 T3 T4 T5 (Cg * K * Bp) (CA * (M + 2 * K)) Cf
      (CdA * (M + 2 * K)) Cdf s hT1 hT2 hT3 hT4 hT5
    have hgoal : s * (A0 * d + f0 - As * dX - fs) = T1 - T2 - T3 - T4 - T5 := by
      dsimp only [T1, T2, T3, T4, T5]
      rw [hB_expr]
      ring
    rw [show P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
          * LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
        + P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
        - P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s
          * deriv (fun x => φp x t) (P.x0 t + s * ξ)
        - P.fp (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s
        = A0 * d + f0 - As * dX - fs by
          dsimp only [A0, f0, As, fs, d, dX, a, X]]
    rw [hgoal]
    calc |T1 - T2 - T3 - T4 - T5|
        ≤ ((Cg * K * Bp) + CA * (M + 2 * K) + Cf + CdA * (M + 2 * K) + Cdf) * s ^ 2 := hfive
      _ = C * s ^ 2 := by dsimp only [C]
end DiplomPhysical.Pullback.Rev114BUniform
