import SingularPerturbation.MathlibBridge

open Real Filter
open scoped Topology
namespace DiplomP2f
noncomputable def bernoulliSol (ε y0 x : ℝ) : ℝ :=
  ((1 / y0 - ε) * Real.exp (x / ε) + ε)⁻¹
theorem bernoulliSol_zero (ε y0 : ℝ) (hy0 : y0 ≠ 0) :
    bernoulliSol ε y0 0 = y0 := by
  unfold bernoulliSol
  simp only [zero_div, Real.exp_zero, mul_one]
  field_simp [hy0]
  ring
theorem bernoulliSol_solves (ε y0 x : ℝ) (hε : ε ≠ 0) (hy0 : y0 ≠ 0)
    (hD : (1 / y0 - ε) * Real.exp (x / ε) + ε ≠ 0) :
    ε * deriv (fun x : ℝ => bernoulliSol ε y0 x) x
      = -bernoulliSol ε y0 x + ε * bernoulliSol ε y0 x ^ 2 := by
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (x / ε)) (Real.exp (x / ε) * (1 / ε)) x := by
    have hlin : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) x := by
      simpa using (hasDerivAt_id x).div_const ε
    exact hlin.exp
  have hDd : HasDerivAt (fun x : ℝ => (1 / y0 - ε) * Real.exp (x / ε) + ε)
      ((1 / y0 - ε) * (Real.exp (x / ε) * (1 / ε))) x :=
    (hexp.const_mul _).add_const ε
  have hInv : HasDerivAt (fun x : ℝ => bernoulliSol ε y0 x)
      (-((1 / y0 - ε) * (Real.exp (x / ε) * (1 / ε)))
        / ((1 / y0 - ε) * Real.exp (x / ε) + ε) ^ 2) x := by
    unfold bernoulliSol
    exact hDd.inv hD
  rw [hInv.deriv]
  unfold bernoulliSol
  field_simp [hε, hy0, hD]
  ring
theorem bernoulliSol_tendsto {x y0 : ℝ} (hx : 0 < x) (hy0 : y0 ≠ 0) :
    Tendsto (fun ε : ℝ => bernoulliSol ε y0 x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc0 : (1 / y0) ≠ 0 := one_div_ne_zero hy0
  have heps : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hexp : Tendsto (fun ε : ℝ => Real.exp (x / ε)) (𝓝[>] (0 : ℝ)) atTop := by
    have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hxm : Tendsto (fun ε : ℝ => x * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.Tendsto.const_mul_atTop hx hinv
    have : Tendsto (fun ε : ℝ => x / ε) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using hxm
    exact Real.tendsto_exp_atTop.comp this
  have hcoef : Tendsto (fun ε : ℝ => 1 / y0 - ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 / y0)) := by
    simpa using (tendsto_const_nhds (x := 1 / y0) (f := 𝓝[>] (0 : ℝ))).sub heps
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  ·
    have hcoef2 : Tendsto (fun ε : ℝ => ε - 1 / y0) (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / y0))) := by
      simpa using heps.sub (tendsto_const_nhds (x := 1 / y0) (f := 𝓝[>] (0 : ℝ)))
    have hbase : Tendsto (fun ε : ℝ => (-(1 / y0) / 2) * Real.exp (x / ε)) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) hexp
    have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -(1 / y0) / 2 ≤ ε - 1 / y0 :=
      hcoef2.eventually (Ici_mem_nhds (by linarith : -(1 / y0) / 2 < -(1 / y0)))
    have hprod2 : Tendsto (fun ε : ℝ => (ε - 1 / y0) * Real.exp (x / ε)) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.tendsto_atTop_mono' _
        (hle.mono fun ε h => mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) hbase
    have hD : Tendsto (fun ε : ℝ => (1 / y0 - ε) * Real.exp (x / ε) + ε) (𝓝[>] (0 : ℝ)) atBot := by
      have hnegD : Tendsto (fun ε : ℝ => -((ε - 1 / y0) * Real.exp (x / ε)) + ε)
          (𝓝[>] (0 : ℝ)) atBot :=
        (tendsto_neg_atBot_iff.mpr hprod2).atBot_add heps
      have hfun : (fun ε : ℝ => -((ε - 1 / y0) * Real.exp (x / ε)) + ε)
          = fun ε : ℝ => (1 / y0 - ε) * Real.exp (x / ε) + ε := by
        funext ε
        ring
      rw [hfun] at hnegD
      exact hnegD
    have hDtop : Tendsto (fun ε : ℝ => -((1 / y0 - ε) * Real.exp (x / ε) + ε))
        (𝓝[>] (0 : ℝ)) atTop := by
      have hnegMono : Tendsto (fun x : ℝ => -x) atBot atTop :=
        tendsto_neg_atTop_iff.mpr tendsto_id
      simpa [Function.comp_def] using hnegMono.comp hD
    have hinvD := hDtop.inv_tendsto_atTop
    have hy : (fun ε : ℝ => bernoulliSol ε y0 x)
        = fun ε => -(-((1 / y0 - ε) * Real.exp (x / ε) + ε))⁻¹ := by
      funext ε
      simp only [bernoulliSol, inv_neg]
      ring
    rw [hy]
    simpa using hinvD.neg
  ·
    have hbase : Tendsto (fun ε : ℝ => (1 / y0 / 2) * Real.exp (x / ε)) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) hexp
    have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 / y0 / 2 ≤ 1 / y0 - ε :=
      hcoef.eventually (Ici_mem_nhds (by linarith : 1 / y0 / 2 < 1 / y0))
    have hprod : Tendsto (fun ε : ℝ => (1 / y0 - ε) * Real.exp (x / ε)) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.tendsto_atTop_mono' _
        (hle.mono fun ε h => mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) hbase
    have hD : Tendsto (fun ε : ℝ => (1 / y0 - ε) * Real.exp (x / ε) + ε) (𝓝[>] (0 : ℝ)) atTop :=
      hprod.atTop_add heps
    have hinvD := hD.inv_tendsto_atTop
    have hfun : (fun ε : ℝ => bernoulliSol ε y0 x)
        = (fun ε : ℝ => (1 / y0 - ε) * Real.exp (x / ε) + ε)⁻¹ := by
      funext ε
      simp [bernoulliSol]
    rw [hfun]
    exact hinvD
end DiplomP2f
