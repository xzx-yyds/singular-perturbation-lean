import SingularPerturbation.MathlibBridge

open Real Filter Set
open scoped Topology
namespace DiplomLVOneDim
noncomputable def layer (k f ε x : ℝ) : ℝ :=
  -(f / k) * Real.exp (-(Real.sqrt k / ε) * x)
noncomputable def uEps (k f ε x : ℝ) : ℝ :=
  f / k + layer k f ε x
theorem layer_zero (k f ε : ℝ) : layer k f ε 0 = -(f / k) := by
  simp [layer]
theorem uEps_zero (k f ε : ℝ) : uEps k f ε 0 = 0 := by
  simp [uEps, layer]
theorem layer_hasDerivAt (k f ε x : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) :
    HasDerivAt (layer k f ε) (-(Real.sqrt k / ε) * layer k f ε x) x := by
  have hlin : HasDerivAt (fun y : ℝ => -(Real.sqrt k / ε) * y)
      (-(Real.sqrt k / ε)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(Real.sqrt k / ε))
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(Real.sqrt k / ε) * y))
      (Real.exp (-(Real.sqrt k / ε) * x) * (-(Real.sqrt k / ε))) x :=
    hlin.exp
  have hfinal := hexp.const_mul (-(f / k))
  convert hfinal using 1
  · ext y
    simp [layer]
  · simp [layer]
    field_simp [hk, hε]
theorem layer_hasDerivAt_deriv (k f ε x : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) :
    HasDerivAt (fun y => deriv (layer k f ε) y)
      ((Real.sqrt k / ε) ^ 2 * layer k f ε x) x := by
  have hfun : (fun y : ℝ => deriv (layer k f ε) y)
      = fun y => -(Real.sqrt k / ε) * layer k f ε y := by
    funext y
    exact (layer_hasDerivAt k f ε y hk hε).deriv
  rw [hfun]
  have h := (layer_hasDerivAt k f ε x hk hε).const_mul (-(Real.sqrt k / ε))
  convert h using 1
  ring_nf
theorem uEps_deriv (k f ε x : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) :
    deriv (uEps k f ε) x = -(Real.sqrt k / ε) * layer k f ε x := by
  have hconst : HasDerivAt (fun _ : ℝ => f / k) 0 x :=
    hasDerivAt_const (x := x) (c := f / k)
  have h := hconst.add (layer_hasDerivAt k f ε x hk hε)
  have h' : HasDerivAt (uEps k f ε) (0 + (-(Real.sqrt k / ε) * layer k f ε x)) x := by
    convert h using 1
    ext y
    simp [uEps]
  simpa using h'.deriv
theorem uEps_deriv2 (k f ε x : ℝ) (hk : k ≠ 0) (hε : ε ≠ 0) :
    deriv (fun y => deriv (uEps k f ε) y) x =
      (Real.sqrt k / ε) ^ 2 * layer k f ε x := by
  have hfun : (fun y : ℝ => deriv (uEps k f ε) y)
      = fun y => -(Real.sqrt k / ε) * layer k f ε y := by
    funext y
    exact uEps_deriv k f ε y hk hε
  rw [hfun]
  have h := (layer_hasDerivAt k f ε x hk hε).const_mul (-(Real.sqrt k / ε))
  convert h.deriv using 1
  ring_nf
theorem uEps_solves (k f ε x : ℝ) (hk : 0 < k) (hε : ε ≠ 0) :
    ε ^ 2 * deriv (fun y => deriv (uEps k f ε) y) x
      - k * uEps k f ε x = -f := by
  rw [uEps_deriv2 k f ε x (ne_of_gt hk) hε]
  have hsq : ε ^ 2 * (Real.sqrt k / ε) ^ 2 = k := by
    field_simp [hε]
    rw [Real.sq_sqrt (le_of_lt hk)]
  calc
    ε ^ 2 * ((Real.sqrt k / ε) ^ 2 * layer k f ε x) - k * uEps k f ε x
        = (ε ^ 2 * (Real.sqrt k / ε) ^ 2) * layer k f ε x
            - k * (f / k + layer k f ε x) := by
          simp [uEps]
          ring_nf
    _ = k * layer k f ε x - k * (f / k) - k * layer k f ε x := by
          rw [hsq]
          ring_nf
    _ = -f := by
          field_simp [ne_of_gt hk]
          ring_nf
theorem layer_abs_le (k f ε x : ℝ) :
    |layer k f ε x| ≤ |f / k| * Real.exp (-(Real.sqrt k / ε) * x) := by
  rw [layer, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
theorem uEps_abs_error (k f ε x : ℝ) :
    |uEps k f ε x - f / k|
      ≤ |f / k| * Real.exp (-(Real.sqrt k / ε) * x) := by
  have h : uEps k f ε x - f / k = layer k f ε x := by
    simp [uEps]
  rw [h]
  exact layer_abs_le k f ε x
theorem uEps_tendsto (k f ε : ℝ) (hk : 0 < k) (hε : 0 < ε) :
    Tendsto (uEps k f ε) atTop (𝓝 (f / k)) := by
  have hlam : 0 < Real.sqrt k / ε := div_pos (Real.sqrt_pos.2 hk) hε
  have hmul : Tendsto (fun x : ℝ => -(Real.sqrt k / ε) * x) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 hlam)).mpr tendsto_id
  have hexp : Tendsto (fun x : ℝ => Real.exp (-(Real.sqrt k / ε) * x))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have hlayer : Tendsto (layer k f ε) atTop (𝓝 0) := by
    have h := hexp.const_mul (-(f / k))
    convert h using 1
    ext x
    simp [layer]
    ring_nf
  have hconst : Tendsto (fun _ : ℝ => f / k) atTop (𝓝 (f / k)) := tendsto_const_nhds
  have h := hconst.add hlayer
  convert h using 1
  · ext x
    simp [uEps]
  · simp
end DiplomLVOneDim
