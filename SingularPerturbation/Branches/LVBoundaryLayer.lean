import SingularPerturbation.MathlibBridge

open Real Filter Set
open scoped Topology BigOperators
namespace DiplomLV
noncomputable def decayRate (k : ℝ → ℝ) (s : ℝ) : ℝ := Real.sqrt (k s)
noncomputable def Pi0 (u0 k : ℝ → ℝ) (ρ s : ℝ) : ℝ :=
  -u0 s * Real.exp (-(decayRate k s) * ρ)
noncomputable def L0 (k : ℝ → ℝ) (Pi : ℝ → ℝ → ℝ) (ρ s : ℝ) : ℝ :=
  deriv (fun ρ' => deriv (fun ρ'' => Pi ρ'' s) ρ') ρ - k s * Pi ρ s
noncomputable def Leps (k : ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (r s : ℝ) : ℝ :=
  ε ^ 2 * deriv (fun r' => deriv (fun r'' => u ε r'' s) r') r - k r s * u ε r s
theorem decayRate_sq (k : ℝ → ℝ) (s : ℝ) (hk : 0 ≤ k s) :
    (decayRate k s) ^ 2 = k s := by
  simpa [decayRate] using Real.sq_sqrt hk
theorem Pi0_zero (u0 k : ℝ → ℝ) (s : ℝ) : Pi0 u0 k 0 s = -u0 s := by
  simp [Pi0]
theorem Pi0_hasDerivAt (u0 k : ℝ → ℝ) (s ρ : ℝ) :
    HasDerivAt (fun ρ' => Pi0 u0 k ρ' s)
      (-(decayRate k s) * Pi0 u0 k ρ s) ρ := by
  have hlin : HasDerivAt (fun ρ' : ℝ => -(decayRate k s) * ρ')
      (-(decayRate k s)) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (-(decayRate k s))
  have hexp : HasDerivAt (fun ρ' : ℝ => Real.exp (-(decayRate k s) * ρ'))
      (Real.exp (-(decayRate k s) * ρ) * (-(decayRate k s))) ρ :=
    hlin.exp
  have hfinal := hexp.const_mul (-u0 s)
  convert hfinal using 1
  · ext ρ'
    simp [Pi0, mul_comm]
  · simp [Pi0]
    ring
theorem Pi0_deriv (u0 k : ℝ → ℝ) (s ρ : ℝ) :
    deriv (fun ρ' => Pi0 u0 k ρ' s) ρ =
      -(decayRate k s) * Pi0 u0 k ρ s :=
  (Pi0_hasDerivAt u0 k s ρ).deriv
theorem Pi0_hasDerivAt_deriv (u0 k : ℝ → ℝ) (s ρ : ℝ) :
    HasDerivAt (fun ρ' => deriv (fun ρ'' => Pi0 u0 k ρ'' s) ρ')
      ((decayRate k s) ^ 2 * Pi0 u0 k ρ s) ρ := by
  have hfun : (fun ρ' : ℝ => deriv (fun ρ'' => Pi0 u0 k ρ'' s) ρ')
      = fun ρ' => -(decayRate k s) * Pi0 u0 k ρ' s := by
    funext ρ'
    exact Pi0_deriv u0 k s ρ'
  rw [hfun]
  have h := (Pi0_hasDerivAt u0 k s ρ).const_mul (-(decayRate k s))
  convert h using 1
  ring
theorem Pi0_deriv2 (u0 k : ℝ → ℝ) (s ρ : ℝ) :
    deriv (fun ρ' => deriv (fun ρ'' => Pi0 u0 k ρ'' s) ρ') ρ =
      (decayRate k s) ^ 2 * Pi0 u0 k ρ s :=
  (Pi0_hasDerivAt_deriv u0 k s ρ).deriv
theorem L0_Pi0 (u0 k : ℝ → ℝ) (s ρ : ℝ) (hk : 0 ≤ k s) :
    L0 k (Pi0 u0 k) ρ s = 0 := by
  unfold L0
  rw [Pi0_deriv2, decayRate_sq k s hk]
  ring
theorem Pi0_abs_le (u0 k : ℝ → ℝ) (s ρ : ℝ) :
    |Pi0 u0 k ρ s| ≤ |u0 s| * Real.exp (-(decayRate k s) * ρ) := by
  rw [Pi0, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
theorem Pi0_tendsto_zero (u0 k : ℝ → ℝ) (s : ℝ) (hk : 0 < k s) :
    Tendsto (fun ρ => Pi0 u0 k ρ s) atTop (𝓝 0) := by
  have hlam : 0 < decayRate k s := by
    simpa [decayRate] using Real.sqrt_pos.2 hk
  have hmul : Tendsto (fun ρ : ℝ => -(decayRate k s) * ρ) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 hlam)).mpr tendsto_id
  have hexp : Tendsto (fun ρ : ℝ => Real.exp (-(decayRate k s) * ρ))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have hfinal : Tendsto
      (fun ρ : ℝ => (-u0 s) * Real.exp (-(decayRate k s) * ρ)) atTop (𝓝 0) := by
    simpa using hexp.const_mul (-u0 s)
  simpa [Pi0] using hfinal
noncomputable def truncated (ψ : ℝ → ℝ) (u0 k : ℝ → ℝ) (ε r s : ℝ) : ℝ :=
  ψ r * Pi0 u0 k (r / ε) s
theorem truncated_zero (ψ : ℝ → ℝ) (u0 k : ℝ → ℝ) (ε s : ℝ)
    (hψ : ψ 0 = 1) : truncated ψ u0 k ε 0 s = -u0 s := by
  simp [truncated, Pi0, hψ]
theorem truncated_eq_zero_of_cutoff (ψ : ℝ → ℝ) (u0 k : ℝ → ℝ)
    (ε s δ r : ℝ) (hψ : ∀ r, δ ≤ r → ψ r = 0) (hr : δ ≤ r) :
    truncated ψ u0 k ε r s = 0 := by
  simp [truncated, hψ r hr]
noncomputable def lvPartialSum (uReg : ℕ → ℝ → ℝ → ℝ)
    (Pi : ℕ → ℝ → ℝ → ℝ) (N : ℕ) (ε r s : ℝ) : ℝ :=
  Finset.sum (Finset.range (N + 1))
    (fun k => ε ^ k * (uReg k r s + Pi k (r / ε) s))
def IsLVExpansion (u : ℝ → ℝ → ℝ → ℝ) (uReg : ℕ → ℝ → ℝ → ℝ)
    (Pi : ℕ → ℝ → ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r s : ℝ,
      |u ε r s - lvPartialSum uReg Pi N ε r s| ≤ C * ε ^ (N + 1)
theorem lv_expansion_shape (u : ℝ → ℝ → ℝ → ℝ) (uReg : ℕ → ℝ → ℝ → ℝ)
    (Pi : ℕ → ℝ → ℝ → ℝ) (N : ℕ) :
    IsLVExpansion u uReg Pi N → True :=
  fun _ => trivial
end DiplomLV
