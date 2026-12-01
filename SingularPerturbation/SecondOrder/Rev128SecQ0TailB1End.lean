import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1V

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
noncomputable def q0W (P : EquationData) (φm φp : Field) (side : Side) (t ξ p : ℝ) : ℝ :=
  outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p
noncomputable def q0Phi (P : EquationData) (φm φp : Field) (side : Side) (t : ℝ) : ℝ :=
  deriv (fun s => outer φm φp side (P.x0 s) s) t
noncomputable def q0At (P : EquationData) (φm φp : Field) (side : Side) (t ξ p : ℝ) : ℝ :=
  coefPair P side (q0W P φm φp side t ξ p, t)
noncomputable def q0Au (P : EquationData) (φm φp : Field) (side : Side) (t ξ p : ℝ) : ℝ :=
  coefPairU P side (q0W P φm φp side t ξ p, t)
noncomputable def q0Wxi (P : EquationData) (φm φp : Field) (side : Side) (p t ξ : ℝ) : ℝ :=
  q0T P φm φp side p ξ t * q0At P φm φp side t ξ p + q0R P φm φp side p ξ t
noncomputable def q0DA (P : EquationData) (φm φp : Field) (side : Side) (t ξ p : ℝ) : ℝ :=
  (q0Phi P φm φp side t + q0T P φm φp side p ξ t) * q0Au P φm φp side t ξ p
    + coefPairT P side (q0W P φm φp side t ξ p, t)
noncomputable def q0DAu (P : EquationData) (φm φp : Field) (side : Side) (t ξ p : ℝ) : ℝ :=
  (q0Phi P φm φp side t + q0T P φm φp side p ξ t) * coefPairUU P side (q0W P φm φp side t ξ p, t)
    + coefPairUT P side (q0W P φm φp side t ξ p, t)
noncomputable def q0Dv (P : EquationData) (φm φp : Field) (side : Side) (p t ξ : ℝ) : ℝ :=
  ((q0Wxi P φm φp side p t ξ * familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p
      - familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
        * q0Wxi P φm φp side p t 0)
    / (familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) ^ 2)
theorem familyP_Q0cand_hasDerivAt_t' (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => familyP (Q0cand P φm φp side) ξ s p) (q0Dv P φm φp side p t ξ) t :=
  familyP_Q0cand_hasDerivAt_t i side hlo hhi hξ
theorem q0Wxi_eq (P : EquationData) (φm φp : Field) (side : Side) (p t ξ : ℝ) :
    q0Wxi P φm φp side p t ξ
      = q0T P φm φp side p ξ t
          * coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p, t)
        + q0R P φm φp side p ξ t := rfl
theorem familyXi_familyP_hasDerivAt_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ s p)
      (q0DA P φm φp side t ξ p * familyP (Q0cand P φm φp side) ξ t p
        + q0At P φm φp side t ξ p * q0Dv P φm φp side p t ξ) t := by
  have htube : traceM P φm t < p ∧ p < traceP P φp t := ⟨hlo, hhi⟩
  have hamp : q0W P φm φp side t ξ p ∈ Ioo P.stateLo P.stateHi := Q0cand_amp_mem i hlo hhi hξ
  have hφ' : HasDerivAt (fun s => outer φm φp side (P.x0 s) s)
      (q0Phi P φm φp side t) t :=
    ((outer_trace_contDiff i side).differentiable (by norm_num) t).hasDerivAt
  have hQ0 : HasDerivAt (fun s => Q0cand P φm φp side ξ s p) (q0T P φm φp side p ξ t) t :=
    Q0_sliceT_hasDerivAt i side hξ htube
  have hcurve : HasDerivAt
      (fun s => outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p)
      (q0Phi P φm φp side t + q0T P φm φp side p ξ t) t := hφ'.add hQ0
  have hA : HasDerivAt
      (fun s => coefPair P side (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s))
      (q0DA P φm φp side t ξ p) t := by
    have h := coefSlice_hasDerivAt_gen i side
      (w := fun s => outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p)
      (w' := q0Phi P φm φp side t + q0T P φm φp side p ξ t) hamp hcurve
    have hAe : derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        = coefPairU P side (q0W P φm φp side t ξ p, t) :=
      (coefPairU_eq_derivWithin i side (Ioo_subset_Icc_self hamp) t).symm
    rw [hAe] at h
    have hev : (fun s => sideCoeff P side s
          (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p))
        =ᶠ[𝓝 t] (fun s => coefPair P side
          (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s)) := by
      filter_upwards [tube_eventually i hlo hhi] with s hs
      exact (coefPair_eq_sideCoeff P side
        (Ioo_subset_Icc_self (Q0cand_amp_mem i hs.1 hs.2 hξ))).symm
    have h2 := h.congr_of_eventuallyEq hev.symm
    simpa only [q0DA, q0W, q0Phi, q0Au] using h2
  have hv := familyP_Q0cand_hasDerivAt_t' i side hlo hhi hξ
  have hprod := hA.mul hv
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [tube_eventually i hlo hhi] with s hs
  show familyXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ s p
    = coefPair P side (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s)
      * familyP (Q0cand P φm φp side) ξ s p
  have hW := Ioo_subset_Icc_self (Q0cand_amp_mem i hs.1 hs.2 hξ)
  rw [familyXi_familyP_Q0cand i side s ⟨hs.1, hs.2⟩ hξ,
    ← sideCoeff_eq_sideA hW, ← coefPair_eq_sideCoeff P side hW]
theorem familyXiXi_familyP_hasDerivAt_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => familyXiXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ s p)
      (((q0DAu P φm φp side t ξ p * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
          + q0Au P φm φp side t ξ p * q0Wxi P φm φp side p t ξ)
        + (q0DA P φm φp side t ξ p * q0At P φm φp side t ξ p
            + q0At P φm φp side t ξ p * q0DA P φm φp side t ξ p))
        * familyP (Q0cand P φm φp side) ξ t p
      + (q0Au P φm φp side t ξ p * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
          + q0At P φm φp side t ξ p * q0At P φm φp side t ξ p)
        * q0Dv P φm φp side p t ξ) t := by
  have htube : traceM P φm t < p ∧ p < traceP P φp t := ⟨hlo, hhi⟩
  have hamp : q0W P φm φp side t ξ p ∈ Ioo P.stateLo P.stateHi := Q0cand_amp_mem i hlo hhi hξ
  have hφ' : HasDerivAt (fun s => outer φm φp side (P.x0 s) s)
      (q0Phi P φm φp side t) t :=
    ((outer_trace_contDiff i side).differentiable (by norm_num) t).hasDerivAt
  have hQ0 : HasDerivAt (fun s => Q0cand P φm φp side ξ s p) (q0T P φm φp side p ξ t) t :=
    Q0_sliceT_hasDerivAt i side hξ htube
  have hcurve : HasDerivAt
      (fun s => outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p)
      (q0Phi P φm φp side t + q0T P φm φp side p ξ t) t := hφ'.add hQ0
  have hAu : HasDerivAt
      (fun s => coefPairU P side (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s))
      (q0DAu P φm φp side t ξ p) t := by
    have h := coefSliceU_hasDerivAt i side
      (w := fun s => outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p)
      (w' := q0Phi P φm φp side t + q0T P φm φp side p ξ t) hamp hcurve
    simpa only [q0DAu, q0W, q0Phi] using h
  have hψ : HasDerivAt (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s p)
      (q0Wxi P φm φp side p t ξ) t := by
    have h := Q0xi_t_hasDerivAt i side hξ htube
    simpa only [q0Wxi, q0W, q0At, q0R] using h
  have hA : HasDerivAt
      (fun s => coefPair P side (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s))
      (q0DA P φm φp side t ξ p) t := by
    have h := coefSlice_hasDerivAt_gen i side
      (w := fun s => outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p)
      (w' := q0Phi P φm φp side t + q0T P φm φp side p ξ t) hamp hcurve
    have hAe : derivWithin (fun y => sideA P side y (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
        (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
        = coefPairU P side (q0W P φm φp side t ξ p, t) :=
      (coefPairU_eq_derivWithin i side (Ioo_subset_Icc_self hamp) t).symm
    rw [hAe] at h
    have hev : (fun s => sideCoeff P side s
          (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p))
        =ᶠ[𝓝 t] (fun s => coefPair P side
          (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s)) := by
      filter_upwards [tube_eventually i hlo hhi] with s hs
      exact (coefPair_eq_sideCoeff P side
        (Ioo_subset_Icc_self (Q0cand_amp_mem i hs.1 hs.2 hξ))).symm
    have h2 := h.congr_of_eventuallyEq hev.symm
    simpa only [q0DA, q0W, q0Phi, q0Au] using h2
  have hv := familyP_Q0cand_hasDerivAt_t' i side hlo hhi hξ
  have hsum : HasDerivAt
      ((fun s => coefPairU P side
            (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s))
          * (fun s => familyXi (layerDomain side) (Q0cand P φm φp side) ξ s p)
        + (fun s => coefPair P side
            (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s))
          * (fun s => coefPair P side
            (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s)))
      ((q0DAu P φm φp side t ξ p * familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
          + q0Au P φm φp side t ξ p * q0Wxi P φm φp side p t ξ)
        + (q0DA P φm φp side t ξ p * q0At P φm φp side t ξ p
            + q0At P φm φp side t ξ p * q0DA P φm φp side t ξ p)) t :=
    (hAu.mul hψ).add (hA.mul hA)
  have hprod := hsum.mul hv
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [tube_eventually i hlo hhi] with s hs
  have hW := Ioo_subset_Icc_self (Q0cand_amp_mem i hs.1 hs.2 hξ)
  show familyXiXi (layerDomain side) (familyP (Q0cand P φm φp side)) ξ s p
    = (coefPairU P side (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s)
          * familyXi (layerDomain side) (Q0cand P φm φp side) ξ s p
        + coefPair P side (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s)
          * coefPair P side (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s))
      * familyP (Q0cand P φm φp side) ξ s p
  rw [familyXiXi_familyP_Q0cand i side s ⟨hs.1, hs.2⟩ hξ,
    show derivWithin (fun y => sideA P side y (P.x0 s) s 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p)
        = coefPairU P side (outer φm φp side (P.x0 s) s + Q0cand P φm φp side ξ s p, s) from
      (coefPairU_eq_derivWithin i side hW s).symm,
    ← sideCoeff_eq_sideA hW, ← coefPair_eq_sideCoeff P side hW]
theorem exp_neg_le_of_le {κ κ' : ℝ} (h : κ ≤ κ') {x : ℝ} :
    Real.exp (-κ' * |x|) ≤ Real.exp (-κ * |x|) := by
  refine Real.exp_le_exp.mpr ?_
  nlinarith [abs_nonneg x]
theorem exp_mul_self_le {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    Real.exp (-κ * |x|) * Real.exp (-κ * |x|) ≤ Real.exp (-κ * |x|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [abs_nonneg x, hκ]
theorem abs_mul_le_exp {f g : ℝ → ℝ} {A B κ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 < κ)
    {ξ : ℝ} (hf : |f ξ| ≤ A * Real.exp (-κ * |ξ|))
    (hg : |g ξ| ≤ B * Real.exp (-κ * |ξ|)) :
    |f ξ * g ξ| ≤ (A * B) * Real.exp (-κ * |ξ|) := by
  rw [abs_mul]
  calc |f ξ| * |g ξ| ≤ (A * Real.exp (-κ * |ξ|)) * (B * Real.exp (-κ * |ξ|)) :=
        mul_le_mul hf hg (abs_nonneg _) (by positivity)
    _ = (A * B) * (Real.exp (-κ * |ξ|) * Real.exp (-κ * |ξ|)) := by ring
    _ ≤ (A * B) * Real.exp (-κ * |ξ|) :=
        mul_le_mul_of_nonneg_left (exp_mul_self_le hκ ξ) (by positivity)
theorem abs_add_le_exp {f g : ℝ → ℝ} {A B κ : ℝ} {ξ : ℝ}
    (hf : |f ξ| ≤ A * Real.exp (-κ * |ξ|)) (hg : |g ξ| ≤ B * Real.exp (-κ * |ξ|)) :
    |f ξ + g ξ| ≤ (A + B) * Real.exp (-κ * |ξ|) := by
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add hf hg
end Rev128SecondOrderBarrier
