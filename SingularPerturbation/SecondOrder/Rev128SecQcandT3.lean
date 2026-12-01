import SingularPerturbation.SecondOrder.Rev128SecCoefTT
import SingularPerturbation.SecondOrder.Rev128SecQ0Class

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def V1fun (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side) :
    ℝ × ℝ → ℝ :=
  fun z => q0T P φm φp side (p₀ z.2) z.1 z.2
    + deriv p₀ z.2 * familyP (Q0cand P φm φp side) z.1 z.2 (p₀ z.2)
noncomputable def Acoef (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side)
    (ξ t : ℝ) : ℝ :=
  coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t (p₀ t), t)
noncomputable def AcoefW (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side)
    (ξ t : ℝ) : ℝ :=
  outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t (p₀ t)
theorem Acoef_eq_q0At (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (side : Side)
    (ξ t : ℝ) : Acoef P φm φp p₀ side ξ t = q0At P φm φp side t ξ (p₀ t) := rfl
theorem V1fun_xi_ode (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {r : ℝ}
    (hr : 0 < r)
    (htube : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    HasDerivWithinAt (fun y => V1fun P φm φp p₀ side (y, t))
      (Acoef P φm φp p₀ side ξ t * V1fun P φm φp p₀ side (ξ, t)
        + q0R P φm φp side (p₀ t) ξ t) (layerDomain side) ξ := by
  have ht := i.tr.in_interval t
  have hlo : φm (P.x0 t) t < p₀ t := ht.1
  have hhi : p₀ t < φp (P.x0 t) t := ht.2
  have hp0 : |p₀ t - p₀ t| < r := by simpa using hr
  have hfun : (fun y => V1fun P φm φp p₀ side (y, t))
      = fun y => q0T P φm φp side (p₀ t) y t
          + deriv p₀ t * familyP (Q0cand P φm φp side) y t (p₀ t) := rfl
  rw [hfun]
  have hT : HasDerivWithinAt (fun y => q0T P φm φp side (p₀ t) y t)
      (q0T P φm φp side (p₀ t) ξ t * coefPair P side
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t (p₀ t), t)
        + Q0cand P φm φp side ξ t (p₀ t)
          * ∫ x in (0 : ℝ)..1,
              psiIntD P φm φp side (Q0cand P φm φp side ξ t (p₀ t)) t x)
      (layerDomain side) ξ :=
    q0T_ode i side hξ ⟨hlo, hhi⟩
  have hP : HasDerivWithinAt (fun y => familyP (Q0cand P φm φp side) y t (p₀ t))
      (coefPair P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t (p₀ t), t)
        * familyP (Q0cand P φm φp side) ξ t (p₀ t)) (layerDomain side) ξ := by
    have h := (familyP_Q0cand_familyClass i htube side).has_xi ξ t (p₀ t) hξ hp0
    rw [familyXi_familyP_Q0cand i side t ⟨hlo, hhi⟩ hξ] at h
    exact h
  have hsum := hT.add (hP.const_mul (deriv p₀ t))
  have hval : (q0T P φm φp side (p₀ t) ξ t * coefPair P side
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t (p₀ t), t)
        + Q0cand P φm φp side ξ t (p₀ t)
          * ∫ x in (0 : ℝ)..1,
              psiIntD P φm φp side (Q0cand P φm φp side ξ t (p₀ t)) t x)
      + deriv p₀ t * (coefPair P side
          (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t (p₀ t), t)
        * familyP (Q0cand P φm φp side) ξ t (p₀ t))
      = Acoef P φm φp p₀ side ξ t * V1fun P φm φp p₀ side (ξ, t)
        + q0R P φm φp side (p₀ t) ξ t := by
    simp only [Acoef, V1fun, q0R]
    ring
  rw [hval] at hsum
  exact hsum
theorem V1fun_eq_deriv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    V1fun P φm φp p₀ side (ξ, t) = deriv (fun s => QcandField P φm φp p₀ side ξ s) t :=
  (QcandField_hasDerivAt_t i side hξ).deriv.symm
theorem coefStrip_mem_nhds {u t : ℝ} (hu : u ∈ Ioo P.stateLo P.stateHi) :
    (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (u, t) := by
  refine Filter.mem_of_superset
    (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨⟨hu.1, hu.2⟩, mem_univ t⟩) ?_
  intro z hz
  exact ⟨Ioo_subset_Icc_self hz.1, mem_univ z.2⟩
theorem coefPair_fderiv_u (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u t : ℝ} (hu : u ∈ Ioo P.stateLo P.stateHi) :
    (fderiv ℝ (coefPair P side) (u, t)) ((1 : ℝ), 0) = coefPairU P side (u, t) := by
  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (u, t) :=
    coefStrip_mem_nhds (P := P) hu
  rw [← fderivWithin_of_mem_nhds hmem]
  have hd : DifferentiableWithinAt ℝ (coefPair P side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t) :=
    (coefPair_contDiffOn i side).differentiableOn (by norm_num) _ ⟨Ioo_subset_Icc_self hu, mem_univ t⟩
  have h1 := fderivWithin_prod_apply_one_zero (s := Icc P.stateLo P.stateHi)
    (S := (univ : Set ℝ)) (Ioo_subset_Icc_self hu) (mem_univ t)
    (uniqueDiffOn_Icc (stateLo_lt_stateHi i) u (Ioo_subset_Icc_self hu)) hd
  rw [← h1]
  exact (coefPairU_eq_derivWithin i side (Ioo_subset_Icc_self hu) (t := t)).symm
theorem coefPair_fderiv_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u t : ℝ} (hu : u ∈ Ioo P.stateLo P.stateHi) :
    (fderiv ℝ (coefPair P side) (u, t)) ((0 : ℝ), 1) = coefPairT P side (u, t) := by
  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (u, t) :=
    coefStrip_mem_nhds (P := P) hu
  rw [← fderivWithin_of_mem_nhds hmem]
  have hd : DifferentiableWithinAt ℝ (coefPair P side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (u, t) :=
    (coefPair_contDiffOn i side).differentiableOn (by norm_num) _ ⟨Ioo_subset_Icc_self hu, mem_univ t⟩
  have h1 := fderivWithin_prod_apply_zero_one (s := Icc P.stateLo P.stateHi)
    (S := (univ : Set ℝ)) (Ioo_subset_Icc_self hu) (mem_univ t) uniqueDiffWithinAt_univ hd
  rw [derivWithin_univ] at h1
  rw [← h1, ← coefPairT_eq_deriv i side (Ioo_subset_Icc_self hu) (t := t)]
theorem coefPair_axis_u_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u t : ℝ} (hu : u ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun y => coefPair P side (y, t)) (coefPairU P side (u, t)) u := by
  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (u, t) :=
    coefStrip_mem_nhds (P := P) hu
  have hC1 : ContDiffAt ℝ 1 (coefPair P side) (u, t) :=
    (coefPair_contDiffOn i side).of_le (by norm_num) |>.contDiffAt hmem
  have h1 := (hC1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (x := u)
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))
  have hval : (fderiv ℝ (coefPair P side) (u, t)) ((1 : ℝ), 0) = coefPairU P side (u, t) :=
    coefPair_fderiv_u i side hu
  simpa only [Function.comp_def, id_eq, hval] using h1
theorem coefPair_axis_t_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {u t : ℝ} (hu : u ∈ Ioo P.stateLo P.stateHi) :
    HasDerivAt (fun s => coefPair P side (u, s)) (coefPairT P side (u, t)) t := by
  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (u, t) :=
    coefStrip_mem_nhds (P := P) hu
  have hC1 : ContDiffAt ℝ 1 (coefPair P side) (u, t) :=
    (coefPair_contDiffOn i side).of_le (by norm_num) |>.contDiffAt hmem
  have h1 := (hC1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (x := t)
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
  have hval : (fderiv ℝ (coefPair P side) (u, t)) ((0 : ℝ), 1) = coefPairT P side (u, t) :=
    coefPair_fderiv_t i side hu
  simpa only [Function.comp_def, id_eq, hval] using h1
theorem Acoef_hasDerivAt_t (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {ξ t : ℝ} (hξ : ξ ∈ layerDomain side) :
    HasDerivAt (fun s => Acoef P φm φp p₀ side ξ s)
      (coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
          * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
        + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t)) t := by
  have ht := i.tr.in_interval t
  have hu : AcoefW P φm φp p₀ side ξ t ∈ Ioo P.stateLo P.stateHi :=
    Q0cand_amp_mem i ht.1 ht.2 hξ
  have hC1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => coefPair P side z) (AcoefW P φm φp p₀ side ξ t, t) :=
    (coefPair_contDiffOn i side).of_le (by norm_num) |>.contDiffAt (coefStrip_mem_nhds (P := P) hu)
  have hC1' : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => coefPair P side (z.2, z.1))
      (t, AcoefW P φm φp p₀ side ξ t) :=
    hC1.comp (x := (t, AcoefW P φm φp p₀ side ξ t))
      (f := fun z : ℝ × ℝ => (z.2, z.1)) (by fun_prop)
  have hft : HasDerivAt (fun s => coefPair P side (AcoefW P φm φp p₀ side ξ t, s))
      (coefPairT P side (AcoefW P φm φp p₀ side ξ t, t)) t :=
    coefPair_axis_t_hasDerivAt i side hu
  have hfp : HasDerivAt (fun q => coefPair P side (q, t))
      (coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)) (AcoefW P φm φp p₀ side ξ t) :=
    coefPair_axis_u_hasDerivAt i side hu
  have hW : HasDerivAt (fun s => AcoefW P φm φp p₀ side ξ s)
      (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t)) t := by
    have hφ : HasDerivAt (fun s => outer φm φp side (P.x0 s) s) (q0Phi P φm φp side t) t :=
      ((outer_trace_contDiff i side).differentiable (by norm_num) t).hasDerivAt
    have hq : HasDerivAt (fun s => QcandField P φm φp p₀ side ξ s) (V1fun P φm φp p₀ side (ξ, t)) t := by
      exact QcandField_hasDerivAt_t (t := t) i side hξ
    exact hφ.add hq
  have hg : HasDerivAt (fun s => AcoefW P φm φp p₀ side ξ s)
      (deriv (fun s => AcoefW P φm φp p₀ side ξ s) t) t := by
    rw [hW.deriv]
    exact hW
  have hchain := hasDerivAt_curve (F := fun s q => coefPair P side (q, s)) hC1' hft hfp hg
  have hfun : (fun s => coefPair P side (AcoefW P φm φp p₀ side ξ s, s))
      = fun s => Acoef P φm φp p₀ side ξ s := by
    funext s; rfl
  have hWd : deriv (fun s => AcoefW P φm φp p₀ side ξ s) t
      = q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t) := hW.deriv
  have hval : coefPairT P side (AcoefW P φm φp p₀ side ξ t, t)
        + (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
          * coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
      = coefPairU P side (AcoefW P φm φp p₀ side ξ t, t)
          * (q0Phi P φm φp side t + V1fun P φm φp p₀ side (ξ, t))
        + coefPairT P side (AcoefW P φm φp p₀ side ξ t, t) := by ring
  rw [hfun, hWd, hval] at hchain
  exact hchain
end Rev128SecondOrderBarrier
