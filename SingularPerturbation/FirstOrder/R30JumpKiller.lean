import SingularPerturbation.FirstOrder.R29SlopeBound

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.LayerTailSign
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
open DiplomPhysical.Pullback.ProtoR29
namespace DiplomPhysical.Pullback.ProtoR30
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def jumpKiller (γ ξ : ℝ) : ℝ := ξ * Real.exp (-γ * ξ)
theorem jumpKiller_zero (γ : ℝ) : jumpKiller γ 0 = 0 := by simp [jumpKiller]
theorem jumpKiller_hasDerivAt (γ ξ : ℝ) :
    HasDerivAt (jumpKiller γ) ((1 - γ * ξ) * Real.exp (-γ * ξ)) ξ := by
  change HasDerivAt (fun z => id z * Real.exp (-γ * id z)) _ ξ
  convert (hasDerivAt_id ξ).mul (((hasDerivAt_id ξ).const_mul (-γ)).exp) using 1
  simp only [id_eq]
  ring
theorem jumpKiller_deriv_zero (γ : ℝ) : HasDerivAt (jumpKiller γ) 1 0 := by
  simpa using jumpKiller_hasDerivAt γ 0
theorem jumpKiller_second_deriv (γ ξ : ℝ) :
    HasDerivAt (fun z => (1 - γ * z) * Real.exp (-γ * z))
      ((γ ^ 2 * ξ - 2 * γ) * Real.exp (-γ * ξ)) ξ := by
  have h1 := ((hasDerivAt_id ξ).const_mul γ).const_sub (1 : ℝ)
  have h2 := ((hasDerivAt_id ξ).const_mul (-γ)).exp
  change HasDerivAt (fun z => (1 - γ * id z) * Real.exp (-γ * id z)) _ ξ
  convert h1.mul h2 using 1
  simp only [id_eq]
  ring
theorem mul_exp_neg_le_one {u : ℝ} (_hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    linarith
  calc u * Real.exp (-u) = u / Real.exp u := by rw [Real.exp_neg]; ring
    _ ≤ 1 := by rw [div_le_one (Real.exp_pos u)]; exact h1
theorem jumpKiller_decay {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 ≤ ξ) :
    |jumpKiller γ ξ| ≤ (2 / γ) * Real.exp (-(γ / 2) * ξ) := by
  have hneg : -(γ / 2) * ξ = -((γ / 2) * ξ) := neg_mul _ _
  rw [hneg]
  unfold jumpKiller
  rw [abs_of_nonneg (mul_nonneg hξ (Real.exp_pos _).le)]
  have hspos : 0 < γ / 2 := by linarith
  have hu : 0 ≤ (γ / 2) * ξ := mul_nonneg hspos.le hξ
  have key : (γ / 2) * ξ * Real.exp (-((γ / 2) * ξ)) ≤ 1 := mul_exp_neg_le_one hu
  have hfac : ξ = (2 / γ) * ((γ / 2) * ξ) := by field_simp
  have hexp : Real.exp (-γ * ξ) = Real.exp (-((γ / 2) * ξ)) * Real.exp (-((γ / 2) * ξ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ξ * Real.exp (-γ * ξ)
      = ((2 / γ) * ((γ / 2) * ξ)) * Real.exp (-γ * ξ) := by
        nth_rewrite 1 [hfac]
        ring
    _ = ((2 / γ) * ((γ / 2) * ξ))
          * (Real.exp (-((γ / 2) * ξ)) * Real.exp (-((γ / 2) * ξ))) := by rw [hexp]
    _ = (2 / γ) * (((γ / 2) * ξ * Real.exp (-((γ / 2) * ξ))) * Real.exp (-((γ / 2) * ξ))) := by
        ring
    _ ≤ (2 / γ) * (1 * Real.exp (-((γ / 2) * ξ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ = (2 / γ) * Real.exp (-((γ / 2) * ξ)) := by ring
theorem jumpKiller_abs_le_one {ξ : ℝ} (hξ : 0 ≤ ξ) : |jumpKiller 1 ξ| ≤ 1 := by
  unfold jumpKiller
  rw [abs_of_nonneg (mul_nonneg hξ (Real.exp_pos _).le)]
  simpa only [neg_one_mul] using mul_exp_neg_le_one (u := ξ) hξ
noncomputable def Jc (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun t => Wp P φm φp Qm Qp E ε t - Wm P φm φp Qm Qp E ε t
noncomputable def Un2corr (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ)
    (x t : ℝ) : ℝ :=
  Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
    + (if P.x0 t ≤ x then -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε)) else 0)
theorem Un2corr_interface (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    Un2corr P φm φp Qm Qp E ε (P.x0 t) t = p₀ t + ε * physicalLevel P E φm φp Qm Qp t := by
  rw [Un2corr, ProtoR23.Un2_interface i q ε t]
  simp only [le_refl, ite_true, sub_self, zero_div, jumpKiller_zero, mul_zero, neg_zero, add_zero]
theorem Un2corr_eqOn_left (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    EqOn (fun x => Un2corr P φm φp Qm Qp E ε x t)
      (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) (Icc (-1) (P.x0 t)) := by
  intro x hx
  by_cases hlt : P.x0 t ≤ x
  · have hxeq : x = P.x0 t := le_antisymm hx.2 hlt
    subst hxeq
    simp only [Un2corr, le_refl, ite_true, sub_self, zero_div, jumpKiller_zero, mul_zero,
      neg_zero, add_zero]
  · simp only [Un2corr, hlt, ite_false, add_zero]
theorem Un2corr_eqOn_right (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    EqOn (fun x => Un2corr P φm φp Qm Qp E ε x t)
      (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + (-(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε))))
      (Icc (P.x0 t) 1) := by
  intro x hx
  simp only [Un2corr, hx.1, ite_true]
set_option maxHeartbeats 8000000 in
theorem Un2corr_hasDerivWithinAt_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivWithinAt (fun x => Un2corr P φm φp Qm Qp E ε x t) (Wm P φm φp Qm Qp E ε t)
      (Icc (-1) (P.x0 t)) (P.x0 t) :=
  (Un2_hasDerivWithinAt_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t).congr
    (fun _ hx => Un2corr_eqOn_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε t hx)
    (Un2corr_eqOn_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
set_option maxHeartbeats 8000000 in
theorem Un2corr_hasDerivWithinAt_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivWithinAt (fun x => Un2corr P φm φp Qm Qp E ε x t) (Wm P φm φp Qm Qp E ε t)
      (Icc (P.x0 t) 1) (P.x0 t) := by

  have hterm : HasDerivWithinAt
      (fun x => -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε)))
      (-(ε * Jc P φm φp Qm Qp E ε t * (1 * (1 / ε)))) (Icc (P.x0 t) 1) (P.x0 t) := by
    have hx : HasDerivAt (fun x : ℝ => (x - P.x0 t) / ε) (1 / ε) (P.x0 t) :=
      ((hasDerivAt_id (P.x0 t)).sub_const (P.x0 t)).div_const ε
    have hf : HasDerivWithinAt (fun ξ => jumpKiller 1 ξ) 1 (Ici 0) 0 :=
      (jumpKiller_deriv_zero 1).hasDerivWithinAt
    have hmaps : MapsTo (fun x : ℝ => (x - P.x0 t) / ε) (Icc (P.x0 t) 1) (Ici 0) := by
      intro x hx2
      exact div_nonneg (by linarith [hx2.1]) hε.le
    have hc := hf.comp_of_eq (P.x0 t) hx.hasDerivWithinAt hmaps (by simp)
    have := hc.const_mul (-(ε * Jc P φm φp Qm Qp E ε t))
    simpa only [Function.comp_def, mul_assoc, neg_mul] using this
  have hU := Un2_hasDerivWithinAt_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε t
  have hsum := hU.add hterm
  have hv : Wp P φm φp Qm Qp E ε t + (-(ε * Jc P φm φp Qm Qp E ε t * (1 * (1 / ε))))
      = Wm P φm φp Qm Qp E ε t := by
    simp only [Jc]
    field_simp
    ring
  rw [hv] at hsum
  refine hsum.congr (fun _ hx => ?_)
    (Un2corr_eqOn_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
  exact Un2corr_eqOn_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε t hx
theorem corr_uniform (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ B > 0, ∀ ε : ℝ, 0 < ε → ∀ x t,
      |(if P.x0 t ≤ x then
          -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε)) else 0)|
        ≤ B * ε ^ 2 := by
  obtain ⟨B, hB, hb⟩ := jump_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  refine ⟨B, hB, fun ε hε x t => ?_⟩
  by_cases hx : P.x0 t ≤ x
  · have hif : (if P.x0 t ≤ x then
          -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε)) else 0)
        = -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε)) := by
      simp only [hx, ite_true]
    rw [hif, abs_neg, abs_mul, abs_mul, abs_of_pos hε]
    have hψ : |jumpKiller 1 ((x - P.x0 t) / ε)| ≤ 1 :=
      jumpKiller_abs_le_one (div_nonneg (by linarith [hx]) hε.le)
    have hJ := hb ε hε t
    calc ε * |Jc P φm φp Qm Qp E ε t| * |jumpKiller 1 ((x - P.x0 t) / ε)|
        ≤ ε * (B * ε) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hJ hε.le) hψ (abs_nonneg _) ?_
          positivity
      _ = B * ε ^ 2 := by ring
  · have hif : (if P.x0 t ≤ x then
          -(ε * Jc P φm φp Qm Qp E ε t * jumpKiller 1 ((x - P.x0 t) / ε)) else 0) = 0 := by
      simp only [hx, ite_false]
    rw [hif, abs_zero]
    positivity
end DiplomPhysical.Pullback.ProtoR30
