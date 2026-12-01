import SingularPerturbation.FirstOrder.R42UniformCoeff
import SingularPerturbation.FirstOrder.Rev59PolyTail
import SingularPerturbation.FirstOrder.Rev93DeltaZIncrement

set_option autoImplicit false
open Set
open scoped ContDiff
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev94CoeffTaylor
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
def edir : Fin 4 → BoxPoint
  | 0 => (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
  | 1 => (((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0 : ℝ))
  | 2 => (((0 : ℝ), (0 : ℝ), (1 : ℝ)), (0 : ℝ))
  | 3 => (0, 1)
def ecomp (v : BoxPoint) : Fin 4 → ℝ
  | 0 => v.1.1
  | 1 => v.1.2.1
  | 2 => v.1.2.2
  | 3 => v.2
lemma box_decomp (v : BoxPoint) : v = ∑ i : Fin 4, ecomp v i • edir i := by
  ext <;> simp [ecomp, edir, Fin.sum_univ_four]
lemma abs_ecomp_zero (v : BoxPoint) : |ecomp v 0| ≤ ‖v‖ := by
  simp only [ecomp, Prod.norm_def, Real.norm_eq_abs]
  exact le_trans (le_max_left _ _) (le_max_left _ _)
lemma abs_ecomp_one (v : BoxPoint) : |ecomp v 1| ≤ ‖v‖ := by
  simp only [ecomp, Prod.norm_def, Real.norm_eq_abs]
  exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
lemma abs_ecomp_two (v : BoxPoint) : |ecomp v 2| ≤ ‖v‖ := by
  simp only [ecomp, Prod.norm_def, Real.norm_eq_abs]
  exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
lemma abs_ecomp_three (v : BoxPoint) : |ecomp v 3| ≤ ‖v‖ := by
  simp only [ecomp, Prod.norm_def, Real.norm_eq_abs]
  exact le_max_right _ _
lemma abs_ecomp (v : BoxPoint) (i : Fin 4) : |ecomp v i| ≤ ‖v‖ := by
  fin_cases i
  · exact abs_ecomp_zero v
  · exact abs_ecomp_one v
  · exact abs_ecomp_two v
  · exact abs_ecomp_three v
lemma direction_sum (f : BoxPoint → ℝ) (K : Set BoxPoint) (p v : BoxPoint) :
    direction K f v p = ∑ i : Fin 4, ecomp v i * direction K f (edir i) p := by
  rw [DiplomPhysical.Pullback.Rev93.direction_decomp]
  simp [ecomp, edir, Fin.sum_univ_four]
theorem second_direction_eq (K : Set BoxPoint) (f : BoxPoint → ℝ) (huK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ 2 f K) {p : BoxPoint} (hp : p ∈ K) (v w : BoxPoint) :
    direction K (fun q => direction K f v q) w p
      = (fderivWithin ℝ (fun q => fderivWithin ℝ f K q) K p w) v := by
  let G : BoxPoint → (BoxPoint →L[ℝ] ℝ) := fderivWithin ℝ f K
  have hG : ContDiffOn ℝ 1 G K := by
    simpa only [G] using hf.fderivWithin huK (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hGdiff : DifferentiableWithinAt ℝ G K p := hG.differentiableOn one_ne_zero p hp
  have hu : UniqueDiffWithinAt ℝ K p := huK p hp
  have hconst : DifferentiableWithinAt ℝ (fun _ : BoxPoint => v) K p :=
    differentiableWithinAt_const (c := v)
  have hkey := fderivWithin_clm_apply (𝕜 := ℝ) (s := K) (x := p) hu hGdiff hconst
  rw [fderivWithin_const_apply] at hkey
  simp only [ContinuousLinearMap.comp_zero, zero_add] at hkey
  change (fderivWithin ℝ (fun y => (G y) v) K p) w = (fderivWithin ℝ G K p w) v
  rw [hkey]
  simp only [ContinuousLinearMap.flip_apply]
theorem second_direction_decomp (K : Set BoxPoint) (f : BoxPoint → ℝ) (huK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ 2 f K) {p : BoxPoint} (hp : p ∈ K) (v w : BoxPoint) :
    direction K (fun q => direction K f v q) w p
      = ∑ i : Fin 4, ∑ j : Fin 4, ecomp v i * ecomp w j *
          direction K (fun q => direction K f (edir i) q) (edir j) p := by
  rw [second_direction_eq K f huK hf hp v w]
  conv_lhs => arg 2; rw [box_decomp v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← second_direction_eq K f huK hf hp (edir i) w]
  rw [direction_sum (fun q => direction K f (edir i) q) K p w]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  ring
end DiplomPhysical.Pullback.Rev94CoeffTaylor
namespace DiplomPhysical.Pullback.Rev94CoeffTaylor
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem second_partial_uniform (i : Inputs P φm φp p₀ E) (e1 e2 : BoxPoint) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0),
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) e1 q)
          e2 p| ≤ C := by
  let K := box P.stateLo P.stateHi E (rightClosed P.x0)
  let Cb : Set BoxPoint := (Icc P.stateLo P.stateHi ×ˢ
    (Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T)) ×ˢ Icc 0 E
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hG1 : ContDiffOn ℝ 1 (fun q => direction K (full P.Ap) e1 q) K :=
    direction_smooth (n := 1) huK i.hAp e1
  have hH : ContDiffOn ℝ 0
      (fun p => direction K (fun q => direction K (full P.Ap) e1 q) e2 p) K :=
    direction_smooth (n := 0) huK hG1 e2
  have hHcont : ContinuousOn (fun p => direction K (fun q => direction K (full P.Ap) e1 q) e2 p) K :=
    hH.continuousOn
  have hKc : IsClosed K :=
    (isClosed_Icc.prod (ProtoR42.rightClosed_isClosed i)).prod isClosed_Icc
  have hCbc : IsClosed Cb :=
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).prod isClosed_Icc
  have hCbcpt : IsCompact Cb :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  have hcomp : IsCompact (K ∩ Cb) := hCbcpt.of_isClosed_subset (hKc.inter hCbc) inter_subset_right
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn (hHcont.mono inter_subset_left)
  refine ⟨max C0 0, le_max_right _ _, ?_⟩
  rintro ⟨⟨y, x, t⟩, ε⟩ ⟨⟨hy, hxD⟩, hε⟩
  obtain ⟨k0, hk0, -⟩ := existsUnique_sub_zsmul_mem_Ico i.h.geometry.period_pos t 0
  let k : ℤ := -k0
  let t' : ℝ := t + (k : ℝ) * P.T
  have ht'eq : t' = t - k0 • P.T := by
    simp only [t', k]; rw [zsmul_eq_mul]; push_cast; ring
  have ht'I : t' ∈ Icc 0 P.T := by
    rw [ht'eq]; exact ⟨hk0.1, by simpa using hk0.2.le⟩
  have hxper : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic
  have hxeq : P.x0 t' = P.x0 t := by
    rw [ht'eq]; exact hxper.sub_zsmul_eq k0
  have hxd1 : P.x0 t ≤ x := hxD.1
  have hxd2 : x ≤ 1 := hxD.2
  have hp'K : ((y, x, t'), ε) ∈ K := by
    refine ⟨⟨hy, ?_⟩, hε⟩
    exact ⟨by rw [hxeq]; exact hxd1, hxd2⟩
  have hp'Cb : ((y, x, t'), ε) ∈ Cb := by
    refine ⟨⟨hy, ⟨?_, ht'I⟩⟩, hε⟩
    exact ⟨by linarith [(i.h.geometry.interface_inside t).1, hxd1], hxd2⟩
  have hCp' : |direction K (fun q => direction K (full P.Ap) e1 q) e2 ((y, x, t'), ε)| ≤ max C0 0 := by
    have h := hC0 ((y, x, t'), ε) ⟨hp'K, hp'Cb⟩
    have h' : |direction K (fun q => direction K (full P.Ap) e1 q) e2 ((y, x, t'), ε)| ≤ C0 := by
      simpa only [Real.norm_eq_abs] using h
    exact h'.trans (le_max_left _ _)
  let b : BoxPoint := (((0 : ℝ), (0 : ℝ), P.T), (0 : ℝ))
  have eb (q : BoxPoint) : q + b = ((q.1.1, q.1.2.1, q.1.2.2 + P.T), q.2) := by
    ext <;> simp [b]
  have db (q : BoxPoint) : q + b ∈ K ↔ q ∈ K := by
    rw [eb]
    exact and_congr (and_congr_right (fun _ => ProtoR42.rightClosed_shift i q.1.2)) Iff.rfl
  have hfper : ∀ q ∈ K, full P.Ap (q + b) = full P.Ap q := by
    intro q hq; rw [eb]; exact i.pAp q hq
  have hG1per : ∀ q ∈ K, (fun q => direction K (full P.Ap) e1 q) (q + b)
      = direction K (full P.Ap) e1 q := by
    intro q hq; exact direction_shift db hfper e1 q hq
  have hstep : ∀ s : ℝ, (x, s) ∈ rightClosed P.x0 →
      direction K (fun q => direction K (full P.Ap) e1 q) e2 ((y, x, s + P.T), ε)
        = direction K (fun q => direction K (full P.Ap) e1 q) e2 ((y, x, s), ε) := by
    intro s hs
    have hq : (((y, x, s), ε) : BoxPoint) ∈ K := ⟨⟨hy, hs⟩, hε⟩
    have := direction_shift db hG1per e2 (((y, x, s), ε)) hq
    simpa only [eb] using this
  have hred := ProtoR42.shift_iterate (D := rightClosed P.x0) (T := P.T) (x := x)
    (g := fun s => direction K (fun q => direction K (full P.Ap) e1 q) e2 ((y, x, s), ε))
    (ProtoR42.rightClosed_shift i) hstep k t hxD
  have heq : direction K (fun q => direction K (full P.Ap) e1 q) e2 ((y, x, t), ε)
      = direction K (fun q => direction K (full P.Ap) e1 q) e2 ((y, x, t'), ε) := by
    have h := hred.2
    have ht' : t + (k : ℝ) * P.T = t' := by simp only [t']
    rw [ht'] at h
    exact h.symm
  rw [heq]
  exact hCp'
end DiplomPhysical.Pullback.Rev94CoeffTaylor
namespace DiplomPhysical.Pullback.Rev94CoeffTaylor
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
lemma hessian_bound_of_partial (i : Inputs P φm φp p₀ E)
    (Cij : Fin 4 → Fin 4 → ℝ)
    (hC : ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0), ∀ i j : Fin 4,
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0))
            (full P.Ap) (edir i) q) (edir j) p| ≤ Cij i j)
    (_hC0 : ∀ i j : Fin 4, 0 ≤ Cij i j)
    {p : BoxPoint} (hp : p ∈ box P.stateLo P.stateHi E (rightClosed P.x0))
    (v w : BoxPoint) :
    |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
        (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) v q) w p|
      ≤ (∑ i : Fin 4, ∑ j : Fin 4, Cij i j) * ‖v‖ * ‖w‖ := by
  let K := box P.stateLo P.stateHi E (rightClosed P.x0)
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  rw [second_direction_decomp K (full P.Ap) huK i.hAp hp v w]
  calc |∑ i : Fin 4, ∑ j : Fin 4, ecomp v i * ecomp w j *
          direction K (fun q => direction K (full P.Ap) (edir i) q) (edir j) p|
      ≤ ∑ i : Fin 4, |∑ j : Fin 4, ecomp v i * ecomp w j *
          direction K (fun q => direction K (full P.Ap) (edir i) q) (edir j) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, |ecomp v i * ecomp w j *
          direction K (fun q => direction K (full P.Ap) (edir i) q) (edir j) p| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖v‖ * ‖w‖ * Cij i j := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        have habs : |ecomp v i * ecomp w j *
            direction K (fun q => direction K (full P.Ap) (edir i) q) (edir j) p|
            = |ecomp v i| * |ecomp w j| *
              |direction K (fun q => direction K (full P.Ap) (edir i) q) (edir j) p| := by
          simp only [abs_mul, mul_assoc]
        rw [habs]
        have h1 : |ecomp v i| ≤ ‖v‖ := abs_ecomp v i
        have h2 : |ecomp w j| ≤ ‖w‖ := abs_ecomp w j
        have h3 : |direction K (fun q => direction K (full P.Ap) (edir i) q) (edir j) p|
            ≤ Cij i j := hC p hp i j
        have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
        have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
        exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hv0) h3 (abs_nonneg _)
          (mul_nonneg hv0 hw0)
    _ = (∑ i : Fin 4, ∑ j : Fin 4, Cij i j) * ‖v‖ * ‖w‖ := by
        calc ∑ i : Fin 4, ∑ j : Fin 4, ‖v‖ * ‖w‖ * Cij i j
            = ∑ i : Fin 4, ‖v‖ * ‖w‖ * (∑ j : Fin 4, Cij i j) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.mul_sum]
          _ = ‖v‖ * ‖w‖ * (∑ i : Fin 4, ∑ j : Fin 4, Cij i j) := by
                rw [Finset.mul_sum]
          _ = (∑ i : Fin 4, ∑ j : Fin 4, Cij i j) * ‖v‖ * ‖w‖ := by ring
end DiplomPhysical.Pullback.Rev94CoeffTaylor
namespace DiplomPhysical.Pullback.Rev94CoeffTaylor
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem hessian_uniform_bound (i : Inputs P φm φp p₀ E) :
    ∃ H, 0 ≤ H ∧ ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0), ∀ v w : BoxPoint,
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.Ap) v q) w p|
        ≤ H * ‖v‖ * ‖w‖ := by
  let Cij : Fin 4 → Fin 4 → ℝ := fun a b =>
    Classical.choose (second_partial_uniform (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i (edir a) (edir b))
  have hCij0 : ∀ a b : Fin 4, 0 ≤ Cij a b := fun a b =>
    (Classical.choose_spec (second_partial_uniform (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i (edir a) (edir b))).1
  have hCij : ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0), ∀ a b : Fin 4,
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0))
            (full P.Ap) (edir a) q) (edir b) p| ≤ Cij a b := fun p hp a b =>
    (Classical.choose_spec (second_partial_uniform (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i (edir a) (edir b))).2 p hp
  refine ⟨∑ a : Fin 4, ∑ b : Fin 4, Cij a b, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hCij0 a b))
  · intro p hp v w
    exact hessian_bound_of_partial (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i Cij hCij hCij0 hp v w
end DiplomPhysical.Pullback.Rev94CoeffTaylor
namespace DiplomPhysical.Pullback.Rev94CoeffTaylor
theorem path_hasDerivWithinAt (K : Set BoxPoint) (f : BoxPoint → ℝ) (_huK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ 2 f K) (z0 dz : BoxPoint)
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, z0 + θ • dz ∈ K) :
    ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun θ : ℝ => f (z0 + θ • dz))
        (direction K f dz (z0 + θ • dz)) (Icc (0 : ℝ) 1) θ := by
  intro θ hθ
  let γ : ℝ → BoxPoint := fun θ => z0 + θ • dz
  have hγ : HasDerivWithinAt γ dz (Icc (0 : ℝ) 1) θ := by
    have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) θ := hasDerivAt_id θ
    have h : HasDerivAt (fun x : ℝ => x • dz) dz θ := by
      simpa only [one_smul] using hid.smul_const dz
    simpa only [γ] using h.const_add z0 |>.hasDerivWithinAt
  have hF : HasFDerivWithinAt f (fderivWithin ℝ f K (γ θ)) K (γ θ) :=
    (hf.differentiableOn (by norm_num) (γ θ) (hseg θ hθ)).hasFDerivWithinAt
  have hcomp := hF.comp_hasDerivWithinAt (x := θ) hγ hseg
  simpa only [direction, γ, Function.comp_def] using hcomp
theorem path_hasDerivWithinAt_two (K : Set BoxPoint) (f : BoxPoint → ℝ) (huK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ 2 f K) (z0 dz : BoxPoint)
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, z0 + θ • dz ∈ K) :
    ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun θ : ℝ => direction K f dz (z0 + θ • dz))
        (direction K (fun q => direction K f dz q) dz (z0 + θ • dz)) (Icc (0 : ℝ) 1) θ := by
  intro θ hθ
  let G : BoxPoint → (BoxPoint →L[ℝ] ℝ) := fderivWithin ℝ f K
  let S : BoxPoint → (BoxPoint →L[ℝ] (BoxPoint →L[ℝ] ℝ)) := fderivWithin ℝ G K
  have hG : ContDiffOn ℝ 1 G K := by
    simpa only [G] using hf.fderivWithin huK (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  let γ : ℝ → BoxPoint := fun θ => z0 + θ • dz
  have hγ : HasDerivWithinAt γ dz (Icc (0 : ℝ) 1) θ := by
    have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) θ := hasDerivAt_id θ
    have h : HasDerivAt (fun x : ℝ => x • dz) dz θ := by
      simpa only [one_smul] using hid.smul_const dz
    simpa only [γ] using h.const_add z0 |>.hasDerivWithinAt
  have hGat : HasFDerivWithinAt G (S (γ θ)) K (γ θ) :=
    (hG.differentiableOn one_ne_zero (γ θ) (hseg θ hθ)).hasFDerivWithinAt
  have hcomp : HasDerivWithinAt (fun φ : ℝ => G (γ φ)) (S (γ θ) dz) (Icc (0 : ℝ) 1) θ :=
    hGat.comp_hasDerivWithinAt (x := θ) hγ hseg
  have hconst : HasDerivWithinAt (fun _ : ℝ => dz) 0 (Icc (0 : ℝ) 1) θ :=
    hasDerivWithinAt_const θ (Icc (0 : ℝ) 1) dz
  have happly := hcomp.clm_apply hconst
  have hderiv : HasDerivWithinAt (fun φ : ℝ => (G (γ φ)) dz) ((S (γ θ) dz) dz) (Icc (0 : ℝ) 1) θ := by
    simpa only [Pi.zero_apply, map_zero, add_zero] using happly
  have heq : (S (γ θ) dz) dz = direction K (fun q => direction K f dz q) dz (γ θ) := by
    rw [second_direction_eq K f huK hf (hseg θ hθ) dz dz]
  rw [show direction K (fun q => direction K f dz q) dz (z0 + θ • dz)
      = direction K (fun q => direction K f dz q) dz (γ θ) from rfl]
  rw [← heq]
  simpa only [G, S, γ, direction, Function.comp_def] using hderiv
end DiplomPhysical.Pullback.Rev94CoeffTaylor
namespace DiplomPhysical.Pullback.Rev94CoeffTaylor
theorem path_second_taylor (K : Set BoxPoint) (f : BoxPoint → ℝ) (huK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ 2 f K) (z0 dz : BoxPoint) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ p ∈ K, ∀ v w : BoxPoint,
      |direction K (fun q => direction K f v q) w p| ≤ H * ‖v‖ * ‖w‖)
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, z0 + θ • dz ∈ K) :
    |f (z0 + dz) - f z0 - direction K f dz z0| ≤ H * ‖dz‖ ^ 2 := by
  let g : ℝ → ℝ := fun θ => f (z0 + θ • dz)
  let g' : ℝ → ℝ := fun θ => direction K f dz (z0 + θ • dz)
  have hderiv1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' x) (Icc (0 : ℝ) 1) x :=
    fun x hx => path_hasDerivWithinAt K f huK hf z0 dz hseg x hx
  have hderiv2 : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g' (direction K (fun q => direction K f dz q) dz (z0 + x • dz))
        (Icc (0 : ℝ) 1) x :=
    fun x hx => path_hasDerivWithinAt_two K f huK hf z0 dz hseg x hx
  have hbound2 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖direction K (fun q => direction K f dz q) dz (z0 + x • dz)‖ ≤ H * ‖dz‖ ^ 2 := by
    intro x hx
    have h := hH (z0 + x • dz) (hseg x hx) dz dz
    rw [Real.norm_eq_abs]
    calc |direction K (fun q => direction K f dz q) dz (z0 + x • dz)|
        ≤ H * ‖dz‖ * ‖dz‖ := h
      _ = H * ‖dz‖ ^ 2 := by ring
  have hMVT1 : ∀ x ∈ Icc (0 : ℝ) 1, ‖g' x - g' 0‖ ≤ (H * ‖dz‖ ^ 2) * ‖x - 0‖ := by
    intro x hx
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv2 hbound2
      (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by simp) hx
  have hbound1 : ∀ x ∈ Icc (0 : ℝ) 1, ‖g' x - g' 0‖ ≤ H * ‖dz‖ ^ 2 := by
    intro x hx
    have h := hMVT1 x hx
    have hx1 : ‖x - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
    have hC0 : 0 ≤ H * ‖dz‖ ^ 2 := by positivity
    calc ‖g' x - g' 0‖ ≤ (H * ‖dz‖ ^ 2) * ‖x - 0‖ := h
      _ ≤ (H * ‖dz‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left hx1 hC0
      _ = H * ‖dz‖ ^ 2 := by ring
  let hfun : ℝ → ℝ := fun θ => g θ - g 0 - θ * g' 0
  have hderivh : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt hfun (g' x - g' 0) (Icc (0 : ℝ) 1) x := by
    intro x hx
    have hg := hderiv1 x hx
    have hconst : HasDerivWithinAt (fun _ : ℝ => g 0) 0 (Icc (0 : ℝ) 1) x :=
      hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (g 0)
    have hid : HasDerivWithinAt (fun θ : ℝ => θ) 1 (Icc (0 : ℝ) 1) x := hasDerivWithinAt_id x _
    have hlin : HasDerivWithinAt (fun θ : ℝ => θ * g' 0) (g' 0) (Icc (0 : ℝ) 1) x := by
      simpa only [one_mul] using hid.mul_const (g' 0)
    have h := (hg.sub hconst).sub hlin
    convert h using 1
    ring
  have hMVT2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderivh hbound1
    (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp)
  have hnorm : |f (z0 + dz) - f z0 - direction K f dz z0| ≤ H * ‖dz‖ ^ 2 := by
    have h1 : hfun 1 - hfun 0 = f (z0 + dz) - f z0 - direction K f dz z0 := by
      simp only [hfun, g, g', one_smul, zero_smul, add_zero]
      ring
    rw [← h1]
    calc ‖hfun 1 - hfun 0‖ ≤ (H * ‖dz‖ ^ 2) * ‖(1 : ℝ) - 0‖ := hMVT2
      _ = H * ‖dz‖ ^ 2 := by norm_num
  exact hnorm
end DiplomPhysical.Pullback.Rev94CoeffTaylor
namespace DiplomPhysical.Pullback.Rev94CoeffTaylor
open DiplomPhysical.Pullback.Rev93
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem coeff_taylor_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 ≤ s → s ≤ ε →
        |P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s
          - P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
          - s * a1 P φm φp Qm Qp E t ξ| ≤ C * (s * (1 + ξ)) ^ 2 := by
  obtain ⟨B, hB1, hB⟩ := u_increment_and_deltaZ (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨L, hL0, hL⟩ := DiplomPhysical.Pullback.Rev88.state_second_order (P := P)
    (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨Aau, hAau0, hAau⟩ := ProtoR42.state_deriv_bound (A := P.Ap)
    (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T) (D := rightClosed P.x0)
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos
    (ProtoR42.rightClosed_isClosed i)
    (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))
    (ProtoR42.rightClosed_shift i) (ProtoR42.rightClosed_sub_box i)
    (i.hAp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pAp
  obtain ⟨H, hH0, hH⟩ := hessian_uniform_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨εseg, hεseg, hεsegE, hsegbox⟩ := segment_in_box (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨εal, hεal, hεalE, halign⟩ := deltaZ_deriv_alignment (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  have hB0 : 0 ≤ B := by linarith
  refine ⟨H * B ^ 2 + Aau * L, by positivity, min εseg εal, lt_min hεseg hεal,
    (min_le_left _ _).trans hεsegE, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hεseg' : ε ≤ εseg := hεε.trans (min_le_left _ _)
  have hεal' : ε ≤ εal := hεε.trans (min_le_right _ _)
  have hεE : ε ≤ E := hεseg'.trans hεsegE
  let K := box P.stateLo P.stateHi E (rightClosed P.x0)
  let z0 := Z0 P φp Qp t ξ
  let dz := dZ P φm φp Qm Qp E t ξ s
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, z0 + θ • dz ∈ K :=
    hsegbox t ε ξ s hε hεseg' hξ hX hs hse
  have hal : direction K (full P.Ap) dz z0 - s * a1 P φm φp Qm Qp E t ξ
      = au P φp Qp t ξ
          * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
              - (φp (P.x0 t) t + Qp ξ t)
              - s * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t) :=
    halign t ε ξ s hε hεal' hξ hX hs hse
  have htay := path_second_taylor K (full P.Ap) huK i.hAp z0 dz hH0 hH hseg
  have hin := hB t ξ ε s hξ hs hse hεE hX
  have hdzEq : Zs P φm φp Qm Qp E t ξ s - Z0 P φp Qp t ξ = dz := by
    rw [Zs_eq_add]
    simp only [dz, add_sub_cancel_left]
  have hdz : ‖dz‖ ≤ B * (s * (1 + ξ)) := by
    rw [← hdzEq]
    exact hin.2
  have hstate := hL t ξ ε s hξ hs hse hX
  have hmem : (P.x0 t, t) ∈ rightClosed P.x0 := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hk1 := DiplomPhysical.Pullback.A1RightBase.k1V0_mem_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  have hy : φp (P.x0 t) t + Qp ξ t ∈ Icc P.stateLo P.stateHi := ⟨hk1.1.le, hk1.2.le⟩
  have hau : |au P φp Qp t ξ| ≤ Aau := by
    have := hAau (P.x0 t) t hmem (φp (P.x0 t) t + Qp ξ t) hy 0 ⟨le_rfl, i.hE.le⟩
    simpa only [au] using this
  have hzs : z0 + dz = Zs P φm φp Qm Qp E t ξ s := by
    rw [Zs_eq_add]
  have htay' : |full P.Ap (z0 + dz) - full P.Ap z0
      - direction K (full P.Ap) dz z0| ≤ H * ‖dz‖ ^ 2 := htay
  have hdecomp : full P.Ap (z0 + dz) - full P.Ap z0 - s * a1 P φm φp Qm Qp E t ξ
      = (full P.Ap (z0 + dz) - full P.Ap z0 - direction K (full P.Ap) dz z0)
        + au P φp Qp t ξ
          * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
              - (φp (P.x0 t) t + Qp ξ t)
              - s * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t) := by
    linarith [hal]
  change |full P.Ap (Zs P φm φp Qm Qp E t ξ s) - full P.Ap (Z0 P φp Qp t ξ)
      - s * a1 P φm φp Qm Qp E t ξ| ≤ (H * B ^ 2 + Aau * L) * (s * (1 + ξ)) ^ 2
  rw [← hzs, hdecomp]
  have h1 : |full P.Ap (z0 + dz) - full P.Ap z0 - direction K (full P.Ap) dz z0|
      ≤ H * (B * (s * (1 + ξ))) ^ 2 := by
    have hsq : ‖dz‖ ^ 2 ≤ (B * (s * (1 + ξ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg dz) hdz 2
    exact htay'.trans (mul_le_mul_of_nonneg_left hsq hH0)
  have h2 : |au P φp Qp t ξ
      * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φp (P.x0 t) t + Qp ξ t)
          - s * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t)|
      ≤ Aau * (L * (s * (1 + ξ)) ^ 2) := by
    rw [abs_mul]
    have hw : L * s ^ 2 * (1 + ξ) ^ 2 = L * (s * (1 + ξ)) ^ 2 := by ring
    have hst : |Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
        - (φp (P.x0 t) t + Qp ξ t)
        - s * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t|
        ≤ L * (s * (1 + ξ)) ^ 2 := by
      rw [← hw]; exact hstate
    exact mul_le_mul hau hst (abs_nonneg _) hAau0
  calc |(full P.Ap (z0 + dz) - full P.Ap z0 - direction K (full P.Ap) dz z0)
        + au P φp Qp t ξ
          * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
              - (φp (P.x0 t) t + Qp ξ t)
              - s * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t)|
      ≤ |full P.Ap (z0 + dz) - full P.Ap z0 - direction K (full P.Ap) dz z0|
        + |au P φp Qp t ξ
          * (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
              - (φp (P.x0 t) t + Qp ξ t)
              - s * DiplomPhysical.Pullback.Rev89.v1 P φm φp Qm Qp E ξ t)| := abs_add_le _ _
    _ ≤ H * (B * (s * (1 + ξ))) ^ 2 + Aau * (L * (s * (1 + ξ)) ^ 2) := add_le_add h1 h2
    _ = (H * B ^ 2 + Aau * L) * (s * (1 + ξ)) ^ 2 := by ring
end DiplomPhysical.Pullback.Rev94CoeffTaylor
namespace DiplomPhysical.Pullback.Rev94CoeffTaylor
open DiplomPhysical.Pullback.Rev93
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem coeff_remainder_weighted (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 ≤ s → s ≤ ε →
        |(P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
              (P.x0 t + s * ξ) t s
            - P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
            - s * a1 P φm φp Qm Qp E t ξ)
          * deriv (fun z => Qp z t) ξ| ≤ C * s ^ 2 := by
  obtain ⟨C0, hC00, ε₀, hε₀, hε₀E, hb⟩ := coeff_taylor_bound (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨K, hKpos, hK⟩ := DiplomPhysical.Pullback.Rev59.Qp_slope_poly_tail (P := P)
    (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨C0 * K, by positivity, ε₀, hε₀, hε₀E, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have h1 := hb t ε ξ s hε hεε hξ hX hs hse
  have h2 := hK t ξ hξ
  rw [abs_mul]
  have hw : (s * (1 + ξ)) ^ 2 = s ^ 2 * (1 + ξ) ^ 2 := by ring
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  calc |P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s
        - P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0
        - s * a1 P φm φp Qm Qp E t ξ| * |deriv (fun z => Qp z t) ξ|
      ≤ (C0 * (s * (1 + ξ)) ^ 2) * |deriv (fun z => Qp z t) ξ| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = C0 * s ^ 2 * ((1 + ξ) ^ 2 * |deriv (fun z => Qp z t) ξ|) := by
        rw [hw]; ring
    _ ≤ C0 * s ^ 2 * K := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (C0 * K) * s ^ 2 := by ring
end DiplomPhysical.Pullback.Rev94CoeffTaylor
