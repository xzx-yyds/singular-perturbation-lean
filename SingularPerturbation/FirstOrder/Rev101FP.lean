import SingularPerturbation.FirstOrder.Rev100CUDiff
import SingularPerturbation.FirstOrder.Rev94CoeffTaylor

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
open DiplomPhysical.Pullback.Rev94CoeffTaylor
namespace DiplomPhysical.Pullback.Rev101FP
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem second_partial_uniform_c (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (rightClosed P.x0)) (e1 e2 : BoxPoint) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0),
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full A) e1 q)
          e2 p| ≤ C := by
  let K := box P.stateLo P.stateHi E (rightClosed P.x0)
  let Cb : Set BoxPoint := (Icc P.stateLo P.stateHi ×ˢ
    (Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T)) ×ˢ Icc 0 E
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hG1 : ContDiffOn ℝ 1 (fun q => direction K (full A) e1 q) K :=
    direction_smooth (n := 1) huK hA e1
  have hH : ContDiffOn ℝ 0
      (fun p => direction K (fun q => direction K (full A) e1 q) e2 p) K :=
    direction_smooth (n := 0) huK hG1 e2
  have hHcont : ContinuousOn (fun p => direction K (fun q => direction K (full A) e1 q) e2 p) K :=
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
  have hCp' : |direction K (fun q => direction K (full A) e1 q) e2 ((y, x, t'), ε)| ≤ max C0 0 := by
    have h := hC0 ((y, x, t'), ε) ⟨hp'K, hp'Cb⟩
    have h' : |direction K (fun q => direction K (full A) e1 q) e2 ((y, x, t'), ε)| ≤ C0 := by
      simpa only [Real.norm_eq_abs] using h
    exact h'.trans (le_max_left _ _)
  let b : BoxPoint := (((0 : ℝ), (0 : ℝ), P.T), (0 : ℝ))
  have eb (q : BoxPoint) : q + b = ((q.1.1, q.1.2.1, q.1.2.2 + P.T), q.2) := by
    ext <;> simp [b]
  have db (q : BoxPoint) : q + b ∈ K ↔ q ∈ K := by
    rw [eb]
    exact and_congr (and_congr_right (fun _ => ProtoR42.rightClosed_shift i q.1.2)) Iff.rfl
  have hfper : ∀ q ∈ K, full A (q + b) = full A q := by
    intro q hq; rw [eb]; exact pa q hq
  have hG1per : ∀ q ∈ K, (fun q => direction K (full A) e1 q) (q + b)
      = direction K (full A) e1 q := by
    intro q hq; exact direction_shift db hfper e1 q hq
  have hstep : ∀ s : ℝ, (x, s) ∈ rightClosed P.x0 →
      direction K (fun q => direction K (full A) e1 q) e2 ((y, x, s + P.T), ε)
        = direction K (fun q => direction K (full A) e1 q) e2 ((y, x, s), ε) := by
    intro s hs
    have hq : (((y, x, s), ε) : BoxPoint) ∈ K := ⟨⟨hy, hs⟩, hε⟩
    have := direction_shift db hG1per e2 (((y, x, s), ε)) hq
    simpa only [eb] using this
  have hred := ProtoR42.shift_iterate (D := rightClosed P.x0) (T := P.T) (x := x)
    (g := fun s => direction K (fun q => direction K (full A) e1 q) e2 ((y, x, s), ε))
    (ProtoR42.rightClosed_shift i) hstep k t hxD
  have heq : direction K (fun q => direction K (full A) e1 q) e2 ((y, x, t), ε)
      = direction K (fun q => direction K (full A) e1 q) e2 ((y, x, t'), ε) := by
    have h := hred.2
    have ht' : t + (k : ℝ) * P.T = t' := by simp only [t']
    rw [ht'] at h
    exact h.symm
  rw [heq]
  exact hCp'
lemma hessian_bound_of_partial_c (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (Cij : Fin 4 → Fin 4 → ℝ)
    (hC : ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0), ∀ i j : Fin 4,
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0))
            (full A) (edir i) q) (edir j) p| ≤ Cij i j)
    (_hC0 : ∀ i j : Fin 4, 0 ≤ Cij i j)
    {p : BoxPoint} (hp : p ∈ box P.stateLo P.stateHi E (rightClosed P.x0))
    (v w : BoxPoint) :
    |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
        (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full A) v q) w p|
      ≤ (∑ i : Fin 4, ∑ j : Fin 4, Cij i j) * ‖v‖ * ‖w‖ := by
  let K := box P.stateLo P.stateHi E (rightClosed P.x0)
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  rw [second_direction_decomp K (full A) huK hA hp v w]
  calc |∑ i : Fin 4, ∑ j : Fin 4, ecomp v i * ecomp w j *
          direction K (fun q => direction K (full A) (edir i) q) (edir j) p|
      ≤ ∑ i : Fin 4, |∑ j : Fin 4, ecomp v i * ecomp w j *
          direction K (fun q => direction K (full A) (edir i) q) (edir j) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, |ecomp v i * ecomp w j *
          direction K (fun q => direction K (full A) (edir i) q) (edir j) p| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖v‖ * ‖w‖ * Cij i j := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        have habs : |ecomp v i * ecomp w j *
            direction K (fun q => direction K (full A) (edir i) q) (edir j) p|
            = |ecomp v i| * |ecomp w j| *
              |direction K (fun q => direction K (full A) (edir i) q) (edir j) p| := by
          simp only [abs_mul, mul_assoc]
        rw [habs]
        have h1 : |ecomp v i| ≤ ‖v‖ := abs_ecomp v i
        have h2 : |ecomp w j| ≤ ‖w‖ := abs_ecomp w j
        have h3 : |direction K (fun q => direction K (full A) (edir i) q) (edir j) p|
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
theorem hessian_uniform_bound_c (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (rightClosed P.x0)) :
    ∃ H, 0 ≤ H ∧ ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0), ∀ v w : BoxPoint,
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full A) v q) w p|
        ≤ H * ‖v‖ * ‖w‖ := by
  let Cij : Fin 4 → Fin 4 → ℝ := fun a b =>
    Classical.choose (second_partial_uniform_c (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i A hA pa (edir a) (edir b))
  have hCij0 : ∀ a b : Fin 4, 0 ≤ Cij a b := fun a b =>
    (Classical.choose_spec (second_partial_uniform_c (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i A hA pa (edir a) (edir b))).1
  have hCij : ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0), ∀ a b : Fin 4,
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0))
            (full A) (edir a) q) (edir b) p| ≤ Cij a b := fun p hp a b =>
    (Classical.choose_spec (second_partial_uniform_c (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i A hA pa (edir a) (edir b))).2 p hp
  refine ⟨∑ a : Fin 4, ∑ b : Fin 4, Cij a b, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hCij0 a b))
  · intro p hp v w
    exact hessian_bound_of_partial_c (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i A hA Cij hCij hCij0 hp v w
set_option maxHeartbeats 4000000 in
theorem hessian_uniform_bound_fp (i : Inputs P φm φp p₀ E) :
    ∃ H, 0 ≤ H ∧ ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0), ∀ v w : BoxPoint,
      |direction (box P.stateLo P.stateHi E (rightClosed P.x0))
          (fun q => direction (box P.stateLo P.stateHi E (rightClosed P.x0)) (full P.fp) v q) w p|
        ≤ H * ‖v‖ * ‖w‖ :=
  hessian_uniform_bound_c (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i P.fp i.hfp i.pfp
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
abbrev Kbox (P : EquationData) (E : ℝ) : Set BoxPoint :=
  box P.stateLo P.stateHi E (rightClosed P.x0)
noncomputable def eu : BoxPoint := (((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ))
noncomputable def cu_fp (P : EquationData) (E : ℝ) (p : BoxPoint) : ℝ :=
  direction (Kbox P E) (full P.fp) eu p
theorem cu_diff_bound_fp (i : Inputs P φm φp p₀ E) (H : ℝ)
    (hH : ∀ p ∈ Kbox P E, ∀ v w : BoxPoint,
      |direction (Kbox P E) (fun q => direction (Kbox P E) (full P.fp) v q) w p|
        ≤ H * ‖v‖ * ‖w‖)
    (p0 p1 : BoxPoint)
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, p0 + θ • (p1 - p0) ∈ Kbox P E) :
    |cu_fp P E p1 - cu_fp P E p0| ≤ H * ‖p1 - p0‖ := by
  let K := Kbox P E
  let G : BoxPoint → ℝ := cu_fp P E
  let Δ : BoxPoint := p1 - p0
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hG : ContDiffOn ℝ 1 G K := by
    dsimp only [G, cu_fp, K, Kbox]
    exact direction_smooth (n := (1 : ℕ)) huK i.hfp eu
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun θ => G (p0 + θ • Δ))
        (direction K G Δ (p0 + θ • Δ)) (Icc (0 : ℝ) 1) θ := by
    intro θ hθ
    have hγ : HasDerivWithinAt (fun θ : ℝ => p0 + θ • Δ) Δ (Icc (0 : ℝ) 1) θ := by
      have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) θ := hasDerivAt_id θ
      have h : HasDerivAt (fun x : ℝ => x • Δ) Δ θ := by
        simpa only [one_smul] using hid.smul_const Δ
      simpa only using h.const_add p0 |>.hasDerivWithinAt
    have hGat : HasFDerivWithinAt G (fderivWithin ℝ G K (p0 + θ • Δ)) K (p0 + θ • Δ) :=
      (hG.differentiableOn one_ne_zero (p0 + θ • Δ) (hseg θ hθ)).hasFDerivWithinAt
    have hcomp := hGat.comp_hasDerivWithinAt (x := θ) hγ hseg
    simpa only [direction, G, Function.comp_def] using hcomp
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1, ‖direction K G Δ (p0 + θ • Δ)‖ ≤ H * ‖Δ‖ := by
    intro θ hθ
    have h := hH (p0 + θ • Δ) (hseg θ hθ) eu Δ
    rw [Real.norm_eq_abs]
    calc |direction K G Δ (p0 + θ • Δ)|
        ≤ H * ‖eu‖ * ‖Δ‖ := h
      _ = H * ‖Δ‖ := by norm_num [eu]
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hval : G (p0 + 1 • Δ) - G (p0 + 0 • Δ) = cu_fp P E p1 - cu_fp P E p0 := by
    dsimp only [G, cu_fp, Δ, K]
    have hp1 : p0 + (p1 - p0) = p1 := by abel
    simp only [one_smul, zero_smul, add_zero, hp1]
  have hp1 : p0 + Δ = p1 := by dsimp only [Δ]; abel
  have hMVT' : ‖cu_fp P E p1 - cu_fp P E p0‖ ≤ H * ‖Δ‖ * ‖(1 : ℝ) - 0‖ := by
    simpa only [G, one_smul, zero_smul, add_zero, hp1] using hMVT
  rw [Real.norm_eq_abs] at hMVT'
  calc |cu_fp P E p1 - cu_fp P E p0| ≤ H * ‖Δ‖ * ‖(1 : ℝ) - 0‖ := hMVT'
    _ = H * ‖p1 - p0‖ := by simp only [Δ, sub_zero, norm_one, mul_one]
end DiplomPhysical.Pullback.Rev101FP
namespace DiplomPhysical.Pullback.Rev101FP
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem state_path_hasDerivWithinAt_fp (i : Inputs P φm φp p₀ E)
    (p X t ξ : ℝ) {s : ℝ} (hs : s ∈ Icc (Qp ξ t) 0)
    (hseg : ∀ τ ∈ Icc (Qp ξ t) 0, ((p + τ, X, t), (0 : ℝ)) ∈ Kbox P E) :
    HasDerivWithinAt (fun τ : ℝ => P.fp (p + τ) X t 0) (cu_fp P E ((p + s, X, t), 0))
      (Icc (Qp ξ t) 0) s := by
  let K := Kbox P E
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hγ0 : HasDerivAt (fun τ : ℝ => ((p + τ, X, t), (0 : ℝ))) eu s := by
    have h1 : HasDerivAt (fun τ : ℝ => p + τ) 1 s := (hasDerivAt_id s).const_add p
    have h2 : HasDerivAt (fun τ : ℝ => X) 0 s := hasDerivAt_const s X
    have h3 : HasDerivAt (fun τ : ℝ => t) 0 s := hasDerivAt_const s t
    have h4 : HasDerivAt (fun τ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s (0 : ℝ)
    simpa only [eu] using ((h1.prodMk (h2.prodMk h3)).prodMk h4)
  have hγ : HasDerivWithinAt (fun τ : ℝ => ((p + τ, X, t), (0 : ℝ))) eu (Icc (Qp ξ t) 0) s :=
    hγ0.hasDerivWithinAt
  have hF : HasFDerivWithinAt (full P.fp) (fderivWithin ℝ (full P.fp) K ((p + s, X, t), 0)) K ((p + s, X, t), 0) :=
    (i.hfp.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0) ((p + s, X, t), 0) (hseg s hs)).hasFDerivWithinAt
  have hcomp := hF.comp_hasDerivWithinAt (x := s) hγ hseg
  exact hcomp
end DiplomPhysical.Pullback.Rev101FP
namespace DiplomPhysical.Pullback.Rev101FP
open DiplomPhysical.Pullback.Rev98JcCompare
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem Jc_diff_bound2 (c : ℝ → ℝ → ℝ → ℝ → ℝ) (cu : ℝ → ℝ → ℝ) (p e X a q t C : ℝ)
    (hq : q ≤ 0)
    (hF : ∀ s ∈ Icc q 0,
      HasDerivWithinAt (fun s => c (p + s) X t 0 - c (e + s) a t 0)
        (cu (p + s) X - cu (e + s) a) (Icc q 0) s)
    (hbound : ∀ s ∈ Icc q 0, |cu (p + s) X - cu (e + s) a| ≤ C) :
    |Jc c p X q t - Jc c e a q t| ≤ C * |q| := by
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF hbound
    (convex_Icc q 0) (show (0 : ℝ) ∈ Icc q 0 by exact ⟨hq, le_rfl⟩)
    (show q ∈ Icc q 0 by exact ⟨le_rfl, hq⟩)
  have hval : (fun s => c (p + s) X t 0 - c (e + s) a t 0) q
      - (fun s => c (p + s) X t 0 - c (e + s) a t 0) 0
      = Jc c p X q t - Jc c e a q t := by
    unfold Jc
    simp only [add_zero]
    ring
  rw [hval] at hMVT
  simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonpos hq] using hMVT
set_option maxHeartbeats 8000000 in
theorem Jc_fp_bound_of_stay (i : Inputs P φm φp p₀ E) :
    ∃ H, 0 ≤ H ∧
      ∀ {p e X a t ξ : ℝ}, X ∈ Icc a 1 → a = P.x0 t → Qp ξ t ≤ 0 →
        (∀ r ∈ Icc (Qp ξ t) 0, p + r ∈ Icc P.stateLo P.stateHi) →
        (∀ r ∈ Icc (Qp ξ t) 0, e + r ∈ Icc P.stateLo P.stateHi) →
        |Jc P.fp p X (Qp ξ t) t - Jc P.fp e a (Qp ξ t) t|
          ≤ H * (|p - e| + |X - a|) * |Qp ξ t| := by
  obtain ⟨H, hH0, hH⟩ := hessian_uniform_bound_fp
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨H, hH0, ?_⟩
  intro p e X a t ξ hXmem ha hQneg hXstay hEstay
  let K := Kbox P E
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hXrc : (X, t) ∈ rightClosed P.x0 := by
    refine ⟨?_, hXmem.2⟩
    rw [ha] at hXmem; exact hXmem.1
  have hArc : (a, t) ∈ rightClosed P.x0 := by
    rw [ha]; exact ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hsegX : ∀ s ∈ Icc (Qp ξ t) 0, ((p + s, X, t), (0 : ℝ)) ∈ K := by
    intro s hs
    exact ⟨⟨hXstay s hs, hXrc⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hsegE : ∀ s ∈ Icc (Qp ξ t) 0, ((e + s, a, t), (0 : ℝ)) ∈ K := by
    intro s hs
    exact ⟨⟨hEstay s hs, hArc⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hF : ∀ s ∈ Icc (Qp ξ t) 0,
      HasDerivWithinAt (fun s : ℝ => P.fp (p + s) X t 0 - P.fp (e + s) a t 0)
        (cu_fp P E ((p + s, X, t), 0) - cu_fp P E ((e + s, a, t), 0))
        (Icc (Qp ξ t) 0) s := by
    intro s hs
    exact (state_path_hasDerivWithinAt_fp (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i p X t ξ hs hsegX).sub
      (state_path_hasDerivWithinAt_fp (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i e a t ξ hs hsegE)
  have hbound : ∀ s ∈ Icc (Qp ξ t) 0,
      |cu_fp P E ((p + s, X, t), 0) - cu_fp P E ((e + s, a, t), 0)|
        ≤ H * (|p - e| + |X - a|) := by
    intro s hs
    have hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
        ((e + s, a, t), (0 : ℝ)) + θ • (((p + s, X, t), (0 : ℝ)) - ((e + s, a, t), (0 : ℝ)))
          ∈ K := by
      intro θ hθ
      have hstate0 : e + s ∈ Icc P.stateLo P.stateHi := hEstay s hs
      have hstate1 : p + s ∈ Icc P.stateLo P.stateHi := hXstay s hs
      have hstate : (1 - θ) * (e + s) + θ * (p + s) ∈ Icc P.stateLo P.stateHi := by
        have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
        have h2 : 0 ≤ θ := hθ.1
        constructor
        · have := mul_le_mul_of_nonneg_left hstate0.1 h1
          have := mul_le_mul_of_nonneg_left hstate1.1 h2
          nlinarith
        · have := mul_le_mul_of_nonneg_left hstate0.2 h1
          have := mul_le_mul_of_nonneg_left hstate1.2 h2
          nlinarith
      have hx : (1 - θ) * a + θ * X ∈ Icc a 1 := by
        have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
        have h2 : 0 ≤ θ := hθ.1
        constructor
        · nlinarith [mul_nonneg h2 (sub_nonneg.mpr hXmem.1)]
        · nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hXmem.1), hXmem.2]
      have hrepr : ((e + s, a, t), (0 : ℝ)) + θ • (((p + s, X, t), (0 : ℝ)) - ((e + s, a, t), (0 : ℝ)))
          = (((1 - θ) * (e + s) + θ * (p + s), (1 - θ) * a + θ * X, t), (0 : ℝ)) := by
        ext <;> simp only [Prod.mk_add_mk, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul] <;> ring
      rw [hrepr]
      exact ⟨⟨hstate, ⟨by rw [← ha]; exact hx.1, hx.2⟩⟩, ⟨le_rfl, i.hE.le⟩⟩
    have hC := cu_diff_bound_fp (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i H hH
      ((e + s, a, t), (0 : ℝ)) ((p + s, X, t), (0 : ℝ)) hseg
    have hvec : ((p + s, X, t), (0 : ℝ)) - ((e + s, a, t), (0 : ℝ))
        = (((p - e, X - a, (0 : ℝ)), (0 : ℝ)) : BoxPoint) := by
      ext <;> simp
    have hnorm : ‖((p + s, X, t), (0 : ℝ)) - ((e + s, a, t), (0 : ℝ))‖ ≤ |p - e| + |X - a| := by
      rw [hvec]
      exact DiplomPhysical.Pullback.Rev93.norm_box_le
        (le_add_of_nonneg_right (abs_nonneg (X - a)))
        (le_add_of_nonneg_left (abs_nonneg (p - e)))
        (by simp only [abs_zero]; positivity)
        (by simp only [abs_zero]; positivity)
    refine hC.trans ?_
    exact mul_le_mul_of_nonneg_left hnorm hH0
  have hJ := Jc_diff_bound2 (c := P.fp) (cu := fun y x => cu_fp P E ((y, x, t), 0)) (p := p) (e := e)
    (X := X) (a := a) (q := Qp ξ t) (t := t) (C := H * (|p - e| + |X - a|)) hQneg hF hbound
  simpa only [Jc] using hJ
end DiplomPhysical.Pullback.Rev101FP
namespace DiplomPhysical.Pullback.Rev101FP
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 4000000 in
theorem phi_value_gap (i : Inputs P φm φp p₀ E) :
    ∃ M, 0 ≤ M ∧ ∀ t : ℝ, ∀ X : ℝ, P.x0 t ≤ X → X < 1 →
      |φp X t - φp (P.x0 t) t| ≤ M * |X - P.x0 t| := by
  obtain ⟨K, hK, hT1⟩ := DiplomPhysical.Pullback.Rev86.T1 (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  have hcont : Continuous (fun t => φp (P.x0 t) t) := by
    have hc3 := DiplomPhysical.Pullback.JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
    exact hc3.continuousOn.comp_continuous
      ((i.h.geometry.interface_continuous.prodMk continuous_id)) (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
  obtain ⟨B, hB, hsup⟩ := DiplomPhysical.Pullback.WeightedSource.trace_slope_bound
    (A := P.Ap) (f := P.fp) (e := fun t => φp (P.x0 t) t) (x₀ := P.x0) (D := rightClosed P.x0)
    (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T)
    i.hE.le i.h.geometry.period_pos hcont i.h.geometry.interface_continuous
    (fun t => by
      have hx : P.x0 (t + P.T) = P.x0 t := i.h.geometry.interface_periodic t
      have hp := i.h.periodic_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
      simpa only [hx] using hp)
    i.h.geometry.interface_periodic
    (fun t => i.h.range_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun t => ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
    (fun t => (i.h.sign_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).ne)
    ((i.hAp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuousOn)
    ((i.hfp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuousOn) i.pAp i.pfp
  refine ⟨B + 2 * K + 1, by positivity, fun t X hX0 hX1 => ?_⟩
  have hd : |DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t| ≤ B := hsup t
  have h := hT1 t X hX0 hX1
  have hsub : X - P.x0 t = X - P.x0 t := rfl
  have hXa : 0 ≤ X - P.x0 t := by linarith
  have hXa2 : X - P.x0 t ≤ 2 := by
    have ha : -1 < P.x0 t := (i.h.geometry.interface_inside t).1
    linarith
  have hXaabs : |X - P.x0 t| = X - P.x0 t := abs_of_nonneg hXa
  rw [hXaabs] at h ⊢
  have hd' : |DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t| ≤ B := hd
  have hstep : |φp X t - φp (P.x0 t) t| ≤ K * (X - P.x0 t) ^ 2 + (X - P.x0 t) * |DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t| := by
    have hdecomp : φp X t - φp (P.x0 t) t
        = (φp X t - φp (P.x0 t) t - (X - P.x0 t) * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t)
          + (X - P.x0 t) * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t := by ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    have hmul : |(X - P.x0 t) * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t|
        = (X - P.x0 t) * |DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t| := by
      rw [abs_mul, abs_of_nonneg hXa]
    rw [hmul]
    linarith [h]
  calc |φp X t - φp (P.x0 t) t|
      ≤ K * (X - P.x0 t) ^ 2 + (X - P.x0 t) * B := by
        have := mul_le_mul_of_nonneg_left hd' hXa
        linarith [hstep]
    _ ≤ (B + 2 * K + 1) * (X - P.x0 t) := by
        have hkw : K * (X - P.x0 t) ^ 2 ≤ 2 * K * (X - P.x0 t) := by
          nlinarith [mul_nonneg hK hXa, mul_nonneg hK (sub_nonneg.mpr hXa2)]
        nlinarith [hkw, hB, hXa]
open DiplomPhysical.Pullback.Rev98JcCompare
open DiplomPhysical.Pullback.Rev99XSegmentStay
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem mixed_term_fp_actual_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → 0 < ξ → P.x0 t + ε * ξ < 1 →
        0 < s → s ≤ ε → s ≤ ε₀ →
        |s * (Jc P.fp (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) (Qp ξ t) t
              - Jc P.fp (φp (P.x0 t) t) (P.x0 t) (Qp ξ t) t)| ≤ C * s ^ 2 := by
  obtain ⟨H, hH0, hH⟩ := Jc_fp_bound_of_stay (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i
  obtain ⟨ε₀, hε₀, hε₀E, hstay⟩ := XSegmentStay_true (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨M, hM, hgap⟩ := phi_value_gap (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨κ, hκ, dec⟩ := DiplomPhysical.Pullback.HalfDecay.physical_profile_decay (P := P)
    (φm := φm) (φp := φp) (p₀ := p₀) i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨B, hB0, hB⟩ := DiplomPhysical.Pullback.Rev96G2SecondOrder.poly_exp_bound hκ
  have hH0' : 0 ≤ P.stateHi - P.stateLo := by linarith [state_interval_nondegenerate i.h]
  refine ⟨H * (M + 1) * ((P.stateHi - P.stateLo) * B), by positivity, ε₀, hε₀, hε₀E, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse hs0
  have hst := hstay t ε ξ s hε hξ hX hs hse hs0
  let X : ℝ := P.x0 t + s * ξ
  have haX : P.x0 t ≤ X := by dsimp only [X]; nlinarith [mul_nonneg hs.le hξ.le]
  have hX1 : X < 1 := by
    have hsξ : s * ξ ≤ ε * ξ := mul_le_mul_of_nonneg_right hse hξ.le
    dsimp only [X]; linarith
  have hXmem : X ∈ Icc (P.x0 t) 1 := ⟨haX, hX1.le⟩
  have hQneg : Qp ξ t ≤ 0 := ((q.R t).amplitude ξ hξ.le).2.le
  have hJ := hH (p := φp X t) (e := φp (P.x0 t) t) (X := X) (a := P.x0 t) (t := t) (ξ := ξ)
    hXmem rfl hQneg hst.1 hst.2
  have hgapX : |φp X t - φp (P.x0 t) t| ≤ M * |X - P.x0 t| := hgap t X haX hX1
  have hXa : X - P.x0 t = s * ξ := by dsimp only [X]; ring
  have hXa0 : 0 ≤ s * ξ := mul_nonneg hs.le hξ.le
  have hXaabs : |X - P.x0 t| = s * ξ := by rw [hXa, abs_of_nonneg hXa0]
  have hsum : |φp X t - φp (P.x0 t) t| + |X - P.x0 t| ≤ (M + 1) * (s * ξ) := by
    rw [hXaabs] at hgapX ⊢
    nlinarith [hgapX, hM, hXa0]
  have hQdec : |Qp ξ t| ≤ (P.stateHi - P.stateLo) * Real.exp (-κ * ξ) :=
    (dec t (fun ξ => Qm ξ t) (fun ξ => Qp ξ t) (q.L t) (q.R t)).2 ξ hξ.le
  have hJ2 : |Jc P.fp (φp X t) X (Qp ξ t) t - Jc P.fp (φp (P.x0 t) t) (P.x0 t) (Qp ξ t) t|
      ≤ H * ((M + 1) * (s * ξ)) * ((P.stateHi - P.stateLo) * Real.exp (-κ * ξ)) := by
    calc |Jc P.fp (φp X t) X (Qp ξ t) t - Jc P.fp (φp (P.x0 t) t) (P.x0 t) (Qp ξ t) t|
        ≤ H * (|φp X t - φp (P.x0 t) t| + |X - P.x0 t|) * |Qp ξ t| := hJ
      _ ≤ H * ((M + 1) * (s * ξ)) * ((P.stateHi - P.stateLo) * Real.exp (-κ * ξ)) := by
          have hHsum : H * (|φp X t - φp (P.x0 t) t| + |X - P.x0 t|)
              ≤ H * ((M + 1) * (s * ξ)) := mul_le_mul_of_nonneg_left hsum hH0
          exact mul_le_mul hHsum hQdec (abs_nonneg _) (mul_nonneg hH0 (by positivity))
  have hBξ : ξ * Real.exp (-κ * ξ) ≤ B := by
    have h := hB ξ hξ.le
    nlinarith [Real.exp_pos (-κ * ξ)]
  calc |s * (Jc P.fp (φp X t) X (Qp ξ t) t - Jc P.fp (φp (P.x0 t) t) (P.x0 t) (Qp ξ t) t)|
      = s * |Jc P.fp (φp X t) X (Qp ξ t) t - Jc P.fp (φp (P.x0 t) t) (P.x0 t) (Qp ξ t) t| := by
        rw [abs_mul, abs_of_pos hs]
    _ ≤ s * (H * ((M + 1) * (s * ξ)) * ((P.stateHi - P.stateLo) * Real.exp (-κ * ξ))) :=
        mul_le_mul_of_nonneg_left hJ2 hs.le
    _ = H * (M + 1) * (P.stateHi - P.stateLo) * (s ^ 2) * (ξ * Real.exp (-κ * ξ)) := by ring
    _ ≤ H * (M + 1) * (P.stateHi - P.stateLo) * (s ^ 2) * B := by
        have hcoef : 0 ≤ H * (M + 1) * (P.stateHi - P.stateLo) * (s ^ 2) := by positivity
        exact mul_le_mul_of_nonneg_left hBξ hcoef
    _ = H * (M + 1) * ((P.stateHi - P.stateLo) * B) * s ^ 2 := by ring
end DiplomPhysical.Pullback.Rev101FP
