import SingularPerturbation.FirstOrder.Rev122LeftUt2RegMxx
import SingularPerturbation.FirstOrder.Rev58ExpTail

set_option autoImplicit false
set_option maxHeartbeats 16000000
open Set Filter
open scoped Topology ContDiff
open Diplom
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.Rev121LeftG2Decomp
open DiplomPhysical.Pullback.Rev122LeftUt2RegMxx
namespace DiplomPhysical.Pullback.Rev123LeftTaylor
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
abbrev KboxL (P : EquationData) (E : ℝ) : Set BoxPoint :=
  box P.stateLo P.stateHi E (leftClosed P.x0)
theorem fderiv_uniform_bound_left (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (KboxL P E))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0)) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ KboxL P E,
      ‖fderivWithin ℝ (full A) (KboxL P E) p‖ ≤ C := by
  let K := KboxL P E
  let Cb : Set BoxPoint := (Icc P.stateLo P.stateHi ×ˢ
    (Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T)) ×ˢ Icc 0 E
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hcont : ContinuousOn (fderivWithin ℝ (full A) K) K :=
    hA.continuousOn_fderivWithin huK (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hKc : IsClosed K :=
    (isClosed_Icc.prod (ProtoR42.leftClosed_isClosed i)).prod isClosed_Icc
  have hCbc : IsClosed Cb :=
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).prod isClosed_Icc
  have hCbcpt : IsCompact Cb :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  have hcomp : IsCompact (K ∩ Cb) := hCbcpt.of_isClosed_subset (hKc.inter hCbc) inter_subset_right
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono inter_subset_left)
  have eb : ∀ q : BoxPoint, q + ((0, 0, P.T), 0) = ((q.1.1, q.1.2.1, q.1.2.2 + P.T), q.2) := by
    intro q; ext <;> simp
  have ha : ∀ q : BoxPoint, q + ((0, 0, P.T), 0) ∈ K ↔ q ∈ K := by
    intro q
    rw [eb]
    exact and_congr (and_congr_right (fun _ => ProtoR42.leftClosed_shift i _)) Iff.rfl
  have hf : ∀ q ∈ K, full A (q + ((0, 0, P.T), 0)) = full A q := by
    intro q hq
    rw [eb]
    exact pa q hq
  refine ⟨max C0 0, le_max_right _ _, ?_⟩
  rintro ⟨⟨y, x, t⟩, ε⟩ ⟨⟨hy, hxt⟩, hε⟩
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico i.h.geometry.period_pos t 0
  have ht' : t - k • P.T ∈ Icc (0 : ℝ) P.T := ⟨hk.1, by simpa using hk.2.le⟩
  have hshift : fderivWithin ℝ (full A) K ((y, x, t - k • P.T), ε)
      = fderivWithin ℝ (full A) K ((y, x, t), ε) := by
    apply ContinuousLinearMap.ext
    intro v
    have hstep' : ∀ s : ℝ, (x, s) ∈ leftClosed P.x0 →
        direction K (full A) v ((y, x, s + P.T), ε)
          = direction K (full A) v ((y, x, s), ε) := by
      intro s hs
      have hmem : ((y, x, s), ε) ∈ K := ⟨⟨hy, hs⟩, hε⟩
      have h := SideJets.direction_shift ha hf v ((y, x, s), ε) hmem
      rwa [eb] at h
    have hred := ProtoR42.shift_iterate (D := leftClosed P.x0) (T := P.T) (x := x)
      (fun p => ProtoR42.leftClosed_shift i p)
      (g := fun s => direction K (full A) v ((y, x, s), ε)) hstep' (-k) t hxt
    have he : t + (((-k : ℤ)) : ℝ) * P.T = t - k • P.T := by rw [zsmul_eq_mul]; push_cast; ring
    have hfinal : direction K (full A) v ((y, x, t - k • P.T), ε)
        = direction K (full A) v ((y, x, t), ε) := by
      rw [← he]; exact hred.2
    simpa only [direction] using hfinal
  have hxeq : P.x0 (t - k • P.T) = P.x0 t := by
    have hper : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic
    simpa only [sub_eq_add_neg, zsmul_eq_mul] using hper.sub_zsmul_eq (x := t) k
  have hD' : (x, t - k • P.T) ∈ leftClosed P.x0 := by
    refine ⟨hxt.1, ?_⟩
    rw [hxeq]; exact hxt.2
  have hp'K : ((y, x, t - k • P.T), ε) ∈ K := ⟨⟨hy, hD'⟩, hε⟩
  have hp'Cb : ((y, x, t - k • P.T), ε) ∈ Cb := by
    refine ⟨⟨hy, ⟨?_, ht'⟩⟩, hε⟩
    exact (ProtoR42.leftClosed_sub_box i hD').1
  have hbound := hC0 ((y, x, t - k • P.T), ε) ⟨hp'K, hp'Cb⟩
  rw [← hshift]
  exact hbound.trans (le_max_left _ _)
theorem second_partial_uniform_left (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (KboxL P E))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0))
    (e1 e2 : BoxPoint) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ KboxL P E,
      |direction (KboxL P E) (fun q => direction (KboxL P E) (full A) e1 q) e2 p| ≤ C := by
  let K := KboxL P E
  let Cb : Set BoxPoint := (Icc P.stateLo P.stateHi ×ˢ
    (Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T)) ×ˢ Icc 0 E
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hG1 : ContDiffOn ℝ 1 (fun q => direction K (full A) e1 q) K :=
    direction_smooth (n := 1) huK hA e1
  have hH : ContDiffOn ℝ 0
      (fun p => direction K (fun q => direction K (full A) e1 q) e2 p) K :=
    direction_smooth (n := 0) huK hG1 e2
  have hHcont : ContinuousOn (fun p => direction K (fun q => direction K (full A) e1 q) e2 p) K :=
    hH.continuousOn
  have hKc : IsClosed K :=
    (isClosed_Icc.prod (ProtoR42.leftClosed_isClosed i)).prod isClosed_Icc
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
  have hxeq : P.x0 t' = P.x0 t := by
    have hper : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic
    rw [ht'eq]; exact hper.sub_zsmul_eq k0
  have hD' : (x, t') ∈ leftClosed P.x0 := ⟨hxD.1, by rw [hxeq]; exact hxD.2⟩
  have hp'K : ((y, x, t'), ε) ∈ K := ⟨⟨hy, hD'⟩, hε⟩
  have hp'Cb : ((y, x, t'), ε) ∈ Cb := ⟨⟨hy, ⟨(ProtoR42.leftClosed_sub_box i hD').1, ht'I⟩⟩, hε⟩
  have hCp' : |direction K (fun q => direction K (full A) e1 q) e2 ((y, x, t'), ε)| ≤ max C0 0 := by
    have h := hC0 ((y, x, t'), ε) ⟨hp'K, hp'Cb⟩
    have h' : |direction K (fun q => direction K (full A) e1 q) e2 ((y, x, t'), ε)| ≤ C0 := by
      simpa only [Real.norm_eq_abs] using h
    exact h'.trans (le_max_left _ _)
  let b : BoxPoint := (((0 : ℝ), (0 : ℝ), P.T), (0 : ℝ))
  have eb (q : BoxPoint) : q + b = ((q.1.1, q.1.2.1, q.1.2.2 + P.T), q.2) := by ext <;> simp [b]
  have db (q : BoxPoint) : q + b ∈ K ↔ q ∈ K := by
    rw [eb]
    exact and_congr (and_congr_right (fun _ => ProtoR42.leftClosed_shift i q.1.2)) Iff.rfl
  have hfper : ∀ q ∈ K, full A (q + b) = full A q := by
    intro q hq; rw [eb]; exact pa q hq
  have hG1per : ∀ q ∈ K, (fun q => direction K (full A) e1 q) (q + b)
      = direction K (full A) e1 q :=
    fun q hq => direction_shift db hfper e1 q hq
  have hstep : ∀ s : ℝ, (x, s) ∈ leftClosed P.x0 →
      direction K (fun q => direction K (full A) e1 q) e2 ((y, x, s + P.T), ε)
        = direction K (fun q => direction K (full A) e1 q) e2 ((y, x, s), ε) := by
    intro s hs
    have hq : (((y, x, s), ε) : BoxPoint) ∈ K := ⟨⟨hy, hs⟩, hε⟩
    simpa only [eb] using direction_shift db hG1per e2 (((y, x, s), ε)) hq
  have hred := ProtoR42.shift_iterate (D := leftClosed P.x0) (T := P.T) (x := x)
    (g := fun s => direction K (fun q => direction K (full A) e1 q) e2 ((y, x, s), ε))
    (ProtoR42.leftClosed_shift i) hstep k t hxD
  have heq : direction K (fun q => direction K (full A) e1 q) e2 ((y, x, t), ε)
      = direction K (fun q => direction K (full A) e1 q) e2 ((y, x, t'), ε) := by
    have h := hred.2
    have ht' : t + (k : ℝ) * P.T = t' := by simp only [t']
    rw [ht'] at h
    exact h.symm
  rw [heq]
  exact hCp'
theorem hessian_uniform_bound_left (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (KboxL P E))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (leftClosed P.x0)) :
    ∃ H, 0 ≤ H ∧ ∀ p ∈ KboxL P E, ∀ v w : BoxPoint,
      |direction (KboxL P E) (fun q => direction (KboxL P E) (full A) v q) w p|
        ≤ H * ‖v‖ * ‖w‖ := by
  let K := KboxL P E
  let edir := DiplomPhysical.Pullback.Rev94CoeffTaylor.edir
  let ecomp := DiplomPhysical.Pullback.Rev94CoeffTaylor.ecomp
  let Cij : Fin 4 → Fin 4 → ℝ := fun a b =>
    Classical.choose (second_partial_uniform_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i A hA pa (edir a) (edir b))
  have hCij0 : ∀ a b : Fin 4, 0 ≤ Cij a b := fun a b =>
    (Classical.choose_spec (second_partial_uniform_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i A hA pa (edir a) (edir b))).1
  have hCij : ∀ p ∈ K, ∀ a b : Fin 4,
      |direction K (fun q => direction K (full A) (edir a) q) (edir b) p| ≤ Cij a b :=
    fun p hp a b =>
      (Classical.choose_spec (second_partial_uniform_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i A hA pa (edir a) (edir b))).2 p hp
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  refine ⟨∑ a : Fin 4, ∑ b : Fin 4, Cij a b,
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hCij0 a b)), ?_⟩
  intro p hp v w
  rw [DiplomPhysical.Pullback.Rev94CoeffTaylor.second_direction_decomp K (full A) huK hA hp v w]
  calc |∑ a : Fin 4, ∑ b : Fin 4, ecomp v a * ecomp w b *
          direction K (fun q => direction K (full A) (edir a) q) (edir b) p|
      ≤ ∑ a : Fin 4, |∑ b : Fin 4, ecomp v a * ecomp w b *
          direction K (fun q => direction K (full A) (edir a) q) (edir b) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, |ecomp v a * ecomp w b *
          direction K (fun q => direction K (full A) (edir a) q) (edir b) p| :=
        Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖v‖ * ‖w‖ * Cij a b := by
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
        have habs : |ecomp v a * ecomp w b *
            direction K (fun q => direction K (full A) (edir a) q) (edir b) p|
            = |ecomp v a| * |ecomp w b| *
              |direction K (fun q => direction K (full A) (edir a) q) (edir b) p| := by
          simp only [abs_mul, mul_assoc]
        rw [habs]
        exact mul_le_mul
          (mul_le_mul (DiplomPhysical.Pullback.Rev94CoeffTaylor.abs_ecomp v a)
            (DiplomPhysical.Pullback.Rev94CoeffTaylor.abs_ecomp w b) (abs_nonneg _) (norm_nonneg v))
          (hCij p hp a b) (abs_nonneg _) (mul_nonneg (norm_nonneg v) (norm_nonneg w))
    _ = (∑ a : Fin 4, ∑ b : Fin 4, Cij a b) * ‖v‖ * ‖w‖ := by
        calc ∑ a : Fin 4, ∑ b : Fin 4, ‖v‖ * ‖w‖ * Cij a b
            = ∑ a : Fin 4, ‖v‖ * ‖w‖ * (∑ b : Fin 4, Cij a b) :=
                Finset.sum_congr rfl (fun a _ => (Finset.mul_sum ..).symm)
          _ = ‖v‖ * ‖w‖ * (∑ a : Fin 4, ∑ b : Fin 4, Cij a b) := (Finset.mul_sum ..).symm
          _ = (∑ a : Fin 4, ∑ b : Fin 4, Cij a b) * ‖v‖ * ‖w‖ := by ring
noncomputable def Z0L (P : EquationData) (φm Qm : ℝ → ℝ → ℝ) (t ξ : ℝ) : BoxPoint :=
  ((φm (P.x0 t) t + Qm ξ t, P.x0 t, t), (0 : ℝ))
noncomputable def ZsL (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E t ξ s : ℝ) : BoxPoint :=
  ((Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s, P.x0 t + s * ξ, t), s)
noncomputable def dZL (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E t ξ s : ℝ) : BoxPoint :=
  ((Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      - (φm (P.x0 t) t + Qm ξ t), s * ξ, (0 : ℝ)), s)
theorem ZsL_eq_add (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E t ξ s : ℝ) :
    ZsL P φm φp Qm Qp E t ξ s = Z0L P φm Qm t ξ + dZL P φm φp Qm Qp E t ξ s := by
  ext <;> simp [ZsL, Z0L, dZL]
theorem segment_in_box_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ →
        0 ≤ s → s ≤ ε →
        ∀ θ ∈ Icc (0 : ℝ) 1,
          Z0L P φm Qm t ξ + θ • dZL P φm φp Qm Qp E t ξ s ∈ KboxL P E := by
  obtain ⟨ε₀, hε₀, ρ, hρ, hε₀E, hL⟩ := Rev15.main_sampling_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse θ hθ => ?_⟩
  have hst0 := hL t ε hε hεε ξ hξ hX 0 le_rfl hε.le
  rw [DiplomPhysical.Pullback.A1Loc.UintFun_zero_val (P := P) (φm := φm)
    (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ] at hst0
  have hsts := hL t ε hε hεε ξ hξ hX s hs hse
  have hlo0 : P.stateLo ≤ φm (P.x0 t) t + Qm ξ t := by linarith [hst0.2.1]
  have hhi0 : φm (P.x0 t) t + Qm ξ t ≤ P.stateHi := by linarith [hst0.2.2]
  have hlos : P.stateLo ≤ Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s := by
    linarith [hsts.2.1]
  have hhis : Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s ≤ P.stateHi := by
    linarith [hsts.2.2]
  have hstate : (Z0L P φm Qm t ξ + θ • dZL P φm φp Qm Qp E t ξ s).1.1
      ∈ Icc P.stateLo P.stateHi := by
    simp only [Z0L, dZL, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hlo0 h1, mul_le_mul_of_nonneg_left hlos hθ.1]
    · nlinarith [mul_le_mul_of_nonneg_left hhi0 h1, mul_le_mul_of_nonneg_left hhis hθ.1]
  have hx : (Z0L P φm Qm t ξ + θ • dZL P φm φp Qm Qp E t ξ s).1.2 ∈ leftClosed P.x0 := by
    change -1 ≤ P.x0 t + θ * (s * ξ) ∧ P.x0 t + θ * (s * ξ) ≤ P.x0 (t + θ * 0)
    rw [mul_zero, add_zero]
    have hsξ_nonpos : s * ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hξ.le
    have hseξ : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
    have hθsξ : s * ξ ≤ θ * (s * ξ) := by nlinarith [hθ.2, hsξ_nonpos]
    constructor
    · linarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.1 hsξ_nonpos]
  have hεI : (Z0L P φm Qm t ξ + θ • dZL P φm φp Qm Qp E t ξ s).2 ∈ Icc 0 E := by
    simp only [Z0L, dZL, Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add]
    have hsE : s ≤ E := hse.trans (hεε.trans hε₀E)
    exact ⟨mul_nonneg hθ.1 hs, by nlinarith [hθ.2, hs, hsE]⟩
  exact ⟨⟨hstate, hx⟩, hεI⟩
theorem u_increment_and_deltaZL (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ B ≥ 1, ∀ t : ℝ, ∀ ξ : ℝ, ∀ ε : ℝ, ∀ s : ℝ,
      ξ < 0 → 0 ≤ s → s ≤ ε → ε ≤ E → -1 < P.x0 t + ε * ξ →
      |Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - (φm (P.x0 t) t + Qm ξ t)| ≤ B * (s * (1 + |ξ|)) ∧
      ‖ZsL P φm φp Qm Qp E t ξ s - Z0L P φm Qm t ξ‖ ≤ B * (s * (1 + |ξ|)) := by
  obtain ⟨Mφ, hMφ0, hMφ⟩ := phi_value_gap_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨R, hR0, hRb⟩ := Rev15.regM_uniform_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Q, hQ0, hQb⟩ := Rev15.Q1_uniform_bound_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  let B : ℝ := max 1 (Mφ + R + Q)
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB1, fun t ξ ε s hξ hs hse hεE hX => ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hspos
  · have hu0 : Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0
        = φm (P.x0 t) t + Qm ξ t := by
      rw [DiplomPhysical.Pullback.A1StateWindow.UintFun_actual_expand (P := P) (φm := φm)
        (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t 0]
      simp
    constructor
    · simp [hu0]
    · simp [ZsL, Z0L, hu0]
  have hXlo : -1 < P.x0 t + s * ξ := by
    have hseξ : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
    linarith
  have hXhi : P.x0 t + s * ξ ≤ P.x0 t := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hs hξ.le]
  have hφ : |φm (P.x0 t + s * ξ) t - φm (P.x0 t) t| ≤ Mφ * (s * |ξ|) := by
    have h := hMφ t (P.x0 t + s * ξ) ⟨hXlo.le, hXhi⟩
    have heq : P.x0 t - (P.x0 t + s * ξ) = s * |ξ| := by rw [abs_of_neg hξ]; ring
    rwa [heq] at h
  have hreg : |regM P φm E (P.x0 t + s * ξ) t| ≤ R :=
    hRb t (P.x0 t + s * ξ) ⟨hXlo, by nlinarith [mul_neg_of_pos_of_neg hspos hξ]⟩
  have hQ1 : |QlayM P φm φp Qm Qp E 1 ξ t| ≤ Q := hQb t ξ hξ.le
  have hu : |Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      - (φm (P.x0 t) t + Qm ξ t)| ≤ B * (s * (1 + |ξ|)) := by
    rw [DiplomPhysical.Pullback.A1StateWindow.UintFun_actual_expand (P := P) (φm := φm)
      (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t s]
    have hsplit : φm (P.x0 t + s * ξ) t + Qm ξ t
        + s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t)
        - (φm (P.x0 t) t + Qm ξ t)
        = (φm (P.x0 t + s * ξ) t - φm (P.x0 t) t)
          + s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t) := by ring
    rw [hsplit]
    calc |(φm (P.x0 t + s * ξ) t - φm (P.x0 t) t)
          + s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t)|
        ≤ |φm (P.x0 t + s * ξ) t - φm (P.x0 t) t|
          + |s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t)| := abs_add_le _ _
      _ ≤ Mφ * (s * |ξ|) + s * (R + Q) := by
          refine add_le_add hφ ?_
          rw [abs_mul, abs_of_nonneg hs]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hreg hQ1)) hs
      _ ≤ B * (s * (1 + |ξ|)) := by
          have hB2 : Mφ + R + Q ≤ B := le_max_right _ _
          have hs0 : 0 ≤ s := hs
          have hxi0 : 0 ≤ |ξ| := abs_nonneg ξ
          nlinarith [mul_nonneg hs0 hxi0]
  refine ⟨hu, ?_⟩
  have hsub : ZsL P φm φp Qm Qp E t ξ s - Z0L P φm Qm t ξ = dZL P φm φp Qm Qp E t ξ s := by
    rw [ZsL_eq_add, add_sub_cancel_left]
  rw [hsub]
  dsimp only [dZL]
  have h1 : s * (1 + |ξ|) ≤ B * (s * (1 + |ξ|)) :=
    le_mul_of_one_le_left (mul_nonneg hs (by linarith [abs_nonneg ξ])) hB1
  have hsξ_le : |s * ξ| ≤ B * (s * (1 + |ξ|)) := by
    rw [abs_mul, abs_of_nonneg hs]
    nlinarith [h1, hs, abs_nonneg ξ]
  have hs_le : |s| ≤ B * (s * (1 + |ξ|)) := by
    rw [abs_of_nonneg hs]
    nlinarith [h1, hs, abs_nonneg ξ]
  exact DiplomPhysical.Pullback.Rev93.norm_box_le hu hsξ_le
    (by simp only [abs_zero]; positivity) hs_le
theorem state_second_order_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ L, 0 ≤ L ∧ ∀ t : ℝ, ∀ ξ : ℝ, ∀ ε : ℝ, ∀ s : ℝ,
      0 < ε → ξ < 0 → 0 ≤ s → s ≤ ε → -1 < P.x0 t + ε * ξ →
      |Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        - (φm (P.x0 t) t + Qm ξ t)
        - s * v1L P φm φp Qm Qp E ξ t| ≤ L * (s * (1 + |ξ|)) ^ 2 := by
  obtain ⟨K1, hK1, hrem⟩ := outer_second_rem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  obtain ⟨Mreg, hMreg, hreg⟩ := regM_value_gap_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨K1 + Mreg, add_nonneg hK1 hMreg, fun t ξ ε s hε hξ hs hse hX => ?_⟩
  rw [DiplomPhysical.Pullback.A1StateWindow.UintFun_actual_expand (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t s]
  unfold v1L
  have hsplit : φm (P.x0 t + s * ξ) t + Qm ξ t
      + s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t)
      - (φm (P.x0 t) t + Qm ξ t)
      - s * (ξ * LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t
          + regM P φm E (P.x0 t) t + QlayM P φm φp Qm Qp E 1 ξ t)
      = (φm (P.x0 t + s * ξ) t - φm (P.x0 t) t
          - s * ξ * LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)
        + s * (regM P φm E (P.x0 t + s * ξ) t - regM P φm E (P.x0 t) t) := by ring
  rw [hsplit]
  have h1 := hrem t ε ξ s hε hξ hX hs hse
  have hXlo : -1 < P.x0 t + s * ξ := by
    have hseξ : ε * ξ ≤ s * ξ := mul_le_mul_of_nonpos_right hse hξ.le
    linarith
  have hXhi : P.x0 t + s * ξ ≤ P.x0 t := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hs hξ.le]
  have h2 : |s * (regM P φm E (P.x0 t + s * ξ) t - regM P φm E (P.x0 t) t)|
      ≤ Mreg * s ^ 2 * |ξ| := by
    rw [abs_mul, abs_of_nonneg hs]
    have hgap := hreg t (P.x0 t + s * ξ) ⟨hXlo.le, hXhi⟩
    have heq : P.x0 t - (P.x0 t + s * ξ) = s * |ξ| := by rw [abs_of_neg hξ]; ring
    rw [heq] at hgap
    calc s * |regM P φm E (P.x0 t + s * ξ) t - regM P φm E (P.x0 t) t|
        ≤ s * (Mreg * (s * |ξ|)) := mul_le_mul_of_nonneg_left hgap hs
      _ = Mreg * s ^ 2 * |ξ| := by ring
  have hxi1 : |ξ| ≤ (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg ξ]
  have hxi2 : |ξ| ^ 2 ≤ (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg ξ]
  calc |(φm (P.x0 t + s * ξ) t - φm (P.x0 t) t
          - s * ξ * LayerSourceJet.slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t)
        + s * (regM P φm E (P.x0 t + s * ξ) t - regM P φm E (P.x0 t) t)|
      ≤ K1 * (s * |ξ|) ^ 2 + Mreg * s ^ 2 * |ξ| :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ (K1 + Mreg) * (s * (1 + |ξ|)) ^ 2 := by
        have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
        have ht1 : K1 * (s * |ξ|) ^ 2 ≤ K1 * (s * (1 + |ξ|)) ^ 2 := by
          have : (s * |ξ|) ^ 2 ≤ (s * (1 + |ξ|)) ^ 2 := by
            rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hxi2 hs2
          exact mul_le_mul_of_nonneg_left this hK1
        have ht2 : Mreg * s ^ 2 * |ξ| ≤ Mreg * (s * (1 + |ξ|)) ^ 2 := by
          calc Mreg * s ^ 2 * |ξ|
              ≤ Mreg * s ^ 2 * (1 + |ξ|) ^ 2 :=
                mul_le_mul_of_nonneg_left hxi1 (mul_nonneg hMreg hs2)
            _ = Mreg * (s * (1 + |ξ|)) ^ 2 := by ring
        linarith
theorem deltaZL_deriv_alignment (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ →
        0 ≤ s → s ≤ ε →
        direction (KboxL P E) (full P.Am) (dZL P φm φp Qm Qp E t ξ s) (Z0L P φm Qm t ξ)
          - s * a1L P φm φp Qm Qp E t ξ
          = auL P φm Qm t ξ
              * (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
                  - (φm (P.x0 t) t + Qm ξ t)
                  - s * v1L P φm φp Qm Qp E ξ t) := by
  obtain ⟨ε₀, hε₀, ρ, hρ, hε₀E, hL⟩ := Rev15.main_sampling_left
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  refine ⟨ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse => ?_⟩
  have hst0 := hL t ε hε hεε ξ hξ hX 0 le_rfl hε.le
  rw [DiplomPhysical.Pullback.A1Loc.UintFun_zero_val (P := P) (φm := φm)
    (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ] at hst0
  have hy : φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi :=
    ⟨by linarith [hst0.2.1], by linarith [hst0.2.2]⟩
  have hA : ContDiffOn ℝ 1 (full P.Am) (KboxL P E) := i.hAm.of_le (by norm_num)
  have hx : P.x0 t ∈ Icc (-1) (P.x0 t) := ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hu : UniqueDiffWithinAt ℝ (Icc (-1) (P.x0 t)) (P.x0 t) :=
    uniqueDiffOn_Icc (i.h.geometry.interface_inside t).1 (P.x0 t) hx
  have hm : ∀ z ∈ Icc (-1) (P.x0 t), (z, t) ∈ leftClosed P.x0 := fun z hz => ⟨hz.1, hz.2⟩
  obtain ⟨hs1, hs2, hs3⟩ := InterfaceJets.actual_slices (A := P.Am) hA
    (state_interval_nondegenerate i.h) i.hE hy hx hu hm
  rw [DiplomPhysical.Pullback.Rev93.direction_decomp]
  simp only [Z0L, dZL]
  rw [← hs1, ← hs2, ← hs3]
  simp only [a1L, auL, axL, aeL]
  ring
theorem Qm_slope_poly_tail (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ K > 0, ∀ t : ℝ, ∀ ξ : ℝ, ξ < 0 →
      (1 + |ξ|) ^ 2 * |deriv (fun z => Qm z t) ξ| ≤ K := by
  obtain ⟨C, k, hC, hk, htail⟩ := DiplomPhysical.Pullback.Rev58.Qm_slope_exp_tail
    (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  set B : ℝ := max 1 (2 / k) with hB
  have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBk : 2 / k ≤ B := le_max_right _ _
  refine ⟨C * B ^ 2, mul_pos hC (pow_pos hBpos 2), fun t ξ hξ => ?_⟩
  have h1 : |deriv (fun z => Qm z t) ξ| ≤ C * Real.exp (k * ξ) := htail t ξ hξ
  set r : ℝ := |ξ| with hr
  have hrpos : 0 < r := abs_pos.mpr hξ.ne
  have hkr : k * ξ = -k * r := by rw [hr, abs_of_neg hξ]; ring
  set y : ℝ := k * r / 2 with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hA : 1 + r ≤ B * (1 + y) := by
    have hry : r = (2 / k) * y := by rw [hy]; field_simp
    have hmul : (2 / k) * y ≤ B * y := mul_le_mul_of_nonneg_right hBk hy0
    nlinarith [hmul, hB1]
  have hE : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : 1 + r ≤ B * Real.exp y := by nlinarith [hA, mul_le_mul_of_nonneg_left hE hBpos.le]
  have hsq : (1 + r) ^ 2 ≤ B ^ 2 * Real.exp (k * r) := by
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + r) h2 2
    have h2y : Real.exp y * Real.exp y = Real.exp (k * r) := by
      rw [← Real.exp_add, hy]; ring_nf
    calc (1 + r) ^ 2 ≤ (B * Real.exp y) ^ 2 := hpow
      _ = B ^ 2 * (Real.exp y * Real.exp y) := by ring
      _ = B ^ 2 * Real.exp (k * r) := by rw [h2y]
  have hkey : (1 + r) ^ 2 * Real.exp (-k * r) ≤ B ^ 2 := by
    have hone : Real.exp (k * r) * Real.exp (-k * r) = 1 := by rw [← Real.exp_add]; simp
    calc (1 + r) ^ 2 * Real.exp (-k * r)
        ≤ (B ^ 2 * Real.exp (k * r)) * Real.exp (-k * r) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = B ^ 2 * (Real.exp (k * r) * Real.exp (-k * r)) := by ring
      _ = B ^ 2 := by rw [hone, mul_one]
  rw [hkr] at h1
  calc (1 + r) ^ 2 * |deriv (fun z => Qm z t) ξ|
      ≤ (1 + r) ^ 2 * (C * Real.exp (-k * r)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = C * ((1 + r) ^ 2 * Real.exp (-k * r)) := by ring
    _ ≤ C * B ^ 2 := mul_le_mul_of_nonneg_left hkey hC.le
theorem coeff_taylor_bound_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ →
        0 ≤ s → s ≤ ε →
        |P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
            (P.x0 t + s * ξ) t s
          - A0L P φm Qm t ξ
          - s * a1L P φm φp Qm Qp E t ξ| ≤ C * (s * (1 + |ξ|)) ^ 2 := by
  obtain ⟨B, hB1, hB⟩ := u_increment_and_deltaZL (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨L, hL0, hL⟩ := state_second_order_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨Aau, hAau0, hAau⟩ := ProtoR42.state_deriv_bound (A := P.Am)
    (l := P.stateLo) (r := P.stateHi) (E := E) (T := P.T) (D := leftClosed P.x0)
    (state_interval_nondegenerate i.h) i.hE i.h.geometry.period_pos
    (ProtoR42.leftClosed_isClosed i)
    (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num)))
    (ProtoR42.leftClosed_shift i) (ProtoR42.leftClosed_sub_box i)
    (i.hAm.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) i.pAm
  obtain ⟨H, hH0, hH⟩ := hessian_uniform_bound_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i P.Am i.hAm i.pAm
  obtain ⟨εseg, hεseg, hεsegE, hsegbox⟩ := segment_in_box_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨εal, hεal, hεalE, halign⟩ := deltaZL_deriv_alignment (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  have hB0 : 0 ≤ B := by linarith
  refine ⟨H * B ^ 2 + Aau * L, by positivity, min εseg εal, lt_min hεseg hεal,
    (min_le_left _ _).trans hεsegE, ?_⟩
  intro t ε ξ s hε hεε hξ hX hs hse
  have hεseg' : ε ≤ εseg := hεε.trans (min_le_left _ _)
  have hεal' : ε ≤ εal := hεε.trans (min_le_right _ _)
  have hεE : ε ≤ E := hεseg'.trans hεsegE
  let K := KboxL P E
  let z0 := Z0L P φm Qm t ξ
  let dz := dZL P φm φp Qm Qp E t ξ s
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_left i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, z0 + θ • dz ∈ K :=
    hsegbox t ε ξ s hε hεseg' hξ hX hs hse
  have hal := halign t ε ξ s hε hεal' hξ hX hs hse
  have htay := DiplomPhysical.Pullback.Rev94CoeffTaylor.path_second_taylor K (full P.Am) huK
    i.hAm z0 dz hH0 hH hseg
  have hin := hB t ξ ε s hξ hs hse hεE hX
  have hdzEq : ZsL P φm φp Qm Qp E t ξ s - Z0L P φm Qm t ξ = dz := by
    rw [ZsL_eq_add]; simp only [dz, add_sub_cancel_left]
  have hdz : ‖dz‖ ≤ B * (s * (1 + |ξ|)) := by rw [← hdzEq]; exact hin.2
  have hstate := hL t ξ ε s hε hξ hs hse hX
  have hmem : (P.x0 t, t) ∈ leftClosed P.x0 := ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
  have hk1 := DiplomPhysical.Pullback.A1Loc.k1V0_mem_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  have hy : φm (P.x0 t) t + Qm ξ t ∈ Icc P.stateLo P.stateHi := ⟨hk1.1.le, hk1.2.le⟩
  have hau : |auL P φm Qm t ξ| ≤ Aau := by
    simpa only [auL] using hAau (P.x0 t) t hmem (φm (P.x0 t) t + Qm ξ t) hy 0 ⟨le_rfl, i.hE.le⟩
  have hzs : z0 + dz = ZsL P φm φp Qm Qp E t ξ s := by rw [ZsL_eq_add]
  have hdecomp : full P.Am (z0 + dz) - full P.Am z0 - s * a1L P φm φp Qm Qp E t ξ
      = (full P.Am (z0 + dz) - full P.Am z0 - direction K (full P.Am) dz z0)
        + auL P φm Qm t ξ
          * (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
              - (φm (P.x0 t) t + Qm ξ t)
              - s * v1L P φm φp Qm Qp E ξ t) := by linarith [hal]
  change |full P.Am (ZsL P φm φp Qm Qp E t ξ s) - full P.Am (Z0L P φm Qm t ξ)
      - s * a1L P φm φp Qm Qp E t ξ| ≤ (H * B ^ 2 + Aau * L) * (s * (1 + |ξ|)) ^ 2
  rw [← hzs, hdecomp]
  have h1 : |full P.Am (z0 + dz) - full P.Am z0 - direction K (full P.Am) dz z0|
      ≤ H * (B * (s * (1 + |ξ|))) ^ 2 :=
    htay.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg dz) hdz 2) hH0)
  have h2 : |auL P φm Qm t ξ
      * (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
          - (φm (P.x0 t) t + Qm ξ t)
          - s * v1L P φm φp Qm Qp E ξ t)| ≤ Aau * (L * (s * (1 + |ξ|)) ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hau hstate (abs_nonneg _) hAau0
  calc |(full P.Am (z0 + dz) - full P.Am z0 - direction K (full P.Am) dz z0)
        + auL P φm Qm t ξ
          * (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
              - (φm (P.x0 t) t + Qm ξ t)
              - s * v1L P φm φp Qm Qp E ξ t)|
      ≤ H * (B * (s * (1 + |ξ|))) ^ 2 + Aau * (L * (s * (1 + |ξ|)) ^ 2) :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = (H * B ^ 2 + Aau * L) * (s * (1 + |ξ|)) ^ 2 := by ring
theorem coeff_remainder_weighted_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hsm : Rev15.StrictSideMargin P φm φp) :
    ∃ C, 0 ≤ C ∧ ∃ ε₀ > 0, ε₀ ≤ E ∧
      ∀ t : ℝ, ∀ ε : ℝ, ∀ ξ : ℝ, ∀ s : ℝ,
        0 < ε → ε ≤ ε₀ → ξ < 0 → -1 < P.x0 t + ε * ξ →
        0 ≤ s → s ≤ ε →
        |(P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
              (P.x0 t + s * ξ) t s
            - A0L P φm Qm t ξ
            - s * a1L P φm φp Qm Qp E t ξ)
          * deriv (fun z => Qm z t) ξ| ≤ C * s ^ 2 := by
  obtain ⟨C0, hC00, ε₀, hε₀, hε₀E, hb⟩ := coeff_taylor_bound_left (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hsm
  obtain ⟨K, hKpos, hK⟩ := Qm_slope_poly_tail (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨C0 * K, mul_nonneg hC00 hKpos.le, ε₀, hε₀, hε₀E, fun t ε ξ s hε hεε hξ hX hs hse => ?_⟩
  rw [abs_mul]
  have h1 := hb t ε ξ s hε hεε hξ hX hs hse
  have h2 := hK t ξ hξ
  calc |P.Am (Diplom.UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
          (P.x0 t + s * ξ) t s - A0L P φm Qm t ξ - s * a1L P φm φp Qm Qp E t ξ|
        * |deriv (fun z => Qm z t) ξ|
      ≤ (C0 * (s * (1 + |ξ|)) ^ 2) * |deriv (fun z => Qm z t) ξ| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = C0 * s ^ 2 * ((1 + |ξ|) ^ 2 * |deriv (fun z => Qm z t) ξ|) := by ring
    _ ≤ C0 * s ^ 2 * K := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC00 (sq_nonneg s))
    _ = (C0 * K) * s ^ 2 := by ring
end DiplomPhysical.Pullback.Rev123LeftTaylor
