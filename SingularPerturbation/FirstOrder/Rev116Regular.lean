import SingularPerturbation.FirstOrder.A1RightUxixi
import SingularPerturbation.FirstOrder.R22Both
import SingularPerturbation.FirstOrder.Rev114BUniform
import SingularPerturbation.FirstOrder.Rev115A0AX0
import SingularPerturbation.FirstOrder.Rev22UintFunTime
import SingularPerturbation.FirstOrder.Rev44MovingSide
import SingularPerturbation.FirstOrder.Rev67RegPBound
import SingularPerturbation.FirstOrder.Rev78OneSub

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
namespace DiplomPhysical.Pullback.Rev116Regular
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem strip_fderiv_uniform {F : ℝ × ℝ → ℝ}
    (hT : 0 < P.T)
    (hF : ContDiffOn ℝ 1 F strip)
    (hper : ∀ p ∈ strip, F (p.1, p.2 + P.T) = F p) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ strip, ‖fderivWithin ℝ F strip p‖ ≤ C := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hcont : ContinuousOn (fderivWithin ℝ F strip) strip :=
    hF.continuousOn_fderivWithin hu (by norm_num : (1 : ℕ∞ω) ≤ 1)
  let Cb : Set (ℝ × ℝ) := spatialInterval ×ˢ Icc 0 P.T
  have hCbc : IsClosed Cb := isClosed_Icc.prod isClosed_Icc
  have hCbcpt : IsCompact Cb := isCompact_Icc.prod isCompact_Icc
  have hstrip : IsClosed strip := isClosed_Icc.prod isClosed_univ
  have hcomp : IsCompact (strip ∩ Cb) := hCbcpt.of_isClosed_subset (hstrip.inter hCbc) inter_subset_right
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono inter_subset_left)
  refine ⟨max C0 0, le_max_right _ _, ?_⟩
  rintro ⟨s, t⟩ hp
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht' : t - k • P.T ∈ Icc 0 P.T := ⟨hk.1, by simpa using hk.2.le⟩
  have hs : s ∈ spatialInterval := hp.1
  have hp' : (s, t - k • P.T) ∈ strip ∩ Cb := by
    refine ⟨⟨hs, trivial⟩, ⟨hs, ht'⟩⟩
  have hperstep : ∀ q : ℝ × ℝ, (q.1, q.2 + P.T) ∈ strip ↔ q ∈ strip := by
    intro q; simp [strip]
  have hf : ∀ q ∈ strip, F (q + ((0 : ℝ), P.T)) = F q := by
    intro q hq
    have hqeq : q + ((0 : ℝ), P.T) = (q.1, q.2 + P.T) := by ext <;> simp
    rw [hqeq]; exact hper q hq
  have hshift : fderivWithin ℝ F strip ((s, t - k • P.T))
      = fderivWithin ℝ F strip (s, t) := by
    apply ContinuousLinearMap.ext
    intro v
    have hstep : ∀ u : ℝ, (s, u) ∈ strip →
        direction strip F v ((s, u + P.T)) = direction strip F v ((s, u)) := by
      intro u hu
      have hmem : (s, u) ∈ strip := hu
      have ha : ∀ q : ℝ × ℝ, q + ((0 : ℝ), P.T) ∈ strip ↔ q ∈ strip := by
        intro q
        have hqeq : q + ((0 : ℝ), P.T) = (q.1, q.2 + P.T) := by ext <;> simp
        rw [hqeq]; exact hperstep q
      have h := SideJets.direction_shift ha hf v (s, u) hmem
      simpa only [Prod.mk_add_mk, zero_add, add_zero] using h
    have hred := ProtoR42.shift_iterate (D := strip) (T := P.T) (x := s)
      hperstep
      (g := fun u => direction strip F v (s, u)) hstep (-k) t hp
    have he : t + (((-k : ℤ)) : ℝ) * P.T = t - k • P.T := by rw [zsmul_eq_mul]; push_cast; ring
    have hfinal : direction strip F v ((s, t - k • P.T)) = direction strip F v ((s, t)) := by
      rw [← he]
      exact hred.2
    simpa only [direction] using hfinal
  have hb := hC0 (s, t - k • P.T) hp'
  rw [← hshift]
  exact hb.trans (le_max_left _ _)
theorem right_fderiv_uniform (i : Inputs P φm φp p₀ E) {F : ℝ × ℝ → ℝ}
    (hT : 0 < P.T)
    (hF : ContDiffOn ℝ 1 F (rightClosed P.x0))
    (hper : ∀ p ∈ rightClosed P.x0, F (p.1, p.2 + P.T) = F p) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ rightClosed P.x0, ‖fderivWithin ℝ F (rightClosed P.x0) p‖ ≤ C := by
  let D := rightClosed P.x0
  have hx1 : ContDiff ℝ 1 P.x0 := i.hx.of_le (by norm_num)
  have hu : UniqueDiffOn ℝ D := uniqueDiff_right i.h.geometry hx1
  have hcont : ContinuousOn (fderivWithin ℝ F D) D :=
    hF.continuousOn_fderivWithin hu (by norm_num : (1 : ℕ∞ω) ≤ 1)
  let Cb : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T
  have hCbc : IsClosed Cb := isClosed_Icc.prod isClosed_Icc
  have hCbcpt : IsCompact Cb := isCompact_Icc.prod isCompact_Icc
  have hDc : IsClosed D := ProtoR42.rightClosed_isClosed i
  have hcomp : IsCompact (D ∩ Cb) := hCbcpt.of_isClosed_subset (hDc.inter hCbc) inter_subset_right
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono inter_subset_left)
  refine ⟨max C0 0, le_max_right _ _, ?_⟩
  rintro ⟨x, t⟩ hp
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  have ht' : t - k • P.T ∈ Icc 0 P.T := ⟨hk.1, by simpa using hk.2.le⟩
  have hperstep : ∀ q : ℝ × ℝ, (q.1, q.2 + P.T) ∈ D ↔ q ∈ D := by
    intro q
    exact ProtoR42.rightClosed_shift i q
  have hf : ∀ q ∈ D, F (q + ((0 : ℝ), P.T)) = F q := by
    intro q hq
    have hqeq : q + ((0 : ℝ), P.T) = (q.1, q.2 + P.T) := by ext <;> simp
    rw [hqeq]; exact hper q hq
  have hshift : fderivWithin ℝ F D (x, t - k • P.T) = fderivWithin ℝ F D (x, t) := by
    apply ContinuousLinearMap.ext
    intro v
    have hstep : ∀ u : ℝ, (x, u) ∈ D →
        direction D F v ((x, u + P.T)) = direction D F v ((x, u)) := by
      intro u hu
      have ha : ∀ q : ℝ × ℝ, q + ((0 : ℝ), P.T) ∈ D ↔ q ∈ D := by
        intro q
        have hqeq : q + ((0 : ℝ), P.T) = (q.1, q.2 + P.T) := by ext <;> simp
        rw [hqeq]; exact hperstep q
      have h := SideJets.direction_shift ha hf v (x, u) hu
      simpa only [Prod.mk_add_mk, zero_add, add_zero] using h
    have hred := ProtoR42.shift_iterate (D := D) (T := P.T) (x := x)
      (fun q => ProtoR42.rightClosed_shift i q)
      (g := fun u => direction D F v (x, u)) hstep (-k) t hp
    have he : t + (((-k : ℤ)) : ℝ) * P.T = t - k • P.T := by rw [zsmul_eq_mul]; push_cast; ring
    have hfinal : direction D F v (x, t - k • P.T) = direction D F v (x, t) := by
      rw [← he]; exact hred.2
    simpa only [direction] using hfinal
  have hD' : (x, t - k • P.T) ∈ D := by
    have hxeq : P.x0 (t - k • P.T) = P.x0 t := by
      have hperx : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic
      simpa only [sub_eq_add_neg, zsmul_eq_mul] using hperx.sub_zsmul_eq (x := t) k
    refine ⟨?_, hp.2⟩
    rw [hxeq]; exact hp.1
  have hp' : (x, t - k • P.T) ∈ D ∩ Cb := by
    refine ⟨hD', ⟨?_, ht'⟩⟩
    exact (ProtoR42.rightClosed_sub_box i hD').1
  have hb := hC0 (x, t - k • P.T) hp'
  rw [← hshift]
  exact hb.trans (le_max_left _ _)
end DiplomPhysical.Pullback.Rev116Regular
