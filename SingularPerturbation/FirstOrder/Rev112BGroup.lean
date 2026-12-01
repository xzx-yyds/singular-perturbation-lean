import SingularPerturbation.FirstOrder.Rev100CUDiff
import SingularPerturbation.FirstOrder.Rev101FP
import SingularPerturbation.FirstOrder.Rev111G2Decomp
import SingularPerturbation.FirstOrder.Rev93DeltaZIncrement
import SingularPerturbation.FirstOrder.Rev95G2Residual
import SingularPerturbation.FirstOrder.Rev97OuterHessian
import SingularPerturbation.FirstOrder.Rev99XSegmentStay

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
open DiplomPhysical.Pullback.Rev98JcCompare
namespace DiplomPhysical.Pullback.Rev112BGroup
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem interface_equation (i : Inputs P φm φp p₀ E) (t : ℝ) :
    Rev97OuterHessian.Aphi P φp t
        * LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
      + Rev97OuterHessian.fphi P φp t = 0 := by
  have hmem0 : (P.x0 t, t) ∈ rightClosed P.x0 := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hA0ne : P.Ap (φp (P.x0 t) t) (P.x0 t) t 0 ≠ 0 := (i.h.sign_p (P.x0 t, t) hmem0).ne
  dsimp only [Rev97OuterHessian.Aphi, Rev97OuterHessian.fphi, LayerSourceJet.slope]
  field_simp
  ring
theorem X_equation (i : Inputs P φm φp p₀ E) (t : ℝ) {ξ s : ℝ}
    (hξ : 0 < ξ) (hs : 0 < s) (hX : P.x0 t + s * ξ < 1) :
    P.Ap (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0
        * deriv (fun x => φp x t) (P.x0 t + s * ξ)
      + P.fp (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 = 0 := by
  let X : ℝ := P.x0 t + s * ξ
  have haX : P.x0 t < X := by dsimp only [X]; nlinarith [mul_pos hs hξ]
  have hX1 : X < 1 := by dsimp only [X]; exact hX
  have h := (i.h.ode_p (X, t) ⟨haX, hX1⟩).deriv
  simp only [X] at h
  have hmemX : (X, t) ∈ rightClosed P.x0 := ⟨haX.le, hX1.le⟩
  have hApne : P.Ap (φp X t) X t 0 ≠ 0 := (i.h.sign_p (X, t) hmemX).ne
  have hApne' : P.Ap (φp (P.x0 t + s * ξ) t) (P.x0 t + s * ξ) t 0 ≠ 0 := by
    simpa only [X] using hApne
  rw [h]
  field_simp [hApne']
  ring
theorem B_group (i : Inputs P φm φp p₀ E)
    (t ξ s : ℝ) (hξ : 0 < ξ) (hs : 0 < s) (hX : P.x0 t + s * ξ < 1) :
    let a := P.x0 t
    let X := a + s * ξ
    let p := φp X t
    let e := φp a t
    let qq := Qp ξ t
    let d := LayerSourceJet.slope P.Ap P.fp (φp a t) a t
    let dX := deriv (fun x => φp x t) X
    let A0 := P.Ap (e + qq) a t 0
    let f0 := P.fp (e + qq) a t 0
    let As := P.Ap (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s) X t s
    let fs := P.fp (Diplom.UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s) X t s
    let Aphi := Rev97OuterHessian.Aphi P φp t
    let fphi := Rev97OuterHessian.fphi P φp t
    let AX0 := P.Ap (p + qq) X t 0
    let fX0 := P.fp (p + qq) X t 0
    let App := P.Ap p X t 0
    let fpp := P.fp p X t 0
    A0 * d + f0 - As * dX - fs
      = (A0 - Aphi) * (d - dX) - ((AX0 - App) - (A0 - Aphi)) * dX
        - ((fX0 - fpp) - (f0 - fphi)) - (As - AX0) * dX - (fs - fX0) := by
  intro a X p e qq d dX A0 f0 As fs Aphi fphi AX0 fX0 App fpp
  have hInt := interface_equation (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hXeq := X_equation (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ hs hX
  nlinarith
theorem fderiv_uniform_bound (i : Inputs P φm φp p₀ E) (A : Coeff)
    (hA : ContDiffOn ℝ 2 (full A) (box P.stateLo P.stateHi E (rightClosed P.x0)))
    (pa : PeriodicData A P.stateLo P.stateHi E P.T (rightClosed P.x0)) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ box P.stateLo P.stateHi E (rightClosed P.x0),
      ‖fderivWithin ℝ (full A) (box P.stateLo P.stateHi E (rightClosed P.x0)) p‖ ≤ C := by
  let K := box P.stateLo P.stateHi E (rightClosed P.x0)
  let Cb : Set BoxPoint := (Icc P.stateLo P.stateHi ×ˢ
    (Icc (-1 : ℝ) 1 ×ˢ Icc 0 P.T)) ×ˢ Icc 0 E
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have huK : UniqueDiffOn ℝ K :=
    ((uniqueDiffOn_Icc hl).prod (uniqueDiff_right i.h.geometry (i.hx.of_le (by norm_num)))).prod
      (uniqueDiffOn_Icc i.hE)
  have hcont : ContinuousOn (fderivWithin ℝ (full A) K) K :=
    hA.continuousOn_fderivWithin huK (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hKc : IsClosed K :=
    (isClosed_Icc.prod (ProtoR42.rightClosed_isClosed i)).prod isClosed_Icc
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
    exact and_congr (and_congr_right (fun _ => ProtoR42.rightClosed_shift i _)) Iff.rfl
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
    have hstep' : ∀ s : ℝ, (x, s) ∈ rightClosed P.x0 →
        direction K (full A) v ((y, x, s + P.T), ε)
          = direction K (full A) v ((y, x, s), ε) := by
      intro s hs
      have hmem : ((y, x, s), ε) ∈ K := ⟨⟨hy, hs⟩, hε⟩
      have h := SideJets.direction_shift ha hf v ((y, x, s), ε) hmem
      rwa [eb] at h
    have hred := ProtoR42.shift_iterate (D := rightClosed P.x0) (T := P.T) (x := x)
      (fun p => ProtoR42.rightClosed_shift i p)
      (g := fun s => direction K (full A) v ((y, x, s), ε)) hstep' (-k) t hxt
    have he : t + (((-k : ℤ)) : ℝ) * P.T = t - k • P.T := by rw [zsmul_eq_mul]; push_cast; ring
    have hfinal : direction K (full A) v ((y, x, t - k • P.T), ε)
        = direction K (full A) v ((y, x, t), ε) := by
      rw [← he]
      exact hred.2
    simpa only [direction] using hfinal
  have hxeq : P.x0 (t - k • P.T) = P.x0 t := by
    have hper : Function.Periodic P.x0 P.T := i.h.geometry.interface_periodic
    have := hper.sub_zsmul_eq (x := t) k
    simpa only [sub_eq_add_neg, zsmul_eq_mul] using this
  have hD' : (x, t - k • P.T) ∈ rightClosed P.x0 := by
    refine ⟨?_, hxt.2⟩
    rw [hxeq]; exact hxt.1
  have hp'K : ((y, x, t - k • P.T), ε) ∈ K := ⟨⟨hy, hD'⟩, hε⟩
  have hp'Cb : ((y, x, t - k • P.T), ε) ∈ Cb := by
    refine ⟨⟨hy, ⟨?_, ht'⟩⟩, hε⟩
    exact (ProtoR42.rightClosed_sub_box i hD').1
  have hbound := hC0 ((y, x, t - k • P.T), ε) ⟨hp'K, hp'Cb⟩
  rw [← hshift]
  exact hbound.trans (le_max_left _ _)
end DiplomPhysical.Pullback.Rev112BGroup
