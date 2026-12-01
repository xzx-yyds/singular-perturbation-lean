import SingularPerturbation.FirstOrder.A1RightBase
import SingularPerturbation.FirstOrder.Rev84T1a

set_option autoImplicit false
open Set Filter
open scoped Topology
open Diplom DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.InterfaceJets DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.FiniteInterval DiplomPhysical.Pullback.FiniteLayerTime
open ParameterDerivativeContract DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR12 DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR23
namespace DiplomPhysical.Pullback.Rev86
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem T1 (i : Inputs P φm φp p₀ E) :
    ∃ K ≥ 0, ∀ t : ℝ, ∀ X : ℝ, P.x0 t ≤ X → X < 1 →
      |φp X t - φp (P.x0 t) t
          - (X - P.x0 t) * DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
              (φp (P.x0 t) t) (P.x0 t) t| ≤ K * |X - P.x0 t| ^ 2 := by

  obtain ⟨K, hK0, hKa⟩ := DiplomPhysical.Pullback.Rev84.T1a (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i
  refine ⟨K, hK0, fun t X hX0 hX1 => ?_⟩
  rcases eq_or_lt_of_le hX0 with h | h
  · subst h; simp
  ·
    set a : ℝ := P.x0 t with ha
    set d : ℝ := DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp
      (φp (P.x0 t) t) (P.x0 t) t with hd
    set F : ℝ → ℝ := fun y => φp y t - (y - a) * d with hF
    have hcont : ContinuousOn F (Icc a X) := by
      have hc3 := DiplomPhysical.Pullback.JointCThree.right_physical_c3 i.h i.hx i.sAp i.sfp i.hup
      have hphi : ContinuousOn (fun y => φp y t) (Icc a X) := by
        have hcont' : ContinuousOn (Function.uncurry φp)
            (DiplomPhysical.rightClosed P.x0) := hc3.continuousOn
        have hmaps : ∀ y ∈ Icc a X, (y, t) ∈ DiplomPhysical.rightClosed P.x0 := by
          intro y hy
          show P.x0 t ≤ y ∧ y ≤ 1
          exact ⟨hy.1, by linarith [hy.2, hX1]⟩
        exact hcont'.comp (by fun_prop) hmaps
      exact hphi.sub (by fun_prop)
    have hdiff : DifferentiableOn ℝ F (Ioo a X) := by
      intro y hy
      have hro : (y, t) ∈ DiplomPhysical.rightOpen P.x0 := by
        show P.x0 t < y ∧ y < 1
        exact ⟨hy.1, by linarith [hy.2, hX1]⟩
      have h1 : HasDerivAt (fun y => φp y t)
          (DiplomPhysical.Pullback.Rev80.hphys P φp y t) y := i.h.ode_p (y, t) hro
      have h2 : HasDerivAt (fun y : ℝ => (y - a) * d) d y := by
        simpa using ((hasDerivAt_id y).sub_const a).mul_const d
      exact ((h1.sub h2).differentiableAt).differentiableWithinAt
    obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope F h hcont hdiff

    have hF' : deriv F c = DiplomPhysical.Pullback.Rev80.hphys P φp c t - d := by
      have hro : (c, t) ∈ DiplomPhysical.rightOpen P.x0 := by
        show P.x0 t < c ∧ c < 1
        exact ⟨hc.1, by linarith [hc.2, hX1]⟩
      have h1 : HasDerivAt (fun y => φp y t)
          (DiplomPhysical.Pullback.Rev80.hphys P φp c t) c := i.h.ode_p (c, t) hro
      have h2 : HasDerivAt (fun y : ℝ => (y - a) * d) d c := by
        simpa using ((hasDerivAt_id c).sub_const a).mul_const d
      exact (h1.sub h2).deriv
    have hcpos : 0 < c - a := by rw [ha]; linarith [hc.1]
    have hKc : |DiplomPhysical.Pullback.Rev80.hphys P φp c t - d| ≤ K * (c - a) := by
      have h := hKa t c hc.1.le (by linarith [hc.2, hX1])
      rw [abs_of_pos hcpos] at h
      simpa only [ha, hd] using h
    have hle : K * (c - a) ≤ K * (X - a) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      linarith [hc.2]
    have hXa : 0 < X - a := by linarith

    have hFval : |F X - F a| ≤ K * (X - a) ^ 2 := by
      have hval : |F X - F a| = |deriv F c| * (X - a) := by
        rw [hder, abs_div, abs_of_pos hXa]; field_simp
      have hbd : |deriv F c| ≤ K * (X - a) := by
        rw [hF']; exact le_trans hKc hle
      calc |F X - F a| = |deriv F c| * (X - a) := hval
        _ ≤ (K * (X - a)) * (X - a) := mul_le_mul_of_nonneg_right hbd hXa.le
        _ = K * (X - a) ^ 2 := by ring

    have hFXa : F X - F a = φp X t - φp (P.x0 t) t - (X - P.x0 t) * d := by
      simp only [hF, ha]
      ring

    rw [hFXa] at hFval
    simpa only [ha, hd, sq_abs] using hFval
end DiplomPhysical.Pullback.Rev86
