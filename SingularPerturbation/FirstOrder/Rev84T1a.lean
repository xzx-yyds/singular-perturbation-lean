import SingularPerturbation.FirstOrder.A1RightSlope
import SingularPerturbation.FirstOrder.Rev80HDeriv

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
namespace DiplomPhysical.Pullback.Rev84
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem hphys_at_base (P : EquationData) (φp : ℝ → ℝ → ℝ) (t : ℝ) :
    DiplomPhysical.Pullback.Rev80.hphys P φp (P.x0 t) t
      = DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t :=
  rfl
theorem T1a (i : Inputs P φm φp p₀ E) :
    ∃ K ≥ 0, ∀ t : ℝ, ∀ X : ℝ, P.x0 t ≤ X → X < 1 →
      |DiplomPhysical.Pullback.Rev80.hphys P φp X t
          - DiplomPhysical.Pullback.LayerSourceJet.slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t|
        ≤ K * |X - P.x0 t| := by
  obtain ⟨K, hK0, hK⟩ := DiplomPhysical.Pullback.Rev80.h_deriv_bound (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨K, hK0, fun t X hX0 hX1 => ?_⟩
  rcases eq_or_lt_of_le hX0 with h | h
  · subst h
    rw [hphys_at_base]
    simp
  ·
    have hcont : ContinuousOn (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t)
        (Icc (P.x0 t) X) := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with hya | hya
      ·
        subst hya

        have ho : ContinuousWithinAt (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t)
            (Ioi (P.x0 t)) (P.x0 t) := by
          show Tendsto (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t)
            (𝓝[>] (P.x0 t)) (𝓝 (DiplomPhysical.Pullback.Rev80.hphys P φp (P.x0 t) t))
          rw [hphys_at_base]
          exact DiplomPhysical.Pullback.A1RightSlope.right_slope_tendsto (P := P) (φm := φm)
            (φp := φp) (p₀ := p₀) (E := E) i t

        refine (ho.insert).mono ?_
        intro y hy
        rcases eq_or_lt_of_le hy.1 with he | hlt
        · exact Or.inl he.symm
        · exact Or.inr hlt
      · exact ((DiplomPhysical.Pullback.A1RightSlope.physRatioRight_hasDerivAt (P := P) (φm := φm)
          (φp := φp) (p₀ := p₀) (E := E) i t (x := y)
          ⟨hya, by linarith [hy.2, hX1]⟩).continuousAt).continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t)
        (Ioo (P.x0 t) X) := by
      intro y hy
      exact ((DiplomPhysical.Pullback.A1RightSlope.physRatioRight_hasDerivAt (P := P) (φm := φm)
        (φp := φp) (p₀ := p₀) (E := E) i t (x := y)
        ⟨hy.1, by linarith [hy.2, hX1]⟩).differentiableAt).differentiableWithinAt
    obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope
      (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t) h hcont hdiff

    have hXa : X - P.x0 t ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
    have heq : deriv (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t) c * (X - P.x0 t)
        = DiplomPhysical.Pullback.Rev80.hphys P φp X t
          - DiplomPhysical.Pullback.Rev80.hphys P φp (P.x0 t) t := (eq_div_iff hXa).mp hder
    have hMc : |deriv (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t) c| ≤ K :=
      hK t c ⟨hc.1, by linarith [hc.2, hX1]⟩

    have habs : |DiplomPhysical.Pullback.Rev80.hphys P φp X t
        - DiplomPhysical.Pullback.Rev80.hphys P φp (P.x0 t) t|
        = |deriv (fun y => DiplomPhysical.Pullback.Rev80.hphys P φp y t) c| * |X - P.x0 t| := by
      rw [← heq, abs_mul]
    show |DiplomPhysical.Pullback.Rev80.hphys P φp X t
        - DiplomPhysical.Pullback.Rev80.hphys P φp (P.x0 t) t| ≤ K * |X - P.x0 t|
    rw [habs]
    exact mul_le_mul_of_nonneg_right hMc (abs_nonneg _)
end DiplomPhysical.Pullback.Rev84
