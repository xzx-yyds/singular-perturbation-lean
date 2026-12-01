import SingularPerturbation.FirstOrder.Rev73DCont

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
namespace DiplomPhysical.Pullback.Rev77
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def Dc (P : EquationData) (φp : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  DiplomPhysical.Pullback.SideJets.direction DiplomPhysical.Pullback.JointVariation.strip
    (DiplomPhysical.Pullback.Rev73.H P φp) ((1 : ℝ), (0 : ℝ)) (z, t)
theorem D_periodic (i : Inputs P φm φp p₀ E) {z : ℝ}
    (hz : z ∈ ParameterDerivativeContract.spatialInterval) :
    Function.Periodic (Dc P φp z) P.T := by
  intro t

  have hinv : ∀ p : ℝ × ℝ, p + ((0 : ℝ), P.T) ∈ DiplomPhysical.Pullback.JointVariation.strip
      ↔ p ∈ DiplomPhysical.Pullback.JointVariation.strip := by
    rintro ⟨z', t'⟩
    show (z' + 0, t' + P.T) ∈ DiplomPhysical.Pullback.JointVariation.strip
      ↔ (z', t') ∈ DiplomPhysical.Pullback.JointVariation.strip
    rw [add_zero]
    simp only [DiplomPhysical.Pullback.JointVariation.strip,
      ParameterDerivativeContract.spatialInterval, Set.mem_prod, Set.mem_univ, and_true]

  have hfun : ∀ p ∈ DiplomPhysical.Pullback.JointVariation.strip,
      DiplomPhysical.Pullback.Rev73.H P φp (p + ((0 : ℝ), P.T)) = DiplomPhysical.Pullback.Rev73.H P φp p := by
    rintro ⟨z', t'⟩ hp
    change z' ∈ ParameterDerivativeContract.spatialInterval
        ∧ t' ∈ (Set.univ : Set ℝ) at hp
    have hz' : z' ∈ ParameterDerivativeContract.spatialInterval := hp.1
    have he : (((z', t') : ℝ × ℝ) + ((0 : ℝ), P.T)) = (z', t' + P.T) := by
      ext <;> simp
    rw [he]
    exact DiplomPhysical.Pullback.Rev71.H_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i hz' t'

  obtain hshift := fun (z' t' : ℝ)
      (hz' : z' ∈ ParameterDerivativeContract.spatialInterval) =>
    DiplomPhysical.Pullback.SideJets.direction_shift
      (D := DiplomPhysical.Pullback.JointVariation.strip) (f := DiplomPhysical.Pullback.Rev73.H P φp)
      (a := ((0 : ℝ), P.T)) hinv hfun ((1 : ℝ), (0 : ℝ)) (z', t')
      (by
        simp only [DiplomPhysical.Pullback.JointVariation.strip, Set.mem_prod, Set.mem_univ,
          ParameterDerivativeContract.spatialInterval, and_true]
        exact hz')
  have he : (((z, t) : ℝ × ℝ) + ((0 : ℝ), P.T)) = (z, t + P.T) := by
    ext <;> simp
  have h := hshift z t hz
  rw [he] at h
  change Dc P φp z (t + P.T) = Dc P φp z t
  exact h
theorem D_uniform_bound (i : Inputs P φm φp p₀ E) :
    ∃ C ≥ 0, ∀ z ∈ ParameterDerivativeContract.spatialInterval, ∀ t : ℝ, |Dc P φp z t| ≤ C :=
  phase_bound (F := Dc P φp) (l := 0) (r := 1) (T := P.T) i.h.geometry.period_pos
    (by
      have hcont := DiplomPhysical.Pullback.Rev73.D_continuousOn (P := P) (φm := φm)
        (φp := φp) (p₀ := p₀) (E := E) i
      have heq : (Function.uncurry (Dc P φp))
          = (fun p : ℝ × ℝ => DiplomPhysical.Pullback.SideJets.direction
              DiplomPhysical.Pullback.JointVariation.strip
              (DiplomPhysical.Pullback.Rev73.H P φp) ((1 : ℝ), (0 : ℝ)) p) := by
        funext p
        obtain ⟨z, t⟩ := p
        rfl
      rw [heq]
      simpa only [DiplomPhysical.Pullback.JointVariation.strip,
        ParameterDerivativeContract.spatialInterval] using hcont)
    (fun z hz => D_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hz)
end DiplomPhysical.Pullback.Rev77
