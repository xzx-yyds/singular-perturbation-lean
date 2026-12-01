import SingularPerturbation.SecondOrder.Rev128SecQ2OuterId

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def q2Scalars (P : EquationData) (φm φp : Field) (D : Pieces) (E : ℝ)
    (side : Side) (ξ t p : ℝ) : Q2Scalars :=
  { A0 := asl P side t (base3 P φm φp D side ξ t p)
    Au0 := dirc P E side t (asl P side t) ((1, 0), 0) (base3 P φm φp D side ξ t p)
    Ax0 := dirc P E side t (asl P side t) ((0, 1), 0) (base3 P φm φp D side ξ t p)
    Ae0 := dirc P E side t (asl P side t) ((0, 0), 1) (base3 P φm φp D side ξ t p)
    Auu0 := dirc P E side t (dirc P E side t (asl P side t) ((1, 0), 0)) ((1, 0), 0)
      (base3 P φm φp D side ξ t p)
    Aux0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0)) ((1, 0), 0)
      (base3 P φm φp D side ξ t p)
    Aue0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((1, 0), 0)
      (base3 P φm φp D side ξ t p)
    Axx0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0)) ((0, 1), 0)
      (base3 P φm φp D side ξ t p)
    Axe0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((0, 1), 0)
      (base3 P φm φp D side ξ t p)
    Aee0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((0, 0), 1)
      (base3 P φm φp D side ξ t p)
    f0 := fsl P side t (base3 P φm φp D side ξ t p)
    fu0 := fdirc P E side t ((1, 0), 0) (base3 P φm φp D side ξ t p)
    fx0 := fdirc P E side t ((0, 1), 0) (base3 P φm φp D side ξ t p)
    fe0 := fdirc P E side t ((0, 0), 1) (base3 P φm φp D side ξ t p)
    Abar := asl P side t ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
    Abaru := dirc P E side t (asl P side t) ((1, 0), 0)
      ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
    Abarx := dirc P E side t (asl P side t) ((0, 1), 0)
      ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
    Abarε := dirc P E side t (asl P side t) ((0, 0), 1)
      ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
    fbaru := fdirc P E side t ((1, 0), 0) ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
    fbarx := fdirc P E side t ((0, 1), 0) ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
    fbarε := fdirc P E side t ((0, 0), 1) ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
    h := sideDx P side (outer φm φp side) t (P.x0 t)
    j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    w := regular1 P φm φp E side (P.x0 t) t
    v := D.outer2 side (P.x0 t) t
    c := deriv P.x0 t
    tau := deriv (fun σ => outer φm φp side (P.x0 σ) σ) t
      - deriv P.x0 t * sideDx P side (outer φm φp side) t (P.x0 t)
    Phi := familyXi (layerDomain side) (D.Q0 side) ξ t p
    Q1 := D.Q1 side ξ t p
    Q1xi := familyXi (layerDomain side) (D.Q1 side) ξ t p
    xi := ξ
    rho := deriv p₀ t
    Q0t := familyT (D.Q0 side) ξ t p
    Q0p := familyP (D.Q0 side) ξ t p }
theorem q2Scalars_A1 (D : Pieces) (side : Side) (ξ t p : ℝ) :
    (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).A1
      = coefA1 P E side t (base3 P φm φp D side ξ t p) ξ
          (Bcoef P φm φp D E side ξ t p) := rfl
theorem q2Scalars_A2 (D : Pieces) (side : Side) (ξ t p : ℝ) :
    (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).A2
      = coefA2 P E side t (base3 P φm φp D side ξ t p) ξ
          (Bcoef P φm φp D E side ξ t p) (Mcoef P φm φp D E side ξ t) := rfl
theorem q2Scalars_f1 (D : Pieces) (side : Side) (ξ t p : ℝ) :
    (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).f1
      = coefF1 P E side t (base3 P φm φp D side ξ t p) ξ
          (Bcoef P φm φp D E side ξ t p) := rfl
theorem q2Scalars_B (D : Pieces) (side : Side) (ξ t p : ℝ) :
    (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).B = Bcoef P φm φp D E side ξ t p := rfl
theorem q2Scalars_M (D : Pieces) (side : Side) (ξ t p : ℝ) :
    (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).M = Mcoef P φm φp D E side ξ t := rfl
theorem div_sq_mul' {f B : ℝ → ℝ} {b : ℝ}
    (hf : Tendsto (fun s => f s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    Tendsto (fun s => f s * B s / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun s => f s / s ^ 2 * B s) (𝓝[>] (0 : ℝ)) (𝓝 (0 * b)) := hf.mul hB
  have h0 : Tendsto (fun s => f s / s ^ 2 * B s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using h
  refine h0.congr' ?_
  filter_upwards [eventually_ne_zero_gt] with s hs
  field_simp
end Rev128SecondOrderBarrier
