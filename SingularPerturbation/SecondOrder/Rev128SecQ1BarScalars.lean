import SingularPerturbation.SecondOrder.Rev128SecQ1BarLevel
import SingularPerturbation.SecondOrder.Rev128SecQ1BarPathJetBase

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure Q1ExtraJets where
  (Auuu Auux Auue Auxx Auxε Auεε Axxx Axxε Axεε Aεεε : ℝ)
  (fuu fux fuε fxx fxε fεε : ℝ)
variable {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def q1ExtraJets (side : Side) (t : ℝ) (b : (ℝ × ℝ) × ℝ) : Q1ExtraJets :=
  { Auuu := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((1, 0), 0))
      ((1, 0), 0)) ((1, 0), 0) b
    Auux := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((1, 0), 0))
      ((1, 0), 0)) ((0, 1), 0) b
    Auue := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((1, 0), 0))
      ((1, 0), 0)) ((0, 0), 1) b
    Auxx := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0))
      ((0, 1), 0)) ((1, 0), 0) b
    Auxε := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0))
      ((1, 0), 0)) ((0, 0), 1) b
    Auεε := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1))
      ((1, 0), 0)) ((0, 0), 1) b
    Axxx := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0))
      ((0, 1), 0)) ((0, 1), 0) b
    Axxε := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0))
      ((0, 1), 0)) ((0, 0), 1) b
    Axεε := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1))
      ((0, 1), 0)) ((0, 0), 1) b
    Aεεε := dirc P E side t (dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1))
      ((0, 0), 1)) ((0, 0), 1) b
    fuu := dirc P E side t (fdirc P E side t ((1, 0), 0)) ((1, 0), 0) b
    fux := dirc P E side t (fdirc P E side t ((0, 1), 0)) ((1, 0), 0) b
    fuε := dirc P E side t (fdirc P E side t ((1, 0), 0)) ((0, 0), 1) b
    fxx := dirc P E side t (fdirc P E side t ((0, 1), 0)) ((0, 1), 0) b
    fxε := dirc P E side t (fdirc P E side t ((0, 1), 0)) ((0, 0), 1) b
    fεε := dirc P E side t (fdirc P E side t ((0, 0), 1)) ((0, 0), 1) b }
noncomputable def q1OuterScalars (side : Side) (ξ t : ℝ) : Q2Scalars :=
  let b : (ℝ × ℝ) × ℝ := ((outer φm φp side (P.x0 t) t, P.x0 t), 0)
  { A0 := asl P side t b
    Au0 := dirc P E side t (asl P side t) ((1, 0), 0) b
    Ax0 := dirc P E side t (asl P side t) ((0, 1), 0) b
    Ae0 := dirc P E side t (asl P side t) ((0, 0), 1) b
    Auu0 := dirc P E side t (dirc P E side t (asl P side t) ((1, 0), 0)) ((1, 0), 0) b
    Aux0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0)) ((1, 0), 0) b
    Aue0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((1, 0), 0) b
    Axx0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 1), 0)) ((0, 1), 0) b
    Axe0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((0, 1), 0) b
    Aee0 := dirc P E side t (dirc P E side t (asl P side t) ((0, 0), 1)) ((0, 0), 1) b
    f0 := fsl P side t b
    fu0 := fdirc P E side t ((1, 0), 0) b
    fx0 := fdirc P E side t ((0, 1), 0) b
    fe0 := fdirc P E side t ((0, 0), 1) b
    Abar := asl P side t b
    Abaru := dirc P E side t (asl P side t) ((1, 0), 0) b
    Abarx := dirc P E side t (asl P side t) ((0, 1), 0) b
    Abarε := dirc P E side t (asl P side t) ((0, 0), 1) b
    fbaru := fdirc P E side t ((1, 0), 0) b
    fbarx := fdirc P E side t ((0, 1), 0) b
    fbarε := fdirc P E side t ((0, 0), 1) b
    h := sideDx P side (outer φm φp side) t (P.x0 t)
    j := sideDx2 P side (outer φm φp side) t (P.x0 t)
    z := sideDx P side (regular1 P φm φp E side) t (P.x0 t)
    w := regular1 P φm φp E side (P.x0 t) t
    v := outer2Frozen P φm φp E side (P.x0 t) t
    c := deriv P.x0 t
    tau := deriv (fun τ => outer φm φp side (P.x0 τ) τ) t - deriv P.x0 t *
      sideDx P side (outer φm φp side) t (P.x0 t)
    Phi := 0
    Q1 := 0
    Q1xi := 0
    xi := ξ
    rho := deriv p₀ t
    Q0t := 0
    Q0p := 0 }
noncomputable def q1A3 (side : Side) (t : ℝ) (q : (ℝ × ℝ) × ℝ)
    (ξ B M N : ℝ) : ℝ :=
  pathA3 P E side t q ξ B M N
noncomputable def q1F2 (side : Side) (t : ℝ) (q : (ℝ × ℝ) × ℝ)
    (ξ B M : ℝ) : ℝ :=
  pathF2 P E side t q ξ B M
noncomputable def q1W3 (D : Pieces) (side : Side) (σ : ℝ) (ξ t p : ℝ) : ℝ :=
  let scL := q2Scalars (p₀ := p₀) P φm φp D E side ξ t p
  let scO := q1OuterScalars (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) side ξ t
  let m := D.mu side (P.x0 t) t
  let Z2 := D.Q2 side ξ t p + σ * D.q0 side ξ t p
  let Z2xi := familyXi (layerDomain side) (fun y τ q => D.Q2 side y τ q + σ * D.q0 side y τ q) ξ t p
  let hL := scL.B
  let hO := scO.B
  let kL := scL.M + σ * m + Z2
  let kO := scO.M + σ * m
  let A2L := pathSecond (boxT P E side t) (asl P side t)
    (base3 P φm φp D side ξ t p) ξ hL kL
  let A2O := pathSecond (boxT P E side t) (asl P side t)
    ((outer φm φp side (P.x0 t) t, P.x0 t), 0) ξ hO kO
  let A1L := scL.A1
  let A1O := scO.A1
  let phi3 := derivWithin (fun x => sideDx2 P side (outer φm φp side) t x)
    (sideInterval P side t) (P.x0 t)
  let v1xx := sideDx2 P side (regular1 P φm φp E side) t (P.x0 t)
  let vx := sideDx P side (D.outer2 side) t (P.x0 t) + σ * sideDx P side (D.mu side) t (P.x0 t)
  let B3 := ξ * vx + (1 / 2 : ℝ) * ξ ^ 2 * v1xx + (1 / 6 : ℝ) * ξ ^ 3 * phi3
  let D0 := scL.h
  let D1 := scL.z + ξ * scL.j
  let D2 := vx + ξ * v1xx + (1 / 2 : ℝ) * ξ ^ 2 * phi3
  deriv P.x0 t * Z2xi - familyT (D.Q1 side) ξ t p - deriv p₀ t * familyP (D.Q1 side) ξ t p -
    q1A3 (P := P) (E := E) side t (base3 P φm φp D side ξ t p) ξ hL kL B3 * scL.Phi - A2L * scL.Q1xi - A1L * Z2xi -
    (A2L - A2O) * D0 - (A1L - A1O) * D1 - (scL.A0 - scO.A0) * D2 -
    (q1F2 (P := P) (E := E) side t (base3 P φm φp D side ξ t p) ξ hL kL -
      q1F2 (P := P) (E := E) side t ((outer φm φp side (P.x0 t) t, P.x0 t), 0) ξ hO kO)
noncomputable def q1ExplicitSource (D : Pieces) (side : Side) (σ : ℝ) (ξ t p : ℝ) : ℝ :=
  -σ * (q1W3 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    D side σ ξ t p - deriv (p1 P φm φp Qm Qp E) t *
    familyP (D.Q0 side) ξ t p)
end Rev128SecondOrderBarrier
