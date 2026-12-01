import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.FirstOrder.Rev126CorrCenterPackage
import SingularPerturbation.Peano
import SingularPerturbation.Rev127D4ComparisonPackage

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData
namespace Rev127ReviewPlanSecondOrder
def sideDomain (P : EquationData) : Side → Set (ℝ × ℝ)
  | .minus => leftClosed P.x0
  | .plus => rightClosed P.x0
def sideOpen (P : EquationData) : Side → Set (ℝ × ℝ)
  | .minus => leftOpen P.x0
  | .plus => rightOpen P.x0
def outerEndpoint : Side → ℝ
  | .minus => -1
  | .plus => 1
def layerDomain : Side → Set ℝ
  | .minus => Iic 0
  | .plus => Ici 0
def sideA (P : EquationData) : Side → Coeff
  | .minus => P.Am
  | .plus => P.Ap
def sideF (P : EquationData) : Side → Coeff
  | .minus => P.fm
  | .plus => P.fp
def outer (φm φp : Field) : Side → Field
  | .minus => φm
  | .plus => φp
noncomputable def regular1 (P : EquationData) (φm φp : Field) (E : ℝ) : Side → Field
  | .minus => DiplomPhysical.Pullback.ProtoR23.regM P φm E
  | .plus => DiplomPhysical.Pullback.ProtoR23.regP P φp E
noncomputable def fixedLayer1 (P : EquationData) (φm φp Qm Qp : Field) (E : ℝ) : Side → Field
  | .minus => DiplomPhysical.Pullback.ProtoR23.QlayM P φm φp Qm Qp E 1
  | .plus => DiplomPhysical.Pullback.ProtoR23.QlayP P φm φp Qm Qp E 1
noncomputable def p1 (P : EquationData) (φm φp Qm Qp : Field) (E : ℝ) : ℝ → ℝ :=
  physicalLevel P E φm φp Qm Qp
noncomputable def originalUn2 (P : EquationData) (φm φp Qm Qp : Field) (E ε : ℝ) : Field :=
  Diplom.Un2 (DiplomPhysical.Pullback.ProtoR23.ubarM P φm E)
    (DiplomPhysical.Pullback.ProtoR23.ubarP P φp E)
    (DiplomPhysical.Pullback.ProtoR23.QlayM P φm φp Qm Qp E)
    (DiplomPhysical.Pullback.ProtoR23.QlayP P φm φp Qm Qp E) 1 P.x0 ε
noncomputable def correctedUn2 (P : EquationData) (φm φp Qm Qp : Field) (E ε : ℝ) : Field :=
  DiplomPhysical.Pullback.ProtoR30.Un2corr P φm φp Qm Qp E ε
noncomputable def xi (P : EquationData) (ε x t : ℝ) : ℝ := (x - P.x0 t) / ε
noncomputable def familyXi (J : Set ℝ) (Q : Family) : Family :=
  fun ξ t p => derivWithin (fun z => Q z t p) J ξ
noncomputable def familyXiXi (J : Set ℝ) (Q : Family) : Family := familyXi J (familyXi J Q)
noncomputable def familyT (Q : Family) : Family := fun ξ t p => deriv (fun s => Q ξ s p) t
noncomputable def familyP (Q : Family) : Family := fun ξ t p => deriv (fun q => Q ξ t q) p
noncomputable def scaledOp (P : EquationData) (side : Side) (p₀ : ℝ → ℝ)
    (V : ScaledFamily) (s ξ t p : ℝ) : ℝ :=
  let J := layerDomain side
  let Vξ := derivWithin (fun z => V s z t p) J ξ
  let Vξξ := derivWithin (fun z => derivWithin (fun y => V s y t p) J z) J ξ
  let Vt := deriv (fun z => V s ξ z p) t
  let Vp := deriv (fun q => V s ξ t q) p
  Vξξ - sideA P side (V s ξ t p) (P.x0 t + s * ξ) t s * Vξ
    + s * deriv P.x0 t * Vξ - s ^ 2 * (Vt + deriv p₀ t * Vp)
    - s * sideF P side (V s ξ t p) (P.x0 t + s * ξ) t s
structure Pieces where
  outer2 : Side → Field
  Q0 : Side → Family
  Q1 : Side → Family
  Q2 : Side → Family
  mu : Side → Field
  q0 : Side → Family
  q1 : Side → ℝ → Family
  chi : Side → Field
  p2 : ℝ → ℝ
  delta : ℝ
noncomputable def regPoly (P : EquationData) (φm φp : Field) (E : ℝ)
    (D : Pieces) (side : Side) (s x t : ℝ) : ℝ :=
  outer φm φp side x t + s * regular1 P φm φp E side x t + s ^ 2 * D.outer2 side x t
noncomputable def centerBase (P : EquationData) (φm φp : Field) (E : ℝ)
    (D : Pieces) (side : Side) : ScaledFamily :=
  fun s ξ t p => regPoly P φm φp E D side s (P.x0 t + s * ξ) t
    + D.Q0 side ξ t p + s * D.Q1 side ξ t p
noncomputable def q2Source (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ)
    (E : ℝ) (D : Pieces) (side : Side) : Family :=
  fun ξ t p => -coeff 2 (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p)
noncomputable def level (P : EquationData) (φm φp Qm Qp : Field) (E : ℝ)
    (D : Pieces) (σ ε t p : ℝ) : ℝ :=
  p + ε * p1 P φm φp Qm Qp E t + ε ^ 2 * (D.p2 t + σ * D.delta)
noncomputable def barrierBase (P : EquationData) (φm φp Qm Qp : Field)
    (E : ℝ) (D : Pieces) (side : Side) (σ : ℝ) : ScaledFamily :=
  fun s ξ t p =>
    let X := P.x0 t + s * ξ
    let l := level P φm φp Qm Qp E D σ s t p
    regPoly P φm φp E D side s X t + D.Q0 side ξ t l
      + s * D.Q1 side ξ t l + s ^ 2 * D.Q2 side ξ t l
      + σ * s ^ 2 * (D.mu side X t + D.q0 side ξ t l)
noncomputable def outerBarrierBase (P : EquationData) (φm φp : Field)
    (E : ℝ) (D : Pieces) (side : Side) (σ : ℝ) : ScaledFamily :=
  fun s ξ t _ => regPoly P φm φp E D side s (P.x0 t + s * ξ) t
    + σ * s ^ 2 * D.mu side (P.x0 t + s * ξ) t
noncomputable def q1Source (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ)
    (E : ℝ) (D : Pieces) (side : Side) (σ : ℝ) : Family :=
  fun ξ t p => -σ * coeff 3 (fun s => scaledOp P side p₀
    (barrierBase P φm φp Qm Qp E D side σ) s ξ t p
    - scaledOp P side p₀ (outerBarrierBase P φm φp E D side σ) s ξ t p)
noncomputable def layerLinearOp (P : EquationData) (φm φp : Field)
    (D : Pieces) (side : Side) (Y : Family) : Family :=
  fun ξ t p =>
    let J := layerDomain side
    let u := outer φm φp side (P.x0 t) t + D.Q0 side ξ t p
    familyXiXi J Y ξ t p - sideA P side u (P.x0 t) t 0 * familyXi J Y ξ t p
      - derivWithin (fun z => sideA P side z (P.x0 t) t 0)
          (Icc P.stateLo P.stateHi) u * familyXi J (D.Q0 side) ξ t p * Y ξ t p
noncomputable def sideDx (P : EquationData) (side : Side) (v : Field) (x t : ℝ) : ℝ :=
  derivWithin (fun y => v y t) (sideInterval P side t) x
noncomputable def centerSlope (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (side : Side) (s t : ℝ) : ℝ :=
  let l := level P φm φp Qm Qp E D 0 s t (p₀ t)
  s * (sideDx P side (outer φm φp side) (P.x0 t) t +
    s * sideDx P side (regular1 P φm φp E side) (P.x0 t) t +
    s ^ 2 * sideDx P side (D.outer2 side) (P.x0 t) t) + familyXi (layerDomain side) (D.Q0 side) 0 t l +
    s * familyXi (layerDomain side) (D.Q1 side) 0 t l +
    s ^ 2 * familyXi (layerDomain side) (D.Q2 side) 0 t l
noncomputable def assembledSide (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (side : Side) (σ ε x t : ℝ) : ℝ :=
  let ξ := xi P ε x t
  let l := level P φm φp Qm Qp E D σ ε t (p₀ t)
  regPoly P φm φp E D side ε x t
    + D.chi side x t * (D.Q0 side ξ t l + ε * D.Q1 side ξ t l + ε ^ 2 * D.Q2 side ξ t l)
    + σ * ε ^ 2 * (D.mu side x t + D.chi side x t *
      (D.q0 side ξ t l + ε * D.q1 side σ ξ t l))
noncomputable def barrier (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (σ ε : ℝ) : Field :=
  fun x t => if x ≤ P.x0 t then assembledSide P φm φp Qm Qp p₀ E D .minus σ ε x t
    else assembledSide P φm φp Qm Qp p₀ E D .plus σ ε x t
noncomputable def paperSide1 (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (side : Side) (ε x t : ℝ) : ℝ :=
  let l := p₀ t + ε * p1 P φm φp Qm Qp E t
  outer φm φp side x t + ε * regular1 P φm φp E side x t
    + D.chi side x t * (D.Q0 side (xi P ε x t) t l + ε * D.Q1 side (xi P ε x t) t l)
noncomputable def paperU1 (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (ε : ℝ) : Field :=
  fun x t => if x ≤ P.x0 t then paperSide1 P φm φp Qm Qp p₀ E D .minus ε x t
    else paperSide1 P φm φp Qm Qp p₀ E D .plus ε x t
def parameterDomain (p₀ : ℝ → ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.2 - p₀ z.1| < r}
noncomputable def familyJet (J : Set ℝ) (Q : Family) (a b c : ℕ) (ξ t p : ℝ) : ℝ :=
  iteratedDeriv c (fun q => iteratedDeriv b
    (fun s => iteratedDerivWithin a (fun y => Q y s q) J ξ) t) p
structure FamilyClass (J : Set ℝ) (p₀ : ℝ → ℝ) (r : ℝ) (Q : Family) : Prop where
  joint_c1 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => Q z.1 z.2.1 z.2.2)
    (J ×ˢ parameterDomain p₀ r)
  xi_c1 : ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => familyXi J Q z.1 z.2.1 z.2.2)
    (J ×ˢ parameterDomain p₀ r)
  has_xi : ∀ ξ t p, ξ ∈ J → |p - p₀ t| < r →
    HasDerivWithinAt (fun y => Q y t p) (familyXi J Q ξ t p) J ξ
  has_xixi : ∀ ξ t p, ξ ∈ J → |p - p₀ t| < r →
    HasDerivWithinAt (fun y => familyXi J Q y t p) (familyXiXi J Q ξ t p) J ξ
  continuous_xixi : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => familyXiXi J Q z.1 z.2.1 z.2.2)
    (J ×ˢ parameterDomain p₀ r)
structure FamilyLaws (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ)
    (E : ℝ) (D : Pieces) (r Ctail κ d : ℝ) : Prop where
  tube_inside : ∀ t p, |p - p₀ t| < r →
    outer φm φp .minus (P.x0 t) t < p ∧ p < outer φm φp .plus (P.x0 t) t
  p1_c2 : ContDiff ℝ 2 (p1 P φm φp Qm Qp E)
  p2_c1 : ContDiff ℝ 1 D.p2
  p2_periodic : Function.Periodic D.p2 P.T
  second_matching : ∀ t, Tendsto
    (fun s => (centerSlope P φm φp Qm Qp p₀ E D .plus s t -
      centerSlope P φm φp Qm Qp p₀ E D .minus s t) / s ^ 2)
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  outer2_regular : ∀ side, ParabolicC21On (D.outer2 side) (sideOpen P side)
  outer2_equation : ∀ side x t, (x, t) ∈ sideOpen P side →
    sideA P side (outer φm φp side x t) x t 0 * dx (D.outer2 side) x t +
      (derivWithin (fun u => sideA P side u x t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side x t) * dx (outer φm φp side) x t +
        derivWithin (fun u => sideF P side u x t 0) (Icc P.stateLo P.stateHi)
          (outer φm φp side x t)) * D.outer2 side x t =
      coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
        (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t)
  outer2_source_limit : ∀ side x t, (x, t) ∈ sideOpen P side → Tendsto
    (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t / s ^ 2)
    (𝓝[>] (0 : ℝ))
    (𝓝 (coeff 2 (fun s => physicalResidual (sideA P side) (sideF P side) s
      (fun y z => outer φm φp side y z + s * regular1 P φm φp E side y z) x t)))
  outer2_boundary : ∀ t, D.outer2 .minus (-1) t = 0 ∧ D.outer2 .plus 1 t = 0
  outer_periodic : ∀ side x t, (x, t) ∈ sideDomain P side →
    D.outer2 side x (t + P.T) = D.outer2 side x t ∧ D.mu side x (t + P.T) = D.mu side x t
  mu_regular : ∀ side, ParabolicC21On (D.mu side) (sideOpen P side)
  family_class : ∀ side, FamilyClass (layerDomain side) p₀ r (D.Q0 side) ∧
    FamilyClass (layerDomain side) p₀ r (D.Q1 side) ∧
    FamilyClass (layerDomain side) p₀ r (D.Q2 side) ∧
    FamilyClass (layerDomain side) p₀ r (D.q0 side) ∧
    (∀ σ ∈ ({-1, 1} : Set ℝ), FamilyClass (layerDomain side) p₀ r (D.q1 side σ))
  Q0_identify : ∀ ξ t, (ξ ≤ 0 → D.Q0 .minus ξ t (p₀ t) = Qm ξ t) ∧
    (0 ≤ ξ → D.Q0 .plus ξ t (p₀ t) = Qp ξ t)
  Q0_boundary : ∀ side t p, |p - p₀ t| < r →
    D.Q0 side 0 t p = p - outer φm φp side (P.x0 t) t
  Q0_ode : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    familyXiXi (layerDomain side) (D.Q0 side) ξ t p =
      sideA P side (outer φm φp side (P.x0 t) t + D.Q0 side ξ t p) (P.x0 t) t 0 *
        familyXi (layerDomain side) (D.Q0 side) ξ t p
  Q0_parameter_bridge : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    familyP (D.Q0 side) ξ t p = familyXi (layerDomain side) (D.Q0 side) ξ t p /
      familyXi (layerDomain side) (D.Q0 side) 0 t p
  Phi0_lower : ∀ side t p, |p - p₀ t| < r →
    d ≤ familyXi (layerDomain side) (D.Q0 side) 0 t p
  Q1_fixed_bridge : ∀ side ξ t, ξ ∈ layerDomain side →
    fixedLayer1 P φm φp Qm Qp E side ξ t = D.Q1 side ξ t (p₀ t) +
      p1 P φm φp Qm Qp E t * familyP (D.Q0 side) ξ t (p₀ t)
  family_boundary : ∀ side t p, |p - p₀ t| < r →
    D.Q1 side 0 t p = -regular1 P φm φp E side (P.x0 t) t ∧
    D.Q2 side 0 t p = -D.outer2 side (P.x0 t) t ∧
    D.q0 side 0 t p = -D.mu side (P.x0 t) t ∧
    (∀ σ ∈ ({-1, 1} : Set ℝ), D.q1 side σ 0 t p = 0)
  Q2_source : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    layerLinearOp P φm φp D side (D.Q2 side) ξ t p = q2Source P φm φp p₀ E D side ξ t p
  Q2_source_limit : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-q2Source P φm φp p₀ E D side ξ t p))
  lower_scaled_cancellation : ∀ side ξ t p σ, ξ ∈ layerDomain side → |p - p₀ t| < r →
    σ ∈ ({-1, 1} : Set ℝ) → Tendsto
      (fun s => scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)
  q1_source_limit : ∀ side ξ t p σ, ξ ∈ layerDomain side → |p - p₀ t| < r →
    σ ∈ ({-1, 1} : Set ℝ) → Tendsto
      (fun s => (scaledOp P side p₀ (barrierBase P φm φp Qm Qp E D side σ) s ξ t p -
        scaledOp P side p₀ (outerBarrierBase P φm φp E D side σ) s ξ t p) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 (-σ * q1Source P φm φp Qm Qp p₀ E D side σ ξ t p))
  source_c1 : ∀ side,
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => q2Source P φm φp p₀ E D side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) ∧
    (∀ σ ∈ ({-1, 1} : Set ℝ), ContDiffOn ℝ 1
      (fun z : ℝ × (ℝ × ℝ) => q1Source P φm φp Qm Qp p₀ E D side σ z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r))
  q1_complete_source : ∀ side ξ t p σ, ξ ∈ layerDomain side → |p - p₀ t| < r →
    σ ∈ ({-1, 1} : Set ℝ) →
    layerLinearOp P φm φp D side (D.q1 side σ) ξ t p =
      q1Source P φm φp Qm Qp p₀ E D side σ ξ t p
  parameter_regular : ∀ side,
    ContDiffOn ℝ 3 (fun z : ℝ × (ℝ × ℝ) => D.Q0 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) ∧
    ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × ℝ) => D.Q1 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r) ∧
    ContDiffOn ℝ 1 (fun z : ℝ × (ℝ × ℝ) => D.Q2 side z.1 z.2.1 z.2.2)
      (layerDomain side ×ˢ parameterDomain p₀ r)
  family_tail : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    (∀ a b c : ℕ, a + b + c ≤ 3 →
      |familyJet (layerDomain side) (D.Q0 side) a b c ξ t p| ≤ Ctail * Real.exp (-κ * |ξ|)) ∧
    (∀ a b c : ℕ, a + b + c ≤ 2 →
      |familyJet (layerDomain side) (D.Q1 side) a b c ξ t p| ≤ Ctail * Real.exp (-κ * |ξ|)) ∧
    (∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.Q2 side) a b c ξ t p| ≤ Ctail * Real.exp (-κ * |ξ|)) ∧
    (∀ σ ∈ ({-1, 1} : Set ℝ), ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.q1 side σ) a b c ξ t p| ≤ Ctail * Real.exp (-κ * |ξ|))
  q0_regular : ∀ side, ContDiffOn ℝ 1
    (fun z : ℝ × (ℝ × ℝ) => D.q0 side z.1 z.2.1 z.2.2)
    (layerDomain side ×ˢ parameterDomain p₀ r)
  q0_tail : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
      |familyJet (layerDomain side) (D.q0 side) a b c ξ t p| ≤ Ctail * Real.exp (-κ * |ξ|)
  layer_periodic : ∀ side ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
    D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p ∧
    D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p ∧
    D.Q2 side ξ (t + P.T) p = D.Q2 side ξ t p ∧
    D.q0 side ξ (t + P.T) p = D.q0 side ξ t p ∧
    (∀ σ ∈ ({-1, 1} : Set ℝ), D.q1 side σ ξ (t + P.T) p = D.q1 side σ ξ t p)
  cutoff_regular : ∀ side, ParabolicC21On (D.chi side) (sideOpen P side)
  cutoff_range : ∀ side z, z ∈ sideDomain P side → D.chi side z.1 z.2 ∈ Icc 0 1
  cutoff_near : ∀ side x t, (x, t) ∈ sideDomain P side → |x - P.x0 t| ≤ d → D.chi side x t = 1
  cutoff_outer : ∀ t, D.chi .minus (-1) t = 0 ∧ D.chi .plus 1 t = 0
  cutoff_outer_near : ∀ side x t, (x, t) ∈ sideDomain P side →
    |x - outerEndpoint side| ≤ d → D.chi side x t = 0
  cutoff_periodic : ∀ side x t, (x, t) ∈ sideDomain P side → D.chi side x (t + P.T) = D.chi side x t
  cutoff_derivatives : ∀ side x t, (x, t) ∈ sideDomain P side →
    |dx (D.chi side) x t| + |dxx (D.chi side) x t| + |dt (D.chi side) x t| ≤ Ctail
structure SecondOrderBarrierConstruction (P : EquationData) (φm φp Qm Qp : Field)
    (p₀ : ℝ → ℝ) (E : ℝ) where
  pieces : Pieces
  epsStar : ℝ
  c : ℝ
  C : ℝ
  r : ℝ
  Ctail : ℝ
  κ : ℝ
  d : ℝ
  eps_pos : 0 < epsStar
  eps_le : epsStar ≤ min 1 E
  c_pos : 0 < c
  C_pos : 0 < C
  r_pos : 0 < r
  tail_pos : 0 < Ctail
  kappa_pos : 0 < κ
  d_pos : 0 < d
  delta_pos : 0 < pieces.delta
  family_laws : FamilyLaws P φm φp Qm Qp p₀ E pieces r Ctail κ d
  levels_in_tube : ∀ ε, 0 < ε → ε < epsStar → ∀ t σ, σ ∈ ({-1, 1} : Set ℝ) →
    |level P φm φp Qm Qp E pieces σ ε t (p₀ t) - p₀ t| < r
  Rαm : ℝ → Field
  Rαp : ℝ → Field
  Rβm : ℝ → Field
  Rβp : ℝ → Field
  smallness : ∀ ε, 0 < ε → ε < epsStar → C * ε ≤ c / 2
  barriers : ∀ ε, 0 < ε → ε < epsStar → OrderedBarrierPair P ε
    (barrier P φm φp Qm Qp p₀ E pieces (-1) ε) (barrier P φm φp Qm Qp p₀ E pieces 1 ε)
  gradients : ∀ ε, 0 < ε → ε < epsStar → Rev126ReviewPlanD4.BarrierGradientBound P
    (barrier P φm φp Qm Qp p₀ E pieces (-1) ε) (barrier P φm φp Qm Qp p₀ E pieces 1 ε)
  residual_left : ∀ ε, 0 < ε → ε < epsStar → ∀ z ∈ leftOpen P.x0,
    c ≤ Rαm ε z.1 z.2 ∧ c ≤ Rβm ε z.1 z.2 ∧
    |physicalResidual P.Am P.fm ε (barrier P φm φp Qm Qp p₀ E pieces (-1) ε) z.1 z.2 -
      ε ^ 2 * Rαm ε z.1 z.2| ≤ C * ε ^ 3 ∧
    |physicalResidual P.Am P.fm ε (barrier P φm φp Qm Qp p₀ E pieces 1 ε) z.1 z.2 +
      ε ^ 2 * Rβm ε z.1 z.2| ≤ C * ε ^ 3
  residual_right : ∀ ε, 0 < ε → ε < epsStar → ∀ z ∈ rightOpen P.x0,
    c ≤ Rαp ε z.1 z.2 ∧ c ≤ Rβp ε z.1 z.2 ∧
    |physicalResidual P.Ap P.fp ε (barrier P φm φp Qm Qp p₀ E pieces (-1) ε) z.1 z.2 -
      ε ^ 2 * Rαp ε z.1 z.2| ≤ C * ε ^ 3 ∧
    |physicalResidual P.Ap P.fp ε (barrier P φm φp Qm Qp p₀ E pieces 1 ε) z.1 z.2 +
      ε ^ 2 * Rβp ε z.1 z.2| ≤ C * ε ^ 3
  strict_budget : ∀ ε, 0 < ε → ε < epsStar → Rev126ReviewPlanD4.StrictResidualBudget P ε
    (barrier P φm φp Qm Qp p₀ E pieces (-1) ε) (barrier P φm φp Qm Qp p₀ E pieces 1 ε)
  closed_distance : ∀ ε, 0 < ε → ε < epsStar → ∀ z ∈ closedStrip,
    |barrier P φm φp Qm Qp p₀ E pieces (-1) ε z.1 z.2 - paperU1 P φm φp Qm Qp p₀ E pieces ε z.1 z.2| +
    |barrier P φm φp Qm Qp p₀ E pieces 1 ε z.1 z.2 - paperU1 P φm φp Qm Qp p₀ E pieces ε z.1 z.2| ≤ C * ε ^ 2
  paper_original_alignment : ∀ ε, 0 < ε → ε < epsStar → ∀ z ∈ closedStrip,
    |paperU1 P φm φp Qm Qp p₀ E pieces ε z.1 z.2 - originalUn2 P φm φp Qm Qp E ε z.1 z.2| ≤ C * ε ^ 2
  paper_corrected_alignment : ∀ ε, 0 < ε → ε < epsStar → ∀ z ∈ closedStrip,
    |paperU1 P φm φp Qm Qp p₀ E pieces ε z.1 z.2 - correctedUn2 P φm φp Qm Qp E ε z.1 z.2| ≤ C * ε ^ 2
structure SecondOrderBarrierTarget : Prop where
  construct : ∀ (P : EquationData) (φm φp Qm Qp : Field) (p₀ : ℝ → ℝ) (E : ℝ),
    SecondBarrierInputsSimple P φm φp p₀ E →
    Fixed P φm φp p₀ Qm Qp →
    DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp →
    Nonempty (SecondOrderBarrierConstruction P φm φp Qm Qp p₀ E)
end Rev127ReviewPlanSecondOrder
