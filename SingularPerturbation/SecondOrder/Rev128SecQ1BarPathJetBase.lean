import SingularPerturbation.SecondOrder.Rev128SecQ1BarLevel

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
noncomputable def jetAlong (K : Set T) (v : T) : ℕ → (T → ℝ) → (T → ℝ)
  | 0, F => F
  | n + 1, F => direction K (jetAlong K v n F) v
@[simp] theorem jetAlong_zero (K : Set T) (v : T) (F : T → ℝ) : jetAlong K v 0 F = F := rfl
theorem contDiffOn_jetAlong {K : Set T} {v : T} {n k : ℕ} {F : T → ℝ}
    (hK : UniqueDiffOn ℝ K) (hF : ContDiffOn ℝ (n + k) F K) :
    ContDiffOn ℝ k (jetAlong K v n F) K := by
  induction n generalizing F k with
  | zero => simpa using hF
  | succ n ih =>
      apply direction_smooth hK _ v
      apply ih
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hF
noncomputable def pathDiff (K : Set ((ℝ × ℝ) × ℝ)) (v w : ℝ)
    (F : ((ℝ × ℝ) × ℝ) → ℝ) : ((ℝ × ℝ) × ℝ) → ℝ :=
  jetAlong K ((1, 0), 0) 1 F * (fun _ => v) +
    jetAlong K ((0, 1), 0) 1 F * (fun _ => w) + jetAlong K ((0, 0), 1) 1 F
noncomputable def pathJet1 (K : Set ((ℝ × ℝ) × ℝ)) (v w : ℝ) :=
  pathDiff K v w
noncomputable def pathJet2 (K : Set ((ℝ × ℝ) × ℝ)) (v₁ v₂ w₁ w₂ : ℝ)
    (F : ((ℝ × ℝ) × ℝ) → ℝ) : ((ℝ × ℝ) × ℝ) → ℝ :=
  let U := jetAlong K ((1, 0), 0) 1 F
  let X := jetAlong K ((0, 1), 0) 1 F
  let E := jetAlong K ((0, 0), 1) 1 F
  (pathDiff K v₁ w₁ U * (fun _ => v₁) + U * (fun _ => v₂)) +
    (pathDiff K v₁ w₁ X * (fun _ => w₁) + X * (fun _ => w₂)) + pathDiff K v₁ w₁ E
noncomputable def pathJet3 (K : Set ((ℝ × ℝ) × ℝ)) (v₁ v₂ v₃ w₁ w₂ w₃ : ℝ)
    (F : ((ℝ × ℝ) × ℝ) → ℝ) : ((ℝ × ℝ) × ℝ) → ℝ :=
  let U := jetAlong K ((1, 0), 0) 1 F
  let X := jetAlong K ((0, 1), 0) 1 F
  let E := jetAlong K ((0, 0), 1) 1 F
  let UU := jetAlong K ((1, 0), 0) 1 U
  let XU := jetAlong K ((0, 1), 0) 1 U
  let EU := jetAlong K ((0, 0), 1) 1 U
  let UX := jetAlong K ((1, 0), 0) 1 X
  let XX := jetAlong K ((0, 1), 0) 1 X
  let EX := jetAlong K ((0, 0), 1) 1 X
  let UE := jetAlong K ((1, 0), 0) 1 E
  let XE := jetAlong K ((0, 1), 0) 1 E
  let EE := jetAlong K ((0, 0), 1) 1 E
  let dU := pathDiff K v₁ w₁ U
  let dX := pathDiff K v₁ w₁ X
  (((pathDiff K v₁ w₁ UU * (fun _ => v₁) + UU * (fun _ => v₂)) +
      (pathDiff K v₁ w₁ XU * (fun _ => w₁) + XU * (fun _ => w₂)) + pathDiff K v₁ w₁ EU) *
      (fun _ => v₁) + (2 : ℝ) • dU * (fun _ => v₂) + U * (fun _ => v₃)) +
    (((pathDiff K v₁ w₁ UX * (fun _ => v₁) + UX * (fun _ => v₂)) +
      (pathDiff K v₁ w₁ XX * (fun _ => w₁) + XX * (fun _ => w₂)) + pathDiff K v₁ w₁ EX) *
      (fun _ => w₁) + (2 : ℝ) • dX * (fun _ => w₂) + X * (fun _ => w₃)) +
    ((pathDiff K v₁ w₁ UE * (fun _ => v₁) + UE * (fun _ => v₂)) +
      (pathDiff K v₁ w₁ XE * (fun _ => w₁) + XE * (fun _ => w₂)) + pathDiff K v₁ w₁ EE)
noncomputable def pathSecond (K : Set ((ℝ × ℝ) × ℝ)) (F : ((ℝ × ℝ) × ℝ) → ℝ)
    (q : (ℝ × ℝ) × ℝ) (ξ B M : ℝ) : ℝ :=
  pathJet2 K B (2 * M) ξ 0 F q / 2
noncomputable def pathThird (K : Set ((ℝ × ℝ) × ℝ)) (F : ((ℝ × ℝ) × ℝ) → ℝ)
    (q : (ℝ × ℝ) × ℝ) (ξ B M N : ℝ) : ℝ :=
  pathJet3 K B (2 * M) (6 * N) ξ 0 0 F q / 6
noncomputable def pathTaylor (K : Set ((ℝ × ℝ) × ℝ)) (F : ((ℝ × ℝ) × ℝ) → ℝ)
    (q : (ℝ × ℝ) × ℝ) (ξ B M N : ℝ) (s : ℝ) : ℝ :=
  F q + s * pathJet1 K B ξ F q + s ^ 2 * pathSecond K F q ξ B M +
    s ^ 3 * pathThird K F q ξ B M N
noncomputable def pathF2 (P : EquationData) (E : ℝ) (side : Side) (t : ℝ)
    (q : (ℝ × ℝ) × ℝ) (ξ B M : ℝ) : ℝ :=
  pathSecond (boxT P E side t) (fsl P side t) q ξ B M
noncomputable def pathA3 (P : EquationData) (E : ℝ) (side : Side) (t : ℝ)
    (q : (ℝ × ℝ) × ℝ) (ξ B M N : ℝ) : ℝ :=
  pathThird (boxT P E side t) (asl P side t) q ξ B M N
end Rev128SecondOrderBarrier
