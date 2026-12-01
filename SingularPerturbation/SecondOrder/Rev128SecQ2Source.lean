import SingularPerturbation.SecondOrder.Rev128SecC4Contract

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
structure Q2Scalars where
  (A0 Au0 Ax0 Ae0 Auu0 Aux0 Aue0 Axx0 Axe0 Aee0 : ℝ)
  (f0 fu0 fx0 fe0 : ℝ)
  (Abar Abaru Abarx Abarε fbaru fbarx fbarε : ℝ)
  (h j z w v c tau Phi Q1 Q1xi : ℝ)
  (xi rho Q0t Q0p : ℝ)
namespace Q2Scalars
noncomputable def L (E : Q2Scalars) : ℝ := E.xi * E.h + E.w
noncomputable def B (E : Q2Scalars) : ℝ := E.L + E.Q1
noncomputable def M (E : Q2Scalars) : ℝ := (2 : ℝ)⁻¹ * E.xi ^ 2 * E.j + E.xi * E.z + E.v
noncomputable def A1 (E : Q2Scalars) : ℝ := E.Au0 * E.B + E.xi * E.Ax0 + E.Ae0
noncomputable def A2 (E : Q2Scalars) : ℝ :=
  E.Au0 * E.M + (2 : ℝ)⁻¹ * E.Auu0 * E.B ^ 2 + E.xi * E.Aux0 * E.B + E.Aue0 * E.B
    + (2 : ℝ)⁻¹ * E.xi ^ 2 * E.Axx0 + E.xi * E.Axe0 + (2 : ℝ)⁻¹ * E.Aee0
noncomputable def f1 (E : Q2Scalars) : ℝ := E.fu0 * E.B + E.xi * E.fx0 + E.fe0
noncomputable def C2 (E : Q2Scalars) : ℝ :=
  E.j - E.A0 * (E.xi * E.j + E.z) - E.A1 * (E.h + E.Q1xi) - E.A2 * E.Phi
    + E.c * (E.h + E.Q1xi) - (E.c * E.h + E.tau) - E.Q0t - E.rho * E.Q0p - E.f1
noncomputable def id33 (E : Q2Scalars) : ℝ :=
  E.Abar * E.j + (E.Abaru * E.h + E.Abarx) * E.h + E.fbaru * E.h + E.fbarx
noncomputable def id34 (E : Q2Scalars) : ℝ :=
  E.Abar * E.z + (E.Abaru * E.h + E.fbaru) * E.w + E.Abarε * E.h + E.fbarε + E.tau - E.j
noncomputable def S (E : Q2Scalars) : ℝ :=
  (E.A0 - E.Abar) * (E.xi * E.j + E.z)
    + E.h * ((E.Au0 - E.Abaru) * E.L + E.xi * (E.Ax0 - E.Abarx) + (E.Ae0 - E.Abarε))
    + (E.fu0 - E.fbaru) * E.L + E.xi * (E.fx0 - E.fbarx) + (E.fe0 - E.fbarε)
    + (E.Au0 * E.h + E.fu0) * E.Q1 + (E.A1 - E.c) * E.Q1xi + E.A2 * E.Phi
    + E.Q0t + E.rho * E.Q0p
theorem C2_add_S (E : Q2Scalars) : E.C2 + E.S = -(E.xi * E.id33 + E.id34) := by
  simp only [C2, S, A1, A2, f1, L, B, M, id33, id34]
  ring
theorem C2_eq_neg_S (E : Q2Scalars) (h33 : E.id33 = 0) (h34 : E.id34 = 0) : E.C2 = -E.S := by
  have h := E.C2_add_S
  rw [h33, h34] at h
  linarith
end Q2Scalars
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
def Q2Peano (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (E : ℝ) (D : Pieces) (side : Side)
    (Src : Family) (ξ t p : ℝ) : Prop :=
  Tendsto (fun s => (scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p
      - (-Src ξ t p) * s ^ 2) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)
theorem q2Source_eq_of_peano (D : Pieces) (side : Side) (Src : Family) (ξ t p : ℝ)
    (h : Q2Peano P φm φp p₀ E D side Src ξ t p) :
    q2Source P φm φp p₀ E D side ξ t p = Src ξ t p := by
  have hc : coeff 2 (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p)
      = -Src ξ t p := coeff_eq_of_peano (n := 2) h
  simp only [q2Source]
  rw [hc]
  ring
theorem q2_source_limit_of_peano (D : Pieces) (side : Side) (Src : Family) (ξ t p : ℝ)
    (h : Q2Peano P φm φp p₀ E D side Src ξ t p) :
    Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-q2Source P φm φp p₀ E D side ξ t p)) := by
  have hsrc : q2Source P φm φp p₀ E D side ξ t p = Src ξ t p := q2Source_eq_of_peano D side Src ξ t p h
  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ne_of_gt hs
  have heq : (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s => (scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p
          - (-Src ξ t p) * s ^ 2) / s ^ 2 + (-Src ξ t p)) := by
    filter_upwards [hne] with s hs
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    field_simp
    ring
  have ht : Tendsto (fun s => (scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p
      - (-Src ξ t p) * s ^ 2) / s ^ 2 + (-Src ξ t p)) (𝓝[>] (0 : ℝ)) (𝓝 (-Src ξ t p)) := by
    simpa using h.add tendsto_const_nhds
  have hlim : Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Src ξ t p)) := ht.congr' heq.symm
  rw [hsrc]
  exact hlim
theorem peano_of_q2_source_limit (D : Pieces) (side : Side) (ξ t p : ℝ)
    (h : Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-q2Source P φm φp p₀ E D side ξ t p))) :
    Q2Peano P φm φp p₀ E D side (q2Source P φm φp p₀ E D side) ξ t p := by
  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ne_of_gt hs
  have heq : (fun s => (scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p
        - (-q2Source P φm φp p₀ E D side ξ t p) * s ^ 2) / s ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2
          - (-q2Source P φm φp p₀ E D side ξ t p)) := by
    filter_upwards [hne] with s hs
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    field_simp
  have h0 : Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2
      - (-q2Source P φm φp p₀ E D side ξ t p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hs : Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2
        - (-q2Source P φm φp p₀ E D side ξ t p)) (𝓝[>] (0 : ℝ))
        (𝓝 ((-q2Source P φm φp p₀ E D side ξ t p)
          - (-q2Source P φm φp p₀ E D side ξ t p))) :=
      h.sub tendsto_const_nhds
    simpa using hs
  exact h0.congr' heq.symm
theorem q2_source_limit_iff_peano (D : Pieces) (side : Side) (ξ t p : ℝ) :
    Tendsto (fun s => scaledOp P side p₀ (centerBase P φm φp E D side) s ξ t p / s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (-q2Source P φm φp p₀ E D side ξ t p))
      ↔ Q2Peano P φm φp p₀ E D side (q2Source P φm φp p₀ E D side) ξ t p :=
  ⟨peano_of_q2_source_limit D side ξ t p, q2_source_limit_of_peano D side _ ξ t p⟩
end Rev128SecondOrderBarrier
