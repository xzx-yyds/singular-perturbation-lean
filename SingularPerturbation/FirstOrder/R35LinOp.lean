import SingularPerturbation.FirstOrder.R34CorrSpace

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
open DiplomPhysical.Pullback.ProtoR29
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR32
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
namespace DiplomPhysical.Pullback.ProtoR35
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def corrTermXX (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ)
    (x t : ℝ) : ℝ :=
  deriv (fun u => deriv (fun v => corrTerm P φm φp Qm Qp E ε v t) u) x
noncomputable def corrTermT (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ)
    (x t : ℝ) : ℝ :=
  deriv (fun s => corrTerm P φm φp Qm Qp E ε x s) t
noncomputable def linOp (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ)
    (x t : ℝ) : ℝ :=
  ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
theorem corrTermXX_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x < P.x0 t) :
    corrTermXX P φm φp Qm Qp E ε x t = 0 :=
  (corrTerm_hasDerivAt_x2_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx).deriv
theorem corrTermT_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x < P.x0 t) :
    corrTermT P φm φp Qm Qp E ε x t = 0 :=
  (corrTerm_hasDerivAt_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx).deriv
theorem corrTermXX_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : P.x0 t < x) :
    corrTermXX P φm φp Qm Qp E ε x t
      = -(Jc P φm φp Qm Qp E ε t / ε)
        * ((1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))) :=
  (corrTerm_hasDerivAt_x2_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx).deriv
theorem corrTermT_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : P.x0 t < x) :
    corrTermT P φm φp Qm Qp E ε x t
      = -(ε * deriv (Jc P φm φp Qm Qp E ε) t * jumpKiller 1 ((x - P.x0 t) / ε))
        + Jc P φm φp Qm Qp E ε t * deriv P.x0 t
            * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))) :=
  (corrTerm_hasDerivAt_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx).deriv
theorem linOp_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x < P.x0 t) :
    linOp P φm φp Qm Qp E ε x t = 0 := by
  rw [linOp, corrTermXX_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx, corrTermT_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx]
  ring
theorem linOp_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : P.x0 t < x) :
    linOp P φm φp Qm Qp E ε x t
      = -(Jc P φm φp Qm Qp E ε t
            * ((1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))))
        + ε ^ 2 * deriv (Jc P φm φp Qm Qp E ε) t * jumpKiller 1 ((x - P.x0 t) / ε)
        - ε * (Jc P φm φp Qm Qp E ε t * deriv P.x0 t
            * ((1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)))) := by
  rw [linOp, corrTermXX_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx, corrTermT_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx]
  have h1 : ε ≠ 0 := ne_of_gt hε
  field_simp
  ring
set_option maxHeartbeats 8000000 in
theorem linOp_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ x t,
      (x < P.x0 t ∨ P.x0 t < x) → |linOp P φm φp Qm Qp E ε x t| ≤ C * ε := by
  obtain ⟨B, hB, hb⟩ := jump_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  obtain ⟨C1, hC1, hc1⟩ := Jc_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨M, hM, hm⟩ := x0_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨2 * B + C1 + B * M + 1, by positivity, fun ε hε hε1 x t hx => ?_⟩
  rcases hx with hlt | hgt
  · rw [linOp_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
      i q hε hlt, abs_zero]
    have : (0 : ℝ) ≤ (2 * B + C1 + B * M + 1) * ε := by positivity
    linarith
  · rw [linOp_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
      i q hε hgt]
    have hξ : 0 ≤ (x - P.x0 t) / ε := div_nonneg (by linarith [hgt]) hε.le
    have hψ : |jumpKiller 1 ((x - P.x0 t) / ε)| ≤ 1 := jumpKiller_abs_le_one hξ
    have hψ' : |(1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε))| ≤ 1 :=
      jumpKiller_deriv_abs_le_one hξ
    have hψ'' : |(1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε))| ≤ 2 :=
      jumpKiller_second_abs_le hξ
    have hJ : |Jc P φm φp Qm Qp E ε t| ≤ B * ε := hb ε hε t
    have hJt : |deriv (Jc P φm φp Qm Qp E ε) t| ≤ C1 * ε := hc1 ε hε t
    have hx0 : |deriv P.x0 t| ≤ M := hm t
    set J := Jc P φm φp Qm Qp E ε t with hJdef
    set Jt := deriv (Jc P φm φp Qm Qp E ε) t with hJtdef
    set L := (1 - 1 * ((x - P.x0 t) / ε)) * Real.exp (-1 * ((x - P.x0 t) / ε)) with hLdef
    set L2 := (1 ^ 2 * ((x - P.x0 t) / ε) - 2 * 1) * Real.exp (-1 * ((x - P.x0 t) / ε)) with hL2def
    set L0 := jumpKiller 1 ((x - P.x0 t) / ε) with hL0def
    have h1 : |-(J * L2)| ≤ 2 * (B * ε) := by
      rw [abs_neg, abs_mul]
      calc |J| * |L2| ≤ (B * ε) * 2 := mul_le_mul hJ hψ'' (abs_nonneg _) (by positivity)
        _ = 2 * (B * ε) := by ring
    have h2 : |ε ^ 2 * Jt * L0| ≤ C1 * ε := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < ε ^ 2)]
      have hstep : ε ^ 2 * |Jt| * |L0| ≤ ε ^ 2 * (C1 * ε) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hJt (by positivity)) hψ (abs_nonneg _) ?_
        positivity
      have hε2 : ε ^ 2 ≤ ε := by nlinarith [hε.le, hε1]
      calc ε ^ 2 * |Jt| * |L0| ≤ ε ^ 2 * (C1 * ε) * 1 := hstep
        _ ≤ C1 * ε := by
            have : ε ^ 2 * (C1 * ε) ≤ C1 * ε := by
              have h3 : ε ^ 2 * ε ≤ ε := by nlinarith [hε.le, hε1, sq_nonneg ε]
              nlinarith [h3, hC1.le, hε.le]
            linarith
    have h3 : |ε * (J * deriv P.x0 t * L)| ≤ B * M * ε := by
      rw [abs_mul, abs_of_pos hε, abs_mul, abs_mul]
      have hstep : ε * (|J| * |deriv P.x0 t| * |L|) ≤ ε * ((B * ε) * M * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        refine mul_le_mul (mul_le_mul hJ hx0 (abs_nonneg _) (by positivity)) hψ' (abs_nonneg _) (by positivity)
      calc ε * (|J| * |deriv P.x0 t| * |L|) ≤ ε * ((B * ε) * M * 1) := hstep
        _ = B * M * ε ^ 2 := by ring
        _ ≤ B * M * ε := by
            have hBMe : (0:ℝ) ≤ B * M := by positivity
            have hε2 : ε ^ 2 ≤ ε := by nlinarith [hε.le, hε1]
            calc B * M * ε ^ 2 = (B * M) * ε ^ 2 := by ring
              _ ≤ (B * M) * ε := mul_le_mul_of_nonneg_left hε2 hBMe
              _ = B * M * ε := by ring
    simp only [hJdef, hJtdef, hLdef, hL2def, hL0def]
    calc |-(J * L2) + ε ^ 2 * Jt * L0 - ε * (J * deriv P.x0 t * L)|
        ≤ |-(J * L2)| + |ε ^ 2 * Jt * L0| + |ε * (J * deriv P.x0 t * L)| := by
          have h := abs_add_le (-(J * L2) + ε ^ 2 * Jt * L0) (-(ε * (J * deriv P.x0 t * L)))
          have he : -(ε * (J * deriv P.x0 t * L)) = -(ε * (J * deriv P.x0 t * L)) := rfl
          calc |-(J * L2) + ε ^ 2 * Jt * L0 - ε * (J * deriv P.x0 t * L)|
              = |(-(J * L2) + ε ^ 2 * Jt * L0) + (-(ε * (J * deriv P.x0 t * L)))| := by ring_nf
            _ ≤ |-(J * L2) + ε ^ 2 * Jt * L0| + |-(ε * (J * deriv P.x0 t * L))| := h
            _ ≤ (|-(J * L2)| + |ε ^ 2 * Jt * L0|) + |-(ε * (J * deriv P.x0 t * L))| := by
                have := abs_add_le (-(J * L2)) (ε ^ 2 * Jt * L0)
                linarith
            _ = |-(J * L2)| + |ε ^ 2 * Jt * L0| + |ε * (J * deriv P.x0 t * L)| := by
                simp only [abs_neg]
      _ ≤ 2 * (B * ε) + C1 * ε + B * M * ε := by
          have := add_le_add (add_le_add h1 h2) h3
          linarith [this]
      _ = (2 * B + C1 + B * M) * ε := by ring
      _ ≤ (2 * B + C1 + B * M + 1) * ε := by
          have hsplit : (2 * B + C1 + B * M + 1) * ε = (2 * B + C1 + B * M) * ε + ε := by ring
          rw [hsplit]
          linarith [hε.le]
end DiplomPhysical.Pullback.ProtoR35
