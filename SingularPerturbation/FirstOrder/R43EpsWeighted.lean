import SingularPerturbation.FirstOrder.R42UniformCoeff

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.InterfaceJets
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ProtoR34
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.ProtoR41
open DiplomPhysical.Pullback.ProtoR42
namespace DiplomPhysical.Pullback.ProtoR43
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem nonlinear_diff_uniform_eps (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ε < E → ∀ t : ℝ,
      (∀ x : ℝ, x ∈ Ioo (-1) (P.x0 t) →
        uIcc (U2 P φm φp Qm Qp E ε x t) (U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t)
          ⊆ Icc P.stateLo P.stateHi →
        |-(full P.Am ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
              - full P.Am ((U2 P φm φp Qm Qp E ε x t, x, t), ε))
            * deriv (fun y => U2 P φm φp Qm Qp E ε y t) x
          - full P.Am ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
            * deriv (fun y => KK P φm φp Qm Qp E ε y t) x
          - (full P.fm ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
              - full P.fm ((U2 P φm φp Qm Qp E ε x t, x, t), ε))| ≤ C * ε) ∧
      (∀ x : ℝ, x ∈ Ioo (P.x0 t) 1 →
        uIcc (U2 P φm φp Qm Qp E ε x t) (U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t)
          ⊆ Icc P.stateLo P.stateHi →
        |-(full P.Ap ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
              - full P.Ap ((U2 P φm φp Qm Qp E ε x t, x, t), ε))
            * deriv (fun y => U2 P φm φp Qm Qp E ε y t) x
          - full P.Ap ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
            * deriv (fun y => KK P φm φp Qm Qp E ε y t) x
          - (full P.fp ((U2 P φm φp Qm Qp E ε x t + KK P φm φp Qm Qp E ε x t, x, t), ε)
              - full P.fp ((U2 P φm φp Qm Qp E ε x t, x, t), ε))| ≤ C * ε) := by
  obtain ⟨Amax, hAmax, LA, hLA, hbdA, hlipA⟩ := coeff_left (P := P) (φm := φm) (φp := φp) i
  obtain ⟨Fmax, hFmax, LF, hLF, hbdF, hlipF⟩ := coefff_left (P := P) (φm := φm) (φp := φp) i
  obtain ⟨Amaxp, hAmaxp, LAp, hLAp, hbdAp, hlipAp⟩ := coeff_right (P := P) (φm := φm) (φp := φp) i
  obtain ⟨Fmaxp, hFmaxp, LFp, hLFp, hbdFp, hlipFp⟩ := coefff_right (P := P) (φm := φm) (φp := φp) i
  obtain ⟨C_U, hC_U, hU⟩ := eps_abs_deriv_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨B, hB, hKsub⟩ := corrTerm_abs_le (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨C_K, hC_K, hKx⟩ := corrTerm_x_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨max (LA * C_U * B + LF * B + Amax * C_K)
    (LAp * C_U * B + LFp * B + Amaxp * C_K) + 1, by positivity, ?_⟩
  intro ε hε hε1 hεE t
  constructor
  · intro x hx hseg
    have hxtm : (x, t) ∈ leftClosed P.x0 := ⟨hx.1.le, hx.2.le⟩
    have hεE' : ε ∈ Icc 0 E := ⟨hε.le, hεE.le⟩
    have hpt := diff_term_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx (A := fun z => full P.Am ((z, x, t), ε))
      (f := fun z => full P.fm ((z, x, t), ε)) hseg
      (fun a b ha hb => hlipA x t hxtm ε hεE' a ha b hb)
      (fun a b ha hb => hlipF x t hxtm ε hεE' a ha b hb)
      (fun a ha => hbdA x t hxtm ε hεE' a ha)
    have hkxl : |deriv (fun y => KK P φm φp Qm Qp E ε y t) x| ≤ C_K * ε := by
      have h0 := (corrTerm_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.2).deriv
      rw [h0, abs_zero]
      exact mul_nonneg hC_K.le hε.le
    have hscal := scalar_diff_compose (p := deriv (fun y => U2 P φm φp Qm Qp E ε y t) x)
      (K := KK P φm φp Qm Qp E ε x t) (q := deriv (fun y => KK P φm φp Qm Qp E ε y t) x)
      (LA := LA) (Lf := LF) (Amax := Amax) (C_U := C_U) (B := B) (C_K := C_K)
      hε hε1.le hLA hLF hAmax hB.le hC_K.le
      ((hU ε hε hε1 hεE t).1 x hx) (hKsub ε hε x t) hkxl
    have hmaxL : LA * C_U * B + LF * B + Amax * C_K
        ≤ max (LA * C_U * B + LF * B + Amax * C_K)
            (LAp * C_U * B + LFp * B + Amaxp * C_K) + 1 :=
      (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact hpt.trans (hscal.trans (mul_le_mul_of_nonneg_right hmaxL hε.le))
  · intro x hx hseg
    have hxtm : (x, t) ∈ rightClosed P.x0 := ⟨hx.1.le, hx.2.le⟩
    have hεE' : ε ∈ Icc 0 E := ⟨hε.le, hεE.le⟩
    have hpt := diff_term_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx (A := fun z => full P.Ap ((z, x, t), ε))
      (f := fun z => full P.fp ((z, x, t), ε)) hseg
      (fun a b ha hb => hlipAp x t hxtm ε hεE' a ha b hb)
      (fun a b ha hb => hlipFp x t hxtm ε hεE' a ha b hb)
      (fun a ha => hbdAp x t hxtm ε hεE' a ha)
    have hscal := scalar_diff_compose (p := deriv (fun y => U2 P φm φp Qm Qp E ε y t) x)
      (K := KK P φm φp Qm Qp E ε x t) (q := deriv (fun y => KK P φm φp Qm Qp E ε y t) x)
      (LA := LAp) (Lf := LFp) (Amax := Amaxp) (C_U := C_U) (B := B) (C_K := C_K)
      hε hε1.le hLAp hLFp hAmaxp hB.le hC_K.le
      ((hU ε hε hε1 hεE t).2 x hx) (hKsub ε hε x t) (hKx ε hε x t hx.1)
    have hmaxR : LAp * C_U * B + LFp * B + Amaxp * C_K
        ≤ max (LA * C_U * B + LF * B + Amax * C_K)
            (LAp * C_U * B + LFp * B + Amaxp * C_K) + 1 :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact hpt.trans (hscal.trans (mul_le_mul_of_nonneg_right hmaxR hε.le))
end DiplomPhysical.Pullback.ProtoR43
