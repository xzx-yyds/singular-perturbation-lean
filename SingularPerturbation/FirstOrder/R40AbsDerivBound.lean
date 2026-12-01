import SingularPerturbation.FirstOrder.R39FinalBound

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.InterfaceJets
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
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
open DiplomPhysical.Pullback.ProtoR35
open DiplomPhysical.Pullback.ProtoR36
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR6D
namespace DiplomPhysical.Pullback.ProtoR40
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem weighted_sum_bound {ε a b c d M Q V : ℝ} (he : 0 < ε) (h1 : ε ≤ 1)
    (hm : |a| + |c| ≤ M) (hq : |b| ≤ Q) (hv : |d| ≤ V) :
    ε * |a + (1 / ε) * b + ε * c + d| ≤ M + Q + V := by
  have hid : ε * (a + (1 / ε) * b + ε * c + d) = ε * a + b + (ε * ε) * c + ε * d := by
    field_simp [ne_of_gt he]
  have hsq : ε * ε ≤ 1 := (mul_le_of_le_one_left he.le h1).trans h1
  rw [← abs_of_pos he, ← abs_mul, abs_of_pos he, hid]
  calc
    _ ≤ |ε * a| + |b| + |(ε * ε) * c| + |ε * d| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) (le_refl _))) (le_refl _))
    _ ≤ |a| + |b| + |c| + |d| := by
      simp only [abs_mul, abs_of_pos he]
      gcongr <;> first | exact mul_le_of_le_one_left (abs_nonneg _) h1 | exact mul_le_of_le_one_left (abs_nonneg _) hsq
    _ ≤ M + Q + V := by linarith
set_option maxHeartbeats 8000000 in
theorem chartR_phiRat (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    P.fp (φp x t) x t 0 / P.Ap (φp x t) x t 0
      = FR P φp ((x - 1) / (P.x0 t - 1)) t / AR P φp ((x - 1) / (P.x0 t - 1)) t := by
  obtain ⟨-, hcoord⟩ := chartR_mem (P := P) (E := E) i hx
  simp only [FR, AR, hcoord, RegularData.full]
set_option maxHeartbeats 8000000 in
theorem chartR_regRat (i : Inputs P φm φp p₀ E) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    (RegularData.source P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
          (rightClosed P.x0) (Function.uncurry φp) (x, t)
        - RegularData.weightW P.Ap P.fp (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
            (rightClosed P.x0) (Function.uncurry φp) (x, t) * regP P φp E x t)
        / RegularData.weightA P.Ap (Function.uncurry φp) (x, t)
      = (SR P φp E ((x - 1) / (P.x0 t - 1)) t
          - WR P φp E ((x - 1) / (P.x0 t - 1)) t
              * regSolP P φp E ((x - 1) / (P.x0 t - 1)) t)
        / AR P φp ((x - 1) / (P.x0 t - 1)) t := by
  obtain ⟨-, hcoord⟩ := chartR_mem (P := P) (E := E) i hx
  have hx1 : P.x0 t < x := hx.1
  have hx2 : x < 1 := hx.2
  have hne : P.x0 t - 1 ≠ 0 := by linarith
  have harg : (coordinate 1 P.x0 ((x - 1) / (P.x0 t - 1)) t - 1) / (P.x0 t - 1)
      = (x - 1) / (P.x0 t - 1) := by rw [hcoord]
  have hreg : regSolP P φp E ((x - 1) / (P.x0 t - 1)) t = regP P φp E x t := by
    rw [← harg, ← regP_eq_regSolP (P := P) (φp := φp) (E := E)
      (coordinate 1 P.x0 ((x - 1) / (P.x0 t - 1)) t) t, hcoord]
  simp only [SR, WR, AR, hcoord, hreg, RegularData.full, RegularData.weightA, RegularData.graph,
    Function.uncurry_apply_pair]
theorem layerV_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ t ξ,
      (ξ ≤ 0 → |leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
        (dMinus P φm φp Qm Qp E) ξ t| ≤ C) ∧
      (0 ≤ ξ → |outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) ξ t| ≤ C) := by
  obtain ⟨C, hC, k, hk, hdec⟩ := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q).decay
  have hdecay : ∀ ξ : ℝ, Real.exp (-k * |ξ|) ≤ 1 := by
    intro ξ
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ k * |ξ| := mul_nonneg hk.le (abs_nonneg ξ)
    linarith
  refine ⟨C, hC, fun t ξ => ⟨fun hξ => ?_, fun hξ => ?_⟩⟩
  · have h := (hdec t ξ).1 hξ
    have hle : |leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t|
        ≤ |leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t|
          + |leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) ξ t| :=
      le_add_of_nonneg_left (abs_nonneg _)
    refine hle.trans ((h.trans ?_))
    exact mul_le_of_le_one_right hC.le (hdecay ξ)
  · have h := (hdec t ξ).2 hξ
    have hle : |outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t|
        ≤ |outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t|
          + |outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) ξ t| :=
      le_add_of_nonneg_left (abs_nonneg _)
    refine hle.trans ((h.trans ?_))
    exact mul_le_of_le_one_right hC.le (hdecay ξ)
set_option maxHeartbeats 16000000 in
theorem eps_abs_deriv_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ε < E → ∀ t : ℝ,
      (∀ x : ℝ, x ∈ Ioo (-1) (P.x0 t) →
        ε * |deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x| ≤ C) ∧
      (∀ x : ℝ, x ∈ Ioo (P.x0 t) 1 →
        ε * |deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x| ≤ C) := by
  obtain ⟨M_L, hM_L, bL⟩ := GL_bound (P := P) (φm := φm) (E := E) i
  obtain ⟨M_R, hM_R, bR⟩ := GR_bound (P := P) (φp := φp) (E := E) i
  obtain ⟨C_Q, hC_Q, bQ⟩ := Q0_slope_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  obtain ⟨C_V, hC_V, bV⟩ := layerV_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨max M_L M_R + C_Q + C_V + 1, by positivity, fun ε hε hε1 _hεE t => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨hs, _hcoord⟩ := chartL_mem (P := P) (E := E) i hx
    have hξ : (x - P.x0 t) / ε < 0 := div_neg_of_neg_of_pos (by linarith [hx.2]) hε
    have hderiv := (Un2_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε hx).deriv
    have hphi := chartL_phiRat (P := P) (E := E) i hx
    have hreg := chartL_regRat (P := P) (E := E) i hx
    have hm : |(-(P.fm (φm x t) x t 0 / P.Am (φm x t) x t 0))|
        + |((RegularData.source P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (x, t)
            - RegularData.weightW P.Am P.fm
                (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                (Function.uncurry φm) (x, t) * regM P φm E x t)
            / RegularData.weightA P.Am (Function.uncurry φm) (x, t))| ≤ M_L := by
      rw [hphi, hreg]
      exact bL _ hs t
    have hq : |deriv (fun ξ => Qm ξ t) ((x - P.x0 t) / ε)| ≤ C_Q := (bQ t _).1 hξ.le
    have hv : |leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
        ((x - P.x0 t) / ε) t| ≤ C_V := (bV t _).1 hξ.le
    rw [hderiv]
    refine (weighted_sum_bound (a := -(P.fm (φm x t) x t 0 / P.Am (φm x t) x t 0))
      (b := deriv (fun ξ => Qm ξ t) ((x - P.x0 t) / ε))
      (c := (RegularData.source P.Am P.fm
              (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
              (Function.uncurry φm) (x, t)
            - RegularData.weightW P.Am P.fm
                (RegularData.box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0)
                (Function.uncurry φm) (x, t) * regM P φm E x t)
            / RegularData.weightA P.Am (Function.uncurry φm) (x, t))
      (d := leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
        ((x - P.x0 t) / ε) t)
      (M := M_L) (Q := C_Q) (V := C_V) hε hε1.le hm hq hv).trans ?_
    linarith [le_max_left M_L M_R]
  · intro x hx
    obtain ⟨hs, _hcoord⟩ := chartR_mem (P := P) (E := E) i hx
    have hξ : 0 < (x - P.x0 t) / ε := div_pos (by linarith [hx.1]) hε
    have hderiv := (Un2_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε hx).deriv
    have hphi := chartR_phiRat (P := P) (E := E) i hx
    have hreg := chartR_regRat (P := P) (E := E) i hx
    have hm : |(-(P.fp (φp x t) x t 0 / P.Ap (φp x t) x t 0))|
        + |((RegularData.source P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (x, t)
            - RegularData.weightW P.Ap P.fp
                (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                (Function.uncurry φp) (x, t) * regP P φp E x t)
            / RegularData.weightA P.Ap (Function.uncurry φp) (x, t))| ≤ M_R := by
      rw [hphi, hreg]
      exact bR _ hs t
    have hq : |deriv (fun ξ => Qp ξ t) ((x - P.x0 t) / ε)| ≤ C_Q := (bQ t _).2 hξ.le
    have hv : |outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
        ((x - P.x0 t) / ε) t| ≤ C_V := (bV t _).2 hξ.le
    rw [hderiv]
    refine (weighted_sum_bound (a := -(P.fp (φp x t) x t 0 / P.Ap (φp x t) x t 0))
      (b := deriv (fun ξ => Qp ξ t) ((x - P.x0 t) / ε))
      (c := (RegularData.source P.Ap P.fp
              (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
              (Function.uncurry φp) (x, t)
            - RegularData.weightW P.Ap P.fp
                (RegularData.box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
                (Function.uncurry φp) (x, t) * regP P φp E x t)
            / RegularData.weightA P.Ap (Function.uncurry φp) (x, t))
      (d := outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
        ((x - P.x0 t) / ε) t)
      (M := M_R) (Q := C_Q) (V := C_V) hε hε1.le hm hq hv).trans ?_
    linarith [le_max_right M_L M_R]
end DiplomPhysical.Pullback.ProtoR40
