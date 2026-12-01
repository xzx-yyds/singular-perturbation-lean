import SingularPerturbation.ClosedSideTaylor
import SingularPerturbation.Peano
import SingularPerturbation.SecondOrder.NextBlockTarget_SecondOrderBarrier

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
theorem coeff_eq_of_peano {n : ℕ} {g : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun s => (g s - c * s ^ n) / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    coeff n g = c := by
  refine coeff_eq_of_tendsto ?_
  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ^ n ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero n (ne_of_gt hs)
  have heq : (fun s => (g s - c * s ^ n) / s ^ n + c)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun s => g s / s ^ n) := by
    filter_upwards [hne] with s hs
    field_simp
    ring
  have ht : Tendsto (fun s => (g s - c * s ^ n) / s ^ n + c) (𝓝[>] (0 : ℝ)) (𝓝 (0 + c)) :=
    h.add tendsto_const_nhds
  simpa using ht.congr' heq
theorem coeff_congr {n : ℕ} {f g : ℝ → ℝ}
    (h : (fun s => f s / s ^ n) =ᶠ[𝓝[>] (0 : ℝ)] (fun s => g s / s ^ n)) :
    coeff n f = coeff n g := by
  unfold coeff
  by_cases hc : ∃ a, Tendsto (fun s => f s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a)
  · obtain ⟨a, ha⟩ := hc
    rw [ha.limUnder_eq]
    exact ((ha.congr' h).limUnder_eq).symm
  · have hc' : ¬ ∃ a, Tendsto (fun s => g s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      intro hg
      obtain ⟨a, ha⟩ := hg
      exact hc ⟨a, ha.congr' h.symm⟩
    rw [limUnder_of_not_tendsto hc, limUnder_of_not_tendsto hc']
theorem coeff_sub_of_tendsto {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun s => f s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hg : Tendsto (fun s => g s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    coeff n (fun s => f s - g s) = a - b := by
  refine coeff_eq_of_tendsto ?_
  simpa only [sub_div] using hf.sub hg
theorem coeff_add_of_tendsto {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun s => f s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hg : Tendsto (fun s => g s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    coeff n (fun s => f s + g s) = a + b := by
  refine coeff_eq_of_tendsto ?_
  simpa only [add_div] using hf.add hg
theorem coeff_const_mul_of_tendsto {n : ℕ} {g : ℝ → ℝ} {c a : ℝ}
    (h : Tendsto (fun s => g s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    coeff n (fun s => c * g s) = c * a := by
  refine coeff_eq_of_tendsto ?_
  simpa only [mul_div_assoc] using h.const_mul c
theorem coeff_neg_of_tendsto {n : ℕ} {g : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun s => g s / s ^ n) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    coeff n (fun s => -g s) = -a := by
  refine coeff_eq_of_tendsto ?_
  simpa only [neg_div] using h.neg
@[simp] theorem mem_layerDomain_minus {ξ : ℝ} : ξ ∈ layerDomain Side.minus ↔ ξ ≤ 0 := by
  simp [layerDomain]
@[simp] theorem mem_layerDomain_plus {ξ : ℝ} : ξ ∈ layerDomain Side.plus ↔ 0 ≤ ξ := by
  simp [layerDomain]
@[simp] theorem sideA_minus (P : EquationData) : sideA P Side.minus = P.Am := rfl
@[simp] theorem sideA_plus (P : EquationData) : sideA P Side.plus = P.Ap := rfl
@[simp] theorem sideF_minus (P : EquationData) : sideF P Side.minus = P.fm := rfl
@[simp] theorem sideF_plus (P : EquationData) : sideF P Side.plus = P.fp := rfl
@[simp] theorem outer_minus (φm φp : Field) : outer φm φp Side.minus = φm := rfl
@[simp] theorem outer_plus (φm φp : Field) : outer φm φp Side.plus = φp := rfl
theorem xi_le_zero {P : EquationData} {ε x t : ℝ} (hε : 0 < ε) (hx : x ≤ P.x0 t) :
    xi P ε x t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
theorem xi_nonneg {P : EquationData} {ε x t : ℝ} (hε : 0 < ε) (hx : P.x0 t ≤ x) :
    0 ≤ xi P ε x t :=
  div_nonneg (by linarith) hε.le
theorem xi_neg_of_lt {P : EquationData} {ε x t : ℝ} (hε : 0 < ε) (hx : x < P.x0 t) :
    xi P ε x t < 0 :=
  div_neg_of_neg_of_pos (by linarith) hε
theorem xi_pos_of_lt {P : EquationData} {ε x t : ℝ} (hε : 0 < ε) (hx : P.x0 t < x) :
    0 < xi P ε x t :=
  div_pos (by linarith) hε
theorem x0_add_mul_xi {P : EquationData} {ε x t : ℝ} (hε : ε ≠ 0) :
    P.x0 t + ε * xi P ε x t = x := by
  unfold xi
  field_simp
  ring
theorem mul_xi {P : EquationData} {ε x t : ℝ} (hε : ε ≠ 0) :
    ε * xi P ε x t = x - P.x0 t := by
  unfold xi
  field_simp
theorem xi_mem_layerDomain_minus {P : EquationData} {ε x t : ℝ} (hε : 0 < ε) (hx : x ≤ P.x0 t) :
    xi P ε x t ∈ layerDomain Side.minus :=
  mem_layerDomain_minus.mpr (xi_le_zero hε hx)
theorem xi_mem_layerDomain_plus {P : EquationData} {ε x t : ℝ} (hε : 0 < ε) (hx : P.x0 t ≤ x) :
    xi P ε x t ∈ layerDomain Side.plus :=
  mem_layerDomain_plus.mpr (xi_nonneg hε hx)
@[simp] theorem mem_sideDomain_minus {P : EquationData} {p : ℝ × ℝ} :
    p ∈ sideDomain P Side.minus ↔ -1 ≤ p.1 ∧ p.1 ≤ P.x0 p.2 :=
  Iff.rfl
@[simp] theorem mem_sideDomain_plus {P : EquationData} {p : ℝ × ℝ} :
    p ∈ sideDomain P Side.plus ↔ P.x0 p.2 ≤ p.1 ∧ p.1 ≤ 1 :=
  Iff.rfl
theorem sideDomain_subset_closedStrip {P : EquationData} {side : Side} {p : ℝ × ℝ}
    (h : P.x0 p.2 ∈ Ioo (-1 : ℝ) 1) (hp : p ∈ sideDomain P side) : p ∈ closedStrip := by
  cases side with
  | minus => exact ⟨⟨hp.1, le_trans hp.2 h.2.le⟩, trivial⟩
  | plus => exact ⟨⟨le_trans h.1.le hp.1, hp.2⟩, trivial⟩
theorem mem_sideInterval_minus {P : EquationData} {x t : ℝ} :
    x ∈ sideInterval P Side.minus t ↔ -1 ≤ x ∧ x ≤ P.x0 t :=
  Iff.rfl
theorem mem_sideInterval_plus {P : EquationData} {x t : ℝ} :
    x ∈ sideInterval P Side.plus t ↔ P.x0 t ≤ x ∧ x ≤ 1 :=
  Iff.rfl
theorem outerEndpoint_mem_sideInterval {P : EquationData} {side : Side} {t : ℝ}
    (h : P.x0 t ∈ Ioo (-1 : ℝ) 1) : outerEndpoint side ∈ sideInterval P side t := by
  cases side with
  | minus => exact ⟨le_rfl, h.1.le⟩
  | plus => exact ⟨h.2.le, le_rfl⟩
theorem barrier_of_le {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (D : Pieces) (σ ε x t : ℝ) (hx : x ≤ P.x0 t) :
    barrier P φm φp Qm Qp p₀ E D σ ε x t =
      assembledSide P φm φp Qm Qp p₀ E D Side.minus σ ε x t := by
  simp only [barrier]
  exact ite_eq_left hx
theorem barrier_of_gt {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (D : Pieces) (σ ε x t : ℝ) (hx : P.x0 t < x) :
    barrier P φm φp Qm Qp p₀ E D σ ε x t =
      assembledSide P φm φp Qm Qp p₀ E D Side.plus σ ε x t := by
  simp only [barrier]
  exact ite_eq_right (not_le.mpr hx)
theorem paperU1_of_le {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (D : Pieces) (ε x t : ℝ) (hx : x ≤ P.x0 t) :
    paperU1 P φm φp Qm Qp p₀ E D ε x t =
      paperSide1 P φm φp Qm Qp p₀ E D Side.minus ε x t := by
  simp only [paperU1]
  exact ite_eq_left hx
theorem paperU1_of_gt {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (D : Pieces) (ε x t : ℝ) (hx : P.x0 t < x) :
    paperU1 P φm φp Qm Qp p₀ E D ε x t =
      paperSide1 P φm φp Qm Qp p₀ E D Side.plus ε x t := by
  simp only [paperU1]
  exact ite_eq_right (not_le.mpr hx)
theorem level_sub_p0 {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (D : Pieces) (σ ε t : ℝ) :
    level P φm φp Qm Qp E D σ ε t (p₀ t) - p₀ t =
      ε * p1 P φm φp Qm Qp E t + ε ^ 2 * (D.p2 t + σ * D.delta) := by
  simp only [level]
  ring
theorem regPoly_zero {P : EquationData} (φm φp : Field) (E : ℝ) (D : Pieces)
    (side : Side) (x t : ℝ) :
    regPoly P φm φp E D side 0 x t = outer φm φp side x t := by
  simp only [regPoly]
  ring
theorem centerBase_zero {P : EquationData} (φm φp : Field) (E : ℝ) (D : Pieces)
    (side : Side) (ξ t p : ℝ) :
    centerBase P φm φp E D side 0 ξ t p =
      outer φm φp side (P.x0 t) t + D.Q0 side ξ t p := by
  simp only [centerBase, regPoly]
  ring
theorem simple_hAm3 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 3 (full P.Am) (Kminus P E) :=
  s.hAm4.of_le (by norm_num)
theorem simple_hAm2 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 2 (full P.Am) (Kminus P E) :=
  s.hAm4.of_le (by norm_num)
theorem simple_hfm2 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 2 (full P.fm) (Kminus P E) :=
  s.hfm3.of_le (by norm_num)
theorem simple_hAp3 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 3 (full P.Ap) (Kplus P E) :=
  s.hAp4.of_le (by norm_num)
theorem simple_hAp2 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 2 (full P.Ap) (Kplus P E) :=
  s.hAp4.of_le (by norm_num)
theorem simple_hfp2 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 2 (full P.fp) (Kplus P E) :=
  s.hfp3.of_le (by norm_num)
theorem simple_sliceAm {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    DiplomPhysical.Pullback.ThirdCoefficients.SliceC3 P.Am P.stateLo P.stateHi (leftClosed P.x0) :=
  DiplomPhysical.Pullback.ThirdCoefficients.sliceC3_of_data s.toInputs.hE.le (simple_hAm3 s)
theorem simple_sliceFm {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    DiplomPhysical.Pullback.ThirdCoefficients.SliceC3 P.fm P.stateLo P.stateHi (leftClosed P.x0) :=
  DiplomPhysical.Pullback.ThirdCoefficients.sliceC3_of_data s.toInputs.hE.le s.hfm3
theorem simple_sliceAp {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    DiplomPhysical.Pullback.ThirdCoefficients.SliceC3 P.Ap P.stateLo P.stateHi (rightClosed P.x0) :=
  DiplomPhysical.Pullback.ThirdCoefficients.sliceC3_of_data s.toInputs.hE.le (simple_hAp3 s)
theorem simple_sliceFp {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (s : SecondBarrierInputsSimple P φm φp p₀ E) :
    DiplomPhysical.Pullback.ThirdCoefficients.SliceC3 P.fp P.stateLo P.stateHi (rightClosed P.x0) :=
  DiplomPhysical.Pullback.ThirdCoefficients.sliceC3_of_data s.toInputs.hE.le s.hfp3
theorem sq_of_mem_sign {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) : σ * σ = 1 := by
  rcases hσ with h | h <;> rw [h] <;> norm_num
theorem abs_of_mem_sign {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) : |σ| = 1 := by
  rcases hσ with h | h <;> rw [h] <;> norm_num
theorem ne_zero_of_mem_sign {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) : σ ≠ 0 := by
  rcases hσ with h | h <;> rw [h] <;> norm_num
theorem exists_eps_le_min {E : ℝ} (hE : 0 < E) :
    ∃ εs : ℝ, 0 < εs ∧ εs ≤ min 1 E :=
  ⟨min 1 E / 2, by have := lt_min zero_lt_one hE; linarith,
    by have := lt_min zero_lt_one hE; linarith⟩
theorem exists_small_const {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ εs : ℝ, 0 < εs ∧ C * εs ≤ c / 2 := by
  refine ⟨c / (4 * C), by positivity, ?_⟩
  have h : C * (c / (4 * C)) = c / 4 := by
    field_simp
  linarith
theorem abs_bound_of_contDiff_periodic {k : ℕ∞ω} {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (_hk : k ≠ 0) (hf : ContDiff ℝ k f) (hp : Function.Periodic f T) :
    ∃ B, 0 ≤ B ∧ ∀ t, |f t| ≤ B :=
  DiplomPhysical.Pullback.WeightedSource.bounded_phase hT hf.continuous hp
theorem levels_in_tube_of_bounds {P : EquationData} {φm φp Qm Qp : Field} {p₀ : ℝ → ℝ}
    {E : ℝ} (D : Pieces) (hE : 0 < E) {B1 B2 r : ℝ} (hr : 0 < r)
    (hb1 : ∀ t, |p1 P φm φp Qm Qp E t| ≤ B1) (hb2 : ∀ t, |D.p2 t| ≤ B2) :
    ∃ εs : ℝ, 0 < εs ∧ εs ≤ min 1 E ∧ ∀ ε, 0 < ε → ε < εs → ∀ t σ,
      σ ∈ ({-1, 1} : Set ℝ) →
      |level P φm φp Qm Qp E D σ ε t (p₀ t) - p₀ t| < r := by
  have hB1 : 0 ≤ max B1 0 := le_max_right _ _
  have hB2 : 0 ≤ max B2 0 := le_max_right _ _
  set B : ℝ := max B1 0 + max B2 0 + |D.delta| + 1 with hB
  have hBpos : 0 < B := by positivity
  refine ⟨min (min 1 E) (r / (2 * B)), ?_, ?_, ?_⟩
  · have h1 : 0 < min 1 E := lt_min zero_lt_one hE
    have h2 : 0 < r / (2 * B) := by positivity
    exact lt_min h1 h2
  · exact min_le_left _ _
  · intro ε hε hlt t σ hσ
    have hε1 : ε < 1 := lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _))
    have hεB : ε < r / (2 * B) := lt_of_lt_of_le hlt (min_le_right _ _)
    have habs : |level P φm φp Qm Qp E D σ ε t (p₀ t) - p₀ t|
        ≤ ε * (max B1 0) + ε ^ 2 * (max B2 0 + |D.delta|) := by
      rw [level_sub_p0]
      have h1 : |p1 P φm φp Qm Qp E t| ≤ max B1 0 := (hb1 t).trans (le_max_left _ _)
      have h2 : |D.p2 t| ≤ max B2 0 := (hb2 t).trans (le_max_left _ _)
      have h3 : |D.p2 t + σ * D.delta| ≤ max B2 0 + |D.delta| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_mem_sign hσ, one_mul]
        linarith
      calc |ε * p1 P φm φp Qm Qp E t + ε ^ 2 * (D.p2 t + σ * D.delta)|
          ≤ |ε * p1 P φm φp Qm Qp E t| + |ε ^ 2 * (D.p2 t + σ * D.delta)| := abs_add_le _ _
        _ = ε * |p1 P φm φp Qm Qp E t| + ε ^ 2 * |D.p2 t + σ * D.delta| := by
            rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (by positivity : (0:ℝ) < ε ^ 2)]
        _ ≤ ε * (max B1 0) + ε ^ 2 * (max B2 0 + |D.delta|) := by
            refine add_le_add (mul_le_mul_of_nonneg_left h1 hε.le)
              (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hstep : ε * (max B1 0) + ε ^ 2 * (max B2 0 + |D.delta|) ≤ ε * B := by
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      have h4 : ε ^ 2 * (max B2 0 + |D.delta|) ≤ ε * (max B2 0 + |D.delta|) :=
        mul_le_mul_of_nonneg_right hε2 (by positivity)
      have h5 : ε * (max B1 0) + ε * (max B2 0 + |D.delta|)
          = ε * (max B1 0 + max B2 0 + |D.delta|) := by ring
      have h6 : ε * (max B1 0 + max B2 0 + |D.delta|) ≤ ε * B := by
        rw [hB]
        nlinarith [hε.le]
      linarith
    have hfin : ε * B < r := by
      have hstep2 : ε * B < (r / (2 * B)) * B := mul_lt_mul_of_pos_right hεB hBpos
      have hrw : (r / (2 * B)) * B = r / 2 := by
        have hBne : B ≠ 0 := ne_of_gt hBpos
        field_simp
      linarith
    linarith [habs, hstep, hfin]
end Rev128SecondOrderBarrier
