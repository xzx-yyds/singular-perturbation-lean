import SingularPerturbation.SecondOrder.Rev128SecQ0TailB1End
import SingularPerturbation.SecondOrder.Rev128SecQ0TailC1

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
private theorem mul_const_exp {c g ξ A B κ : ℝ} (hA : 0 ≤ A) (hc : |c| ≤ A)
    (hg : |g| ≤ B * Real.exp (-κ * |ξ|)) :
    |c * g| ≤ (A * B) * Real.exp (-κ * |ξ|) := by
  rw [abs_mul]
  calc |c| * |g| ≤ A * (B * Real.exp (-κ * |ξ|)) := mul_le_mul hc hg (abs_nonneg _) hA
    _ = (A * B) * Real.exp (-κ * |ξ|) := by ring
private theorem mul_exp_const {f c ξ A B κ : ℝ} (hA : 0 ≤ A)
    (hf : |f| ≤ A * Real.exp (-κ * |ξ|)) (hc : |c| ≤ B) :
    |f * c| ≤ (A * B) * Real.exp (-κ * |ξ|) := by
  rw [abs_mul]
  calc |f| * |c| ≤ (A * Real.exp (-κ * |ξ|)) * B :=
        mul_le_mul hf hc (abs_nonneg _) (by positivity)
    _ = (A * B) * Real.exp (-κ * |ξ|) := by ring
private theorem mul_exp_exp {f g ξ A B κ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hf : |f| ≤ A * Real.exp (-κ * |ξ|)) (hg : |g| ≤ B * Real.exp (-κ * |ξ|)) :
    |f * g| ≤ (A * B) * Real.exp (-κ * |ξ|) := by
  rw [abs_mul]
  have h1 : |f| * |g|
      ≤ (A * Real.exp (-κ * |ξ|)) * (B * Real.exp (-κ * |ξ|)) :=
    mul_le_mul hf hg (abs_nonneg _) (by positivity)
  have h3 : Real.exp (-κ * |ξ|) * Real.exp (-κ * |ξ|) ≤ Real.exp (-κ * |ξ|) :=
    exp_mul_self_le hκ ξ
  calc |f| * |g|
      ≤ (A * Real.exp (-κ * |ξ|)) * (B * Real.exp (-κ * |ξ|)) := h1
    _ = (A * B) * (Real.exp (-κ * |ξ|) * Real.exp (-κ * |ξ|)) := by ring
    _ ≤ (A * B) * Real.exp (-κ * |ξ|) := mul_le_mul_of_nonneg_left h3 (by positivity)
private theorem triple_le {c f g ξ Ac Af Ag κ : ℝ} (hAc : 0 ≤ Ac) (hAf : 0 ≤ Af)
    (hAg : 0 ≤ Ag) (hκ : 0 < κ) (hc : |c| ≤ Ac)
    (hf : |f| ≤ Af * Real.exp (-κ * |ξ|)) (hg : |g| ≤ Ag * Real.exp (-κ * |ξ|)) :
    |c * f * g| ≤ (Ac * Af * Ag) * Real.exp (-κ * |ξ|) := by
  have h1 := mul_const_exp hAc hc hf
  have h2 := mul_exp_exp (mul_nonneg hAc hAf) hAg hκ h1 hg
  calc |c * f * g| ≤ ((Ac * Af) * Ag) * Real.exp (-κ * |ξ|) := h2
    _ = (Ac * Af * Ag) * Real.exp (-κ * |ξ|) := by ring
private theorem add_exp_exp {f g ξ A B κ : ℝ}
    (hf : |f| ≤ A * Real.exp (-κ * |ξ|)) (hg : |g| ≤ B * Real.exp (-κ * |ξ|)) :
    |f + g| ≤ (A + B) * Real.exp (-κ * |ξ|) := by
  refine (abs_add_le f g).trans ?_
  rw [add_mul]
  exact add_le_add hf hg
private theorem lin_le {f g f' g' ξ Af Ag Bf Bg κ : ℝ} (hAf : 0 ≤ Af) (hBf : 0 ≤ Bf)
    (hf : |f| ≤ Af) (hg : |g| ≤ Ag * Real.exp (-κ * |ξ|))
    (hf' : |f'| ≤ Bf) (hg' : |g'| ≤ Bg * Real.exp (-κ * |ξ|)) :
    |f * g + f' * g'| ≤ (Af * Ag + Bf * Bg) * Real.exp (-κ * |ξ|) :=
  add_exp_exp (mul_const_exp hAf hf hg) (mul_const_exp hBf hf' hg')
private theorem sum4_le {f1 f2 f3 f4 : ℝ} {ξ A1 A2 A3 A4 κ : ℝ}
    (h1 : |f1| ≤ A1 * Real.exp (-κ * |ξ|)) (h2 : |f2| ≤ A2 * Real.exp (-κ * |ξ|))
    (h3 : |f3| ≤ A3 * Real.exp (-κ * |ξ|)) (h4 : |f4| ≤ A4 * Real.exp (-κ * |ξ|)) :
    |f1 + f2 + f3 + f4| ≤ (A1 + A2 + A3 + A4) * Real.exp (-κ * |ξ|) :=
  add_exp_exp (add_exp_exp (add_exp_exp h1 h2) h3) h4
private theorem rescale {f : ℝ} {ξ C C' κ κ' : ℝ} (hC : 0 ≤ C) (hCC' : C ≤ C')
    (hκ : κ' ≤ κ) (h : |f| ≤ C * Real.exp (-κ * |ξ|)) :
    |f| ≤ C' * Real.exp (-κ' * |ξ|) :=
  h.trans (mul_le_mul hCC' (exp_neg_le_of_le hκ) (Real.exp_pos _).le
    (le_trans hC hCC'))
private theorem exp_le_one {κ : ℝ} (hκ : 0 ≤ κ) (ξ : ℝ) :
    Real.exp (-κ * |ξ|) ≤ 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])
private theorem familyXi_Q0cand_eq_deriv (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {side : Side} {t p ξ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) :
    familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p
      = deriv (fun y => Q0cand P φm φp side y t p) ξ := by
  have h1 := derivWithin_eq_deriv_of_hasDerivAt (layerDomain_uniqueDiff side hξ)
    (Q0slice_xi_hasDerivAt i side hξ ⟨hlo, hhi⟩)
  show derivWithin (fun z => Q0cand P φm φp side z t p) (layerDomain side) ξ = _
  rw [h1]
private theorem q0Wxi_le {side : Side} {p t ξ MA MP C0 Cq κ : ℝ}
    (hCq : 0 ≤ Cq) (hAt : |q0At P φm φp side t ξ p| ≤ MA)
    (hqT : |q0T P φm φp side p ξ t| ≤ Cq * Real.exp (-κ * |ξ|))
    (hR : |q0R P φm φp side p ξ t| ≤ (MP * C0) * Real.exp (-κ * |ξ|)) :
    |q0Wxi P φm φp side p t ξ| ≤ (Cq * MA + MP * C0) * Real.exp (-κ * |ξ|) := by
  have h1 : |q0T P φm φp side p ξ t * q0At P φm φp side t ξ p|
      ≤ (Cq * MA) * Real.exp (-κ * |ξ|) := mul_exp_const hCq hqT hAt
  have h2 := add_exp_exp h1 hR
  simpa only [q0Wxi] using h2
private theorem q0Dv_le {side : Side} {p t ξ Mw Cψ d κ : ℝ}
    (hd : 0 < d) (hMw : 0 ≤ Mw) (hCψ : 0 ≤ Cψ)
    (hwξ : |q0Wxi P φm φp side p t ξ| ≤ Mw * Real.exp (-κ * |ξ|))
    (hwξ0 : |q0Wxi P φm φp side p t 0| ≤ Mw)
    (hψ : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
      ≤ Cψ * Real.exp (-κ * |ξ|))
    (hψ0 : |familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p| ≤ Cψ)
    (hdψ : d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    |q0Dv P φm φp side p t ξ| ≤ ((Mw * Cψ + Cψ * Mw) / d ^ 2) * Real.exp (-κ * |ξ|) := by
  set ψ0 : ℝ := familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p with hψ0def
  set w0 : ℝ := q0Wxi P φm φp side p t 0 with hw0def
  have hψ0pos : 0 < ψ0 := lt_of_lt_of_le hd (by rw [hψ0def]; exact hdψ)
  have hden : d ^ 2 ≤ ψ0 ^ 2 := by nlinarith
  have h1 : |q0Wxi P φm φp side p t ξ * ψ0| ≤ (Mw * Cψ) * Real.exp (-κ * |ξ|) :=
    mul_exp_const hMw hwξ hψ0
  have h2 : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p * w0|
      ≤ (Cψ * Mw) * Real.exp (-κ * |ξ|) :=
    mul_exp_const hCψ hψ hwξ0
  have hnum : |q0Wxi P φm φp side p t ξ * ψ0
        - familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p * w0|
      ≤ (Mw * Cψ + Cψ * Mw) * Real.exp (-κ * |ξ|) := by
    have hsum : |q0Wxi P φm φp side p t ξ * ψ0
          + -(familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p * w0)|
        ≤ |q0Wxi P φm φp side p t ξ * ψ0|
          + |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p * w0| := by
      simpa only [abs_neg] using abs_add_le (q0Wxi P φm φp side p t ξ * ψ0)
        (-(familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p * w0))
    rw [sub_eq_add_neg]
    refine hsum.trans ?_
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hsq : 0 < ψ0 ^ 2 := by positivity
  have hgoal : q0Dv P φm φp side p t ξ
      = (q0Wxi P φm φp side p t ξ * ψ0
          - familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p * w0) / ψ0 ^ 2 := by
    simp only [q0Dv, hψ0def, hw0def]
  rw [hgoal, abs_div, abs_of_pos hsq, div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right hnum hsq.le).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
private theorem q0DA_le {side : Side} {t ξ p MF Cq MU MT κ : ℝ}
    (hMF : 0 ≤ MF) (hCq : 0 ≤ Cq) (hκ : 0 < κ)
    (hφ : |q0Phi P φm φp side t| ≤ MF)
    (hqT : |q0T P φm φp side p ξ t| ≤ Cq * Real.exp (-κ * |ξ|))
    (hAu : |q0Au P φm φp side t ξ p| ≤ MU)
    (hAt : |coefPairT P side (q0W P φm φp side t ξ p, t)| ≤ MT) :
    |q0DA P φm φp side t ξ p| ≤ (MF + Cq) * MU + MT := by
  have hqTb : |q0T P φm φp side p ξ t| ≤ Cq := by
    refine hqT.trans ?_
    calc Cq * Real.exp (-κ * |ξ|) ≤ Cq * 1 :=
          mul_le_mul_of_nonneg_left (exp_le_one hκ.le ξ) hCq
      _ = Cq := by ring
  have hsum : |q0Phi P φm φp side t + q0T P φm φp side p ξ t| ≤ MF + Cq :=
    (abs_add_le _ _).trans (by linarith)
  have hstep : |(q0Phi P φm φp side t + q0T P φm φp side p ξ t)
      * q0Au P φm φp side t ξ p| ≤ (MF + Cq) * MU := by
    rw [abs_mul]
    exact mul_le_mul hsum hAu (abs_nonneg _) (by linarith)
  calc |q0DA P φm φp side t ξ p|
      = |(q0Phi P φm φp side t + q0T P φm φp side p ξ t)
          * q0Au P φm φp side t ξ p + coefPairT P side (q0W P φm φp side t ξ p, t)| := by
        simp only [q0DA]
    _ ≤ |(q0Phi P φm φp side t + q0T P φm φp side p ξ t)
          * q0Au P φm φp side t ξ p|
        + |coefPairT P side (q0W P φm φp side t ξ p, t)| := abs_add_le _ _
    _ ≤ (MF + Cq) * MU + MT := add_le_add hstep hAt
private theorem q0DAu_le {side : Side} {t ξ p MF Cq MUU MUT κ : ℝ}
    (hMF : 0 ≤ MF) (hCq : 0 ≤ Cq) (hκ : 0 < κ)
    (hφ : |q0Phi P φm φp side t| ≤ MF)
    (hqT : |q0T P φm φp side p ξ t| ≤ Cq * Real.exp (-κ * |ξ|))
    (hAuu : |coefPairUU P side (q0W P φm φp side t ξ p, t)| ≤ MUU)
    (hAut : |coefPairUT P side (q0W P φm φp side t ξ p, t)| ≤ MUT) :
    |q0DAu P φm φp side t ξ p| ≤ (MF + Cq) * MUU + MUT := by
  have hqTb : |q0T P φm φp side p ξ t| ≤ Cq := by
    refine hqT.trans ?_
    calc Cq * Real.exp (-κ * |ξ|) ≤ Cq * 1 :=
          mul_le_mul_of_nonneg_left (exp_le_one hκ.le ξ) hCq
      _ = Cq := by ring
  have hsum : |q0Phi P φm φp side t + q0T P φm φp side p ξ t| ≤ MF + Cq :=
    (abs_add_le _ _).trans (by linarith)
  have hstep : |(q0Phi P φm φp side t + q0T P φm φp side p ξ t)
      * coefPairUU P side (q0W P φm φp side t ξ p, t)| ≤ (MF + Cq) * MUU := by
    rw [abs_mul]
    exact mul_le_mul hsum hAuu (abs_nonneg _) (by linarith)
  calc |q0DAu P φm φp side t ξ p|
      = |(q0Phi P φm φp side t + q0T P φm φp side p ξ t)
          * coefPairUU P side (q0W P φm φp side t ξ p, t)
          + coefPairUT P side (q0W P φm φp side t ξ p, t)| := by
        simp only [q0DAu]
    _ ≤ |(q0Phi P φm φp side t + q0T P φm φp side p ξ t)
          * coefPairUU P side (q0W P φm φp side t ξ p, t)|
        + |coefPairUT P side (q0W P φm φp side t ξ p, t)| := abs_add_le _ _
    _ ≤ (MF + Cq) * MUU + MUT := add_le_add hstep hAut
private theorem jet2_le {dAu ψ Au wξ dA A v dv ξ MdAu Cψ MU Mw MdA MA Kv Cdv κ : ℝ}
    (hMdAu : 0 ≤ MdAu) (hCψ : 0 ≤ Cψ) (hMU : 0 ≤ MU) (hMw : 0 ≤ Mw)
    (hMdA : 0 ≤ MdA) (hMA : 0 ≤ MA) (hKv : 0 ≤ Kv) (hCdv : 0 ≤ Cdv) (hκ : 0 < κ)
    (hdAu : |dAu| ≤ MdAu) (hψ : |ψ| ≤ Cψ * Real.exp (-κ * |ξ|))
    (hAu : |Au| ≤ MU) (hwξ : |wξ| ≤ Mw * Real.exp (-κ * |ξ|))
    (hdA : |dA| ≤ MdA) (hA : |A| ≤ MA)
    (hv : |v| ≤ Kv * Real.exp (-κ * |ξ|)) (hdv : |dv| ≤ Cdv * Real.exp (-κ * |ξ|)) :
    |((dAu * ψ + Au * wξ) + (dA * A + A * dA)) * v + (Au * ψ + A * A) * dv|
      ≤ ((MdAu * Cψ + MU * Mw + (MdA * MA + MA * MdA)) * Kv
          + (MU * Cψ + MA * MA) * Cdv) * Real.exp (-κ * |ξ|) := by
  have hdAA : |dA * A| ≤ MdA * MA := by
    rw [abs_mul]
    exact mul_le_mul hdA hA (abs_nonneg _) hMdA
  have hAdA : |A * dA| ≤ MA * MdA := by
    rw [abs_mul]
    exact mul_le_mul hA hdA (abs_nonneg _) hMA
  have hAA : |A * A| ≤ MA * MA := by
    rw [abs_mul]
    exact mul_le_mul hA hA (abs_nonneg _) hMA
  have ht1 : |dAu * ψ * v| ≤ (MdAu * Cψ * Kv) * Real.exp (-κ * |ξ|) :=
    triple_le hMdAu hCψ hKv hκ hdAu hψ hv
  have ht2 : |Au * wξ * v| ≤ (MU * Mw * Kv) * Real.exp (-κ * |ξ|) :=
    triple_le hMU hMw hKv hκ hAu hwξ hv
  have ht3 : |dA * A * v| ≤ ((MdA * MA) * Kv) * Real.exp (-κ * |ξ|) :=
    mul_const_exp (mul_nonneg hMdA hMA) hdAA hv
  have ht4 : |A * dA * v| ≤ ((MA * MdA) * Kv) * Real.exp (-κ * |ξ|) :=
    mul_const_exp (mul_nonneg hMA hMdA) hAdA hv
  have ht5 : |Au * ψ * dv| ≤ (MU * Cψ * Cdv) * Real.exp (-κ * |ξ|) :=
    triple_le hMU hCψ hCdv hκ hAu hψ hdv
  have ht6 : |A * A * dv| ≤ ((MA * MA) * Cdv) * Real.exp (-κ * |ξ|) :=
    mul_const_exp (mul_nonneg hMA hMA) hAA hdv
  have hg1 := sum4_le ht1 ht2 ht3 ht4
  have hg2 := add_exp_exp ht5 ht6
  have hsplit : ((dAu * ψ + Au * wξ) + (dA * A + A * dA)) * v + (Au * ψ + A * A) * dv
      = (dAu * ψ * v + Au * wξ * v + dA * A * v + A * dA * v)
        + (Au * ψ * dv + A * A * dv) := by ring
  rw [hsplit]
  refine (add_exp_exp hg1 hg2).trans_eq ?_
  ring
private theorem familyP_le_div (i : SecondBarrierInputsSimple P φm φp p₀ E) {side : Side}
    {ξ t p Cψ d κ : ℝ} (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t)
    (hξ : ξ ∈ layerDomain side) (hd : 0 < d) (hCψ : 0 ≤ Cψ)
    (hψ : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
      ≤ Cψ * Real.exp (-κ * |ξ|))
    (hdψ : d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    |familyP (Q0cand P φm φp side) ξ t p| ≤ (Cψ / d) * Real.exp (-κ * |ξ|) := by
  have hψ0pos : 0 < familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p :=
    lt_of_lt_of_le hd hdψ
  rw [familyP_Q0cand_eq_div i side hlo hhi hξ, abs_div, abs_of_pos hψ0pos,
    div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right hψ hψ0pos.le).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hd hdψ
private theorem b1_slice (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {q q' r d Cq κq C0 κ0 Cψ κψ MA MU MUU MT MUT MF MP κ : ℝ}
    (hκ : 0 < κ) (hκq : κ ≤ κq) (hκ0 : κ ≤ κ0) (hκψ : κ ≤ κψ)
    (hd : 0 < d)
    (htube : ∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t)
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p)
    (hCq : 0 ≤ Cq) (hC0 : 0 ≤ C0) (hCψ : 0 ≤ Cψ)
    (hMA : 0 ≤ MA) (hMU : 0 ≤ MU) (hMUU : 0 ≤ MUU) (hMT : 0 ≤ MT) (hMUT : 0 ≤ MUT)
    (hMF : 0 ≤ MF) (hMP : 0 ≤ MP)
    (hbMA : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPair P side (u, t)| ≤ MA)
    (hbMU : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairU P side (u, t)| ≤ MU)
    (hbMUU : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairUU P side (u, t)| ≤ MUU)
    (hbMT : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairT P side (u, t)| ≤ MT)
    (hbMUT : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairUT P side (u, t)| ≤ MUT)
    (hbMF : ∀ (side : Side) (t : ℝ), |q0Phi P φm φp side t| ≤ MF)
    (hbMP : ∀ (side : Side) (k t : ℝ),
      outer φm φp side (P.x0 t) t + k ∈ Ioo P.stateLo P.stateHi →
      |deriv (fun s => psiTilde P φm φp side k s) t| ≤ MP * |k|)
    (hqT : ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side →
      |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
      |q0T P φm φp side p ξ t| ≤ Cq * Real.exp (-κq * |ξ|))
    (hQ0 : ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side →
      |p - p₀ t| < min (q / 2) (q' / 2) →
      |Q0cand P φm φp side ξ t p| ≤ C0 * Real.exp (-κ0 * |ξ|))
    (hψd : ∀ (side : Side) (t ξ p : ℝ), ξ ∈ layerDomain side →
      |p - p₀ t| < min (q / 2) (q' / 2) →
      |deriv (fun y => Q0cand P φm φp side y t p) ξ| ≤ Cψ * Real.exp (-κψ * |ξ|)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
      |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p|
        ≤ C * Real.exp (-κ * |ξ|) := by
  set Mw : ℝ := Cq * MA + MP * C0 with hMwdef
  have hMw : 0 ≤ Mw := by rw [hMwdef]; positivity
  set MdA : ℝ := (MF + Cq) * MU + MT with hMdAdef
  have hMdA : 0 ≤ MdA := by rw [hMdAdef]; positivity
  set MdAu : ℝ := (MF + Cq) * MUU + MUT with hMdAudef
  have hMdAu : 0 ≤ MdAu := by rw [hMdAudef]; positivity
  set Kv : ℝ := Cψ / d with hKvdef
  have hKv : 0 ≤ Kv := by rw [hKvdef]; positivity
  set Cdv : ℝ := (Mw * Cψ + Cψ * Mw) / d ^ 2 with hCdvdef
  have hCdv : 0 ≤ Cdv := by rw [hCdvdef]; positivity
  set Ms : ℝ := MdAu * Cψ + MU * Mw + (MdA * MA + MA * MdA) with hMsdef
  have hMs : 0 ≤ Ms := by rw [hMsdef]; positivity
  set Mn : ℝ := MU * Cψ + MA * MA with hMndef
  have hMn : 0 ≤ Mn := by rw [hMndef]; positivity
  set K1 : ℝ := MdA * Kv + MA * Cdv with hK1def
  have hK1 : 0 ≤ K1 := by rw [hK1def]; positivity
  set K2 : ℝ := Ms * Kv + Mn * Cdv with hK2def
  have hK2 : 0 ≤ K2 := by rw [hK2def]; positivity
  set Cfin : ℝ := max (max Cdv K1) K2 + 1 with hCfindef
  have hCfin : 0 < Cfin := by rw [hCfindef]; positivity
  have hCdv_le : Cdv ≤ Cfin := by
    rw [hCfindef]
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_add_of_nonneg_right zero_le_one)
  have hK1_le : K1 ≤ Cfin := by
    rw [hCfindef]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_add_of_nonneg_right zero_le_one)
  have hK2_le : K2 ≤ Cfin := by
    rw [hCfindef]
    exact le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨Cfin, hCfin, ?_⟩
  intro side a ha ξ t p hξ hp
  have hp1 : |p - p₀ t| < r := lt_of_lt_of_le hp (min_le_left _ _)
  have hp2 : |p - p₀ t| < min (q / 2) (q' / 2) := lt_of_lt_of_le hp (min_le_right _ _)
  have hlo : φm (P.x0 t) t < p := (htube t p hp1).1
  have hhi : p < φp (P.x0 t) t := (htube t p hp1).2
  have hamp : q0W P φm φp side t ξ p ∈ Ioo P.stateLo P.stateHi := Q0cand_amp_mem i hlo hhi hξ
  have hmem : q0W P φm φp side t ξ p ∈ Icc P.stateLo P.stateHi := Ioo_subset_Icc_self hamp
  have hAt : |q0At P φm φp side t ξ p| ≤ MA := hbMA side t _ hmem
  have hAu : |q0Au P φm φp side t ξ p| ≤ MU := by
    simpa only [q0Au] using hbMU side t (q0W P φm φp side t ξ p) hmem
  have hAuu : |coefPairUU P side (q0W P φm φp side t ξ p, t)| ≤ MUU :=
    hbMUU side t _ hmem
  have hAT : |coefPairT P side (q0W P φm φp side t ξ p, t)| ≤ MT := hbMT side t _ hmem
  have hAUT : |coefPairUT P side (q0W P φm φp side t ξ p, t)| ≤ MUT := hbMUT side t _ hmem
  have hφ : |q0Phi P φm φp side t| ≤ MF := hbMF side t
  have hqTκ : |q0T P φm φp side p ξ t| ≤ Cq * Real.exp (-κ * |ξ|) :=
    rescale hCq le_rfl hκq (hqT side t ξ p hξ hp)
  have hQ0κ : |Q0cand P φm φp side ξ t p| ≤ C0 * Real.exp (-κ * |ξ|) :=
    rescale hC0 le_rfl hκ0 (hQ0 side t ξ p hξ hp2)
  have hψb : |familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p|
      ≤ Cψ * Real.exp (-κ * |ξ|) := by
    rw [familyXi_Q0cand_eq_deriv i hlo hhi hξ]
    exact rescale hCψ le_rfl hκψ (hψd side t ξ p hξ hp2)
  have hψ0b : |familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p| ≤ Cψ := by
    have h0 : (0 : ℝ) ∈ layerDomain side := layerDomain_zero side
    have h := hψd side t 0 p h0 hp2
    have hb0 : |familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p|
        ≤ Cψ * Real.exp (-κ * |0|) := by
      rw [familyXi_Q0cand_eq_deriv i hlo hhi h0]
      exact rescale hCψ le_rfl hκψ h
    simpa using hb0
  have hdψ : d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p := hPhi side t p hp1
  have hvκ : |familyP (Q0cand P φm φp side) ξ t p| ≤ Kv * Real.exp (-κ * |ξ|) := by
    simpa only [hKvdef] using familyP_le_div i hlo hhi hξ hd hCψ hψb hdψ
  have hwξ : ∀ ξ' : ℝ, ξ' ∈ layerDomain side →
      |q0Wxi P φm φp side p t ξ'| ≤ Mw * Real.exp (-κ * |ξ'|) := by
    intro ξ' hξ'
    have hamp' : q0W P φm φp side t ξ' p ∈ Ioo P.stateLo P.stateHi :=
      Q0cand_amp_mem i hlo hhi hξ'
    have hR' : |q0R P φm φp side p ξ' t| ≤ (MP * C0) * Real.exp (-κ * |ξ'|) := by
      have h1 := q0R_abs_le i side (hbMP side) hamp'
      have h2 : MP * |Q0cand P φm φp side ξ' t p|
          ≤ MP * (C0 * Real.exp (-κ * |ξ'|)) :=
        mul_le_mul_of_nonneg_left (rescale hC0 le_rfl hκ0 (hQ0 side t ξ' p hξ' hp2)) hMP
      exact h1.trans (h2.trans_eq (by ring))
    have h := q0Wxi_le (p := p) (t := t) (ξ := ξ') hCq
      (hbMA side t _ (Ioo_subset_Icc_self hamp'))
      (rescale hCq le_rfl hκq (hqT side t ξ' p hξ' hp)) hR'
    simpa only [hMwdef] using h
  have hwξξ : |q0Wxi P φm φp side p t ξ| ≤ Mw * Real.exp (-κ * |ξ|) := hwξ ξ hξ
  have hwξ0 : |q0Wxi P φm φp side p t 0| ≤ Mw := by
    have h := hwξ 0 (layerDomain_zero side)
    simpa using h
  have hdv : |q0Dv P φm φp side p t ξ| ≤ Cdv * Real.exp (-κ * |ξ|) := by
    simpa only [hCdvdef] using
      q0Dv_le (p := p) (t := t) (ξ := ξ) hd hMw hCψ hwξξ hwξ0 hψb hψ0b hdψ
  have hdA : |q0DA P φm φp side t ξ p| ≤ MdA := by
    simpa only [hMdAdef] using
      q0DA_le (p := p) (ξ := ξ) hMF hCq hκ hφ hqTκ hAu hAT
  have hdAu : |q0DAu P φm φp side t ξ p| ≤ MdAu := by
    simpa only [hMdAudef] using
      q0DAu_le (p := p) (ξ := ξ) hMF hCq hκ hφ hqTκ hAuu hAUT
  interval_cases a
  · rw [familyJet_b1_zero_eq_deriv,
      (familyP_Q0cand_hasDerivAt_t' i side hlo hhi hξ).deriv]
    exact hdv.trans (mul_le_mul_of_nonneg_right hCdv_le (Real.exp_pos _).le)
  · rw [familyJet_b1_one_eq_deriv,
      (familyXi_familyP_hasDerivAt_t i side hlo hhi hξ).deriv]
    refine (lin_le (ξ := ξ) (κ := κ) hMdA hMA hdA hvκ hAt hdv).trans ?_
    rw [← hK1def]
    exact mul_le_mul_of_nonneg_right hK1_le (Real.exp_pos _).le
  · rw [familyJet_b1_two_eq_deriv,
      (familyXiXi_familyP_hasDerivAt_t i side hlo hhi hξ).deriv]
    refine (jet2_le (ξ := ξ) (κ := κ) hMdAu hCψ hMU hMw hMdA hMA hKv hCdv hκ
      hdAu hψb hAu hwξξ hdA hAt hvκ hdv).trans ?_
    have heq : ((MdAu * Cψ + MU * Mw + (MdA * MA + MA * MdA)) * Kv
        + (MU * Cψ + MA * MA) * Cdv) = K2 := by
      rw [hK2def, hMsdef, hMndef]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hK2_le (Real.exp_pos _).le
private theorem b1_deriv_witness (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {r : ℝ} (htube : ∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t) :
    ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < r →
      HasDerivAt
        (fun s => iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y s p)
          (layerDomain side) ξ)
        (familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p) t := by
  intro side a ha ξ t p hξ hp
  have hlo : φm (P.x0 t) t < p := (htube t p hp).1
  have hhi : p < φp (P.x0 t) t := (htube t p hp).2
  interval_cases a
  · have h := familyP_Q0cand_hasDerivAt_t' i side hlo hhi hξ
    rw [familyJet_b1_zero_eq_deriv, h.deriv]
    simpa only [iteratedDerivWithin_zero] using h
  · have h := familyXi_familyP_hasDerivAt_t i side hlo hhi hξ
    rw [familyJet_b1_one_eq_deriv, h.deriv]
    simpa only [familyXi, iteratedDerivWithin_one] using h
  · have h := familyXiXi_familyP_hasDerivAt_t i side hlo hhi hξ
    rw [familyJet_b1_two_eq_deriv, h.deriv]
    simpa only [familyXiXi, familyXi, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
      iteratedDerivWithin_one] using h
theorem exists_q0cand_tail_all (i : SecondBarrierInputsSimple P φm φp p₀ E) {q q' d r : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hgap : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (hd : 0 < d)
    (htube : ∀ t p, |p - p₀ t| < r → φm (P.x0 t) t < p ∧ p < φp (P.x0 t) t)
    (hPhi : ∀ side t p, |p - p₀ t| < r →
      d ≤ familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
        |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
        ∀ a b c : ℕ, a ≤ 2 → b + c ≤ 1 →
          |familyJet (layerDomain side) (q0cand P φm φp E side) a b c ξ t p|
            ≤ C * Real.exp (-κ * |ξ|) := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, h₁⟩ := exists_q0cand_tail_b0_c0 i hq hq' hgap hd htube hPhi
  obtain ⟨C₂, κ₂, hC₂, hκ₂, h₂⟩ := exists_q0cand_tail_c1 i hq hq' hgap hd htube hPhi
  obtain ⟨Cq, κq, hCq, hκq, htailT⟩ := exists_q0T_tail i hq hq' hgap hd htube hPhi
  obtain ⟨C0, κ0, hC00, hκ0, htail0⟩ := exists_Q0cand_tail i hq hq' hgap
  obtain ⟨Cψ, κψ, hCψ0, hκψ, htailψ⟩ := exists_Q0cand_deriv_tail i hq hq' hgap
  obtain ⟨Cv, κv, hCv0, hκv, htailv⟩ :=
    exists_familyP_Q0cand_tail i hq hq' hgap hd htube hPhi
  obtain ⟨MAm, hMAm0, hMAm⟩ := exists_coef_value_bound i .minus
  obtain ⟨MAp, hMAp0, hMAp⟩ := exists_coef_value_bound i .plus
  obtain ⟨MUm, hMUm0, hMUm⟩ := exists_coef_deriv_bound i .minus
  obtain ⟨MUp, hMUp0, hMUp⟩ := exists_coef_deriv_bound i .plus
  obtain ⟨MUUm, hMUUm0, hMUUm⟩ := exists_coef_deriv2_bound i .minus
  obtain ⟨MUUp, hMUUp0, hMUUp⟩ := exists_coef_deriv2_bound i .plus
  obtain ⟨MTm, hMTm0, hMTm⟩ := exists_coef_t_bound i .minus
  obtain ⟨MTp, hMTp0, hMTp⟩ := exists_coef_t_bound i .plus
  obtain ⟨MUTm, hMUTm0, hMUTm⟩ := exists_coef_ut_bound i .minus
  obtain ⟨MUTp, hMUTp0, hMUTp⟩ := exists_coef_ut_bound i .plus
  obtain ⟨MFm, hMFm0, hMFm⟩ := exists_outer_deriv_bound i .minus
  obtain ⟨MFp, hMFp0, hMFp⟩ := exists_outer_deriv_bound i .plus
  obtain ⟨MPm, hMPm0, hMPm⟩ := exists_psiTilde_t_bound i .minus
  obtain ⟨MPp, hMPp0, hMPp⟩ := exists_psiTilde_t_bound i .plus
  set MA : ℝ := max MAm MAp with hMAdef
  set MU : ℝ := max MUm MUp with hMUdef
  set MUU : ℝ := max MUUm MUUp with hMUUdef
  set MT : ℝ := max MTm MTp with hMTdef
  set MUT : ℝ := max MUTm MUTp with hMUTdef
  set MF : ℝ := max MFm MFp with hMFdef
  set MP : ℝ := max MPm MPp with hMPdef
  have hMA : 0 ≤ MA := le_trans hMAm0 (le_max_left _ _)
  have hMU : 0 ≤ MU := le_trans hMUm0 (le_max_left _ _)
  have hMUU : 0 ≤ MUU := le_trans hMUUm0 (le_max_left _ _)
  have hMT : 0 ≤ MT := le_trans hMTm0 (le_max_left _ _)
  have hMUT : 0 ≤ MUT := le_trans hMUTm0 (le_max_left _ _)
  have hMF : 0 ≤ MF := le_trans hMFm0 (le_max_left _ _)
  have hMP : 0 ≤ MP := le_trans hMPm0 (le_max_left _ _)
  have hbMA : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPair P side (u, t)| ≤ MA := by
    intro side t u hu
    cases side
    · exact (hMAm t u hu).trans (le_max_left _ _)
    · exact (hMAp t u hu).trans (le_max_right _ _)
  have hbMU : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairU P side (u, t)| ≤ MU := by
    intro side t u hu
    rw [coefPairU_eq_derivWithin i side hu (t := t)]
    cases side
    · exact (hMUm t u hu).trans (le_max_left _ _)
    · exact (hMUp t u hu).trans (le_max_right _ _)
  have hbMUU : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairUU P side (u, t)| ≤ MUU := by
    intro side t u hu
    rw [coefPairUU_eq_derivWithin i side hu (t := t)]
    cases side
    · exact (hMUUm t u hu).trans (le_max_left _ _)
    · exact (hMUUp t u hu).trans (le_max_right _ _)
  have hbMT : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairT P side (u, t)| ≤ MT := by
    intro side t u hu
    cases side
    · exact (hMTm t u hu).trans (le_max_left _ _)
    · exact (hMTp t u hu).trans (le_max_right _ _)
  have hbMUT : ∀ (side : Side) (t u : ℝ), u ∈ Icc P.stateLo P.stateHi →
      |coefPairUT P side (u, t)| ≤ MUT := by
    intro side t u hu
    cases side
    · exact (hMUTm t u hu).trans (le_max_left _ _)
    · exact (hMUTp t u hu).trans (le_max_right _ _)
  have hbMF : ∀ (side : Side) (t : ℝ), |q0Phi P φm φp side t| ≤ MF := by
    intro side t
    cases side
    · exact (hMFm t).trans (le_max_left _ _)
    · exact (hMFp t).trans (le_max_right _ _)
  have hbMP : ∀ (side : Side) (k t : ℝ),
      outer φm φp side (P.x0 t) t + k ∈ Ioo P.stateLo P.stateHi →
      |deriv (fun s => psiTilde P φm φp side k s) t| ≤ MP * |k| := by
    intro side k t hmem
    cases side
    · exact (hMPm k t hmem).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (hMPp k t hmem).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  set κ : ℝ := min (min κq κ0) (min κψ κv) with hκdef
  have hκpos : 0 < κ := by
    rw [hκdef]; exact lt_min (lt_min hκq hκ0) (lt_min hκψ hκv)
  have hκq' : κ ≤ κq := by
    rw [hκdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hκ0' : κ ≤ κ0 := by
    rw [hκdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hκψ' : κ ≤ κψ := by
    rw [hκdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hκv' : κ ≤ κv := by
    rw [hκdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨C₃, hC₃, h₃⟩ := b1_slice (i := i) (q := q) (q' := q') (r := r) (d := d)
    (Cq := Cq) (κq := κq) (C0 := C0) (κ0 := κ0) (Cψ := Cψ) (κψ := κψ)
    (MA := MA) (MU := MU) (MUU := MUU) (MT := MT) (MUT := MUT) (MF := MF) (MP := MP)
    (κ := κ) hκpos hκq' hκ0' hκψ' hd htube hPhi hCq.le hC00.le hCψ0.le hMA hMU hMUU hMT hMUT hMF hMP
    hbMA hbMU hbMUU hbMT hbMUT hbMF hbMP htailT htail0 htailψ
  set Cc : ℝ := max Cv C₃ with hCcdef
  have hCc : 0 < Cc := lt_of_lt_of_le hCv0 (le_max_left _ _)
  have hCv_le : Cv ≤ Cc := le_max_left _ _
  have hC3_le : C₃ ≤ Cc := le_max_right _ _
  have hvb : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
      |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 0 0 ξ t p|
        ≤ Cc * Real.exp (-κ * |ξ|) := by
    intro side a ha ξ t p hξ hp
    have hp1 : |p - p₀ t| < r := lt_of_lt_of_le hp (min_le_left _ _)
    have hp2 : |p - p₀ t| < min (q / 2) (q' / 2) := lt_of_lt_of_le hp (min_le_right _ _)
    exact rescale hCv0.le hCv_le hκv' (htailv side t ξ p hξ hp1 hp2 a ha)
  have hvtb : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
      |familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p|
        ≤ Cc * Real.exp (-κ * |ξ|) := by
    intro side a ha ξ t p hξ hp
    exact rescale hC₃.le hC3_le le_rfl (h₃ side a ha ξ t p hξ hp)
  have hvtd : ∀ (side : Side) (a : ℕ), a ≤ 2 → ∀ ξ t p : ℝ, ξ ∈ layerDomain side →
      |p - p₀ t| < min r (min (q / 2) (q' / 2)) →
      HasDerivAt
        (fun s => iteratedDerivWithin a (fun y => familyP (Q0cand P φm φp side) y s p)
          (layerDomain side) ξ)
        (familyJet (layerDomain side) (familyP (Q0cand P φm φp side)) a 1 0 ξ t p) t := by
    intro side a ha ξ t p hξ hp
    exact b1_deriv_witness i htube side a ha ξ t p hξ (lt_of_lt_of_le hp (min_le_left _ _))
  obtain ⟨Cf, hCf, hf⟩ := exists_q0cand_tail_b1_of_jets (i := i)
    (r := min r (min (q / 2) (q' / 2))) (C := Cc) (κ := κ) hvb hvtb hvtd
  set κs : ℝ := min κ₁ (min κ₂ κ) with hκsdef
  have hκspos : 0 < κs := by
    rw [hκsdef]; exact lt_min hκ₁ (lt_min hκ₂ hκpos)
  set Cs : ℝ := max C₁ (max C₂ Cf) + 1 with hCsdef
  have hCspos : 0 < Cs := by rw [hCsdef]; positivity
  have hCs1 : C₁ ≤ Cs := by
    rw [hCsdef]
    exact le_trans (le_max_left C₁ (max C₂ Cf)) (le_add_of_nonneg_right zero_le_one)
  have hCs2 : C₂ ≤ Cs := by
    rw [hCsdef]
    exact le_trans (le_trans (le_max_left C₂ Cf) (le_max_right C₁ (max C₂ Cf)))
      (le_add_of_nonneg_right zero_le_one)
  have hCsf : Cf ≤ Cs := by
    rw [hCsdef]
    exact le_trans (le_trans (le_max_right C₂ Cf) (le_max_right C₁ (max C₂ Cf)))
      (le_add_of_nonneg_right zero_le_one)
  have hκs1 : κs ≤ κ₁ := by rw [hκsdef]; exact min_le_left _ _
  have hκs2 : κs ≤ κ₂ := by
    rw [hκsdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hκsf : κs ≤ κ := by
    rw [hκsdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨Cs, κs, hCspos, hκspos, ?_⟩
  intro side ξ t p hξ hp a b c ha hbc
  rcases Nat.eq_zero_or_pos b with hb | hb
  · rcases Nat.eq_zero_or_pos c with hc | hc
    · rw [hb, hc]
      exact rescale hC₁.le hCs1 hκs1 (h₁ side t ξ p hξ hp a ha)
    · have hc1 : c = 1 := by omega
      rw [hb, hc1]
      exact rescale hC₂.le hCs2 hκs2 (h₂ side t ξ p hξ hp a ha)
  · have hb1 : b = 1 := by omega
    have hc0 : c = 0 := by omega
    rw [hb1, hc0]
    exact rescale hCf.le hCsf hκsf (hf side a ha ξ t p hξ hp)
end Rev128SecondOrderBarrier
