import SingularPerturbation.FirstOrder.R40AbsDerivBound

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
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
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
open DiplomPhysical.Pullback.ProtoR40
namespace DiplomPhysical.Pullback.ProtoR41
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem abs_sub_sub_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  have key : a - b - c = a + -b + -c := by ring
  rw [key]
  have h1 : |a + -b + -c| ≤ |a + -b| + |-c| := abs_add_le _ _
  have h2 : |a + -b| ≤ |a| + |-b| := abs_add_le _ _
  have h3 : |-b| = |b| := abs_neg b
  have h4 : |-c| = |c| := abs_neg c
  linarith
theorem scalar_diff_bound {A₁ A₂ f₁ f₂ p q K LA Lf Amax : ℝ}
    (hA : |A₂ - A₁| ≤ LA * |K|) (hAb : |A₂| ≤ Amax) (hf : |f₂ - f₁| ≤ Lf * |K|) :
    |-(A₂ - A₁) * p - A₂ * q - (f₂ - f₁)| ≤ (LA * |p| + Lf) * |K| + Amax * |q| := by
  have h1 : |-(A₂ - A₁) * p| ≤ LA * |K| * |p| := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right hA (abs_nonneg p)
  have h2 : |A₂ * q| ≤ Amax * |q| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hAb (abs_nonneg q)
  have h3 : |f₂ - f₁| ≤ Lf * |K| := hf
  calc
    |-(A₂ - A₁) * p - A₂ * q - (f₂ - f₁)|
        ≤ |-(A₂ - A₁) * p| + |A₂ * q| + |f₂ - f₁| := abs_sub_sub_le _ _ _
    _ ≤ LA * |K| * |p| + Amax * |q| + Lf * |K| := by linarith
    _ = (LA * |p| + Lf) * |K| + Amax * |q| := by ring
theorem seg_lipschitz_values {A f : ℝ → ℝ} {lo hi LA Lf Amax u K : ℝ}
    (hseg : uIcc u (u + K) ⊆ Icc lo hi)
    (hA : ∀ a b : ℝ, a ∈ Icc lo hi → b ∈ Icc lo hi → |A b - A a| ≤ LA * |b - a|)
    (hf : ∀ a b : ℝ, a ∈ Icc lo hi → b ∈ Icc lo hi → |f b - f a| ≤ Lf * |b - a|)
    (hAmax : ∀ a : ℝ, a ∈ Icc lo hi → |A a| ≤ Amax) :
    |A (u + K) - A u| ≤ LA * |K| ∧ |A (u + K)| ≤ Amax ∧ |f (u + K) - f u| ≤ Lf * |K| := by
  have hu : u ∈ Icc lo hi := hseg left_mem_uIcc
  have hv : u + K ∈ Icc lo hi := hseg right_mem_uIcc
  refine ⟨?_, hAmax _ hv, ?_⟩
  · simpa using hA u (u + K) hu hv
  · simpa using hf u (u + K) hu hv
theorem scalar_diff_compose {p K q LA Lf Amax C_U B C_K ε : ℝ}
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hLA : 0 ≤ LA) (hLf : 0 ≤ Lf) (hAm : 0 ≤ Amax)
    (_hB : 0 ≤ B) (_hCK : 0 ≤ C_K)
    (hU : ε * |p| ≤ C_U) (hK : |K| ≤ B * ε ^ 2) (hq : |q| ≤ C_K * ε) :
    (LA * |p| + Lf) * |K| + Amax * |q| ≤ (LA * C_U * B + Lf * B + Amax * C_K) * ε := by
  have hCU : 0 ≤ C_U := (by positivity : (0:ℝ) ≤ ε * |p|).trans hU
  have habsp : |p| ≤ C_U / ε := by
    rw [le_div_iff₀ hε]
    linarith [hU]
  have hK2 : |K| ≤ B * ε * ε := by
    calc |K| ≤ B * ε ^ 2 := hK
      _ = B * ε * ε := by ring
  have hAK : (LA * |p|) * |K| ≤ LA * (C_U / ε) * (B * ε * ε) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left habsp hLA) hK2 (abs_nonneg _) ?_
    exact mul_nonneg hLA (div_nonneg hCU hε.le)
  have hAK' : (LA * |p|) * |K| ≤ LA * C_U * B * ε := by
    refine hAK.trans (le_of_eq ?_)
    field_simp
  have hBK : Lf * |K| ≤ Lf * (B * ε * ε) := mul_le_mul_of_nonneg_left hK2 hLf
  have hBK' : Lf * |K| ≤ Lf * B * ε := by
    have hLB : 0 ≤ Lf * B * ε := by positivity
    calc Lf * |K| ≤ Lf * (B * ε * ε) := hBK
      _ = (Lf * B * ε) * ε := by ring
      _ ≤ (Lf * B * ε) * 1 := mul_le_mul_of_nonneg_left h1 hLB
      _ = Lf * B * ε := by ring
  have hCq : Amax * |q| ≤ Amax * C_K * ε := by
    refine (mul_le_mul_of_nonneg_left hq hAm).trans (le_of_eq ?_)
    ring
  calc (LA * |p| + Lf) * |K| + Amax * |q|
      = (LA * |p|) * |K| + Lf * |K| + Amax * |q| := by ring
    _ ≤ LA * C_U * B * ε + Lf * B * ε + Amax * C_K * ε := by linarith [hAK', hBK', hCq]
    _ = (LA * C_U * B + Lf * B + Amax * C_K) * ε := by ring
theorem Un2_add_corr (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E ε x t : ℝ) :
    Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
      + corrTerm P φm φp Qm Qp E ε x t
      = Un2corr P φm φp Qm Qp E ε x t := rfl
set_option maxHeartbeats 8000000 in
theorem diff_term_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t))
    {A f : ℝ → ℝ} {LA Lf Amax : ℝ}
    (hseg : uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + corrTerm P φm φp Qm Qp E ε x t) ⊆ Icc P.stateLo P.stateHi)
    (hlipA : ∀ a b : ℝ, a ∈ Icc P.stateLo P.stateHi → b ∈ Icc P.stateLo P.stateHi →
      |A b - A a| ≤ LA * |b - a|)
    (hlipf : ∀ a b : ℝ, a ∈ Icc P.stateLo P.stateHi → b ∈ Icc P.stateLo P.stateHi →
      |f b - f a| ≤ Lf * |b - a|)
    (hAmax : ∀ a : ℝ, a ∈ Icc P.stateLo P.stateHi → |A a| ≤ Amax) :
    |-(A (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t)
        - A (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t))
        * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
      - A (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t)
        * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
      - (f (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t)
        - f (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t))|
    ≤ (LA * |deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x| + Lf)
        * |corrTerm P φm φp Qm Qp E ε x t|
      + Amax * |deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x| := by
  have hU := (Un2_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx).deriv
  have hK := (corrTerm_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.2).deriv
  have hv := seg_lipschitz_values (A := A) (f := f) (lo := P.stateLo) (hi := P.stateHi)
    (u := Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
    (K := corrTerm P φm φp Qm Qp E ε x t) hseg hlipA hlipf hAmax
  rw [hU, hK]
  exact scalar_diff_bound hv.1 hv.2.1 hv.2.2
set_option maxHeartbeats 8000000 in
theorem diff_term_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1)
    {A f : ℝ → ℝ} {LA Lf Amax : ℝ}
    (hseg : uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + corrTerm P φm φp Qm Qp E ε x t) ⊆ Icc P.stateLo P.stateHi)
    (hlipA : ∀ a b : ℝ, a ∈ Icc P.stateLo P.stateHi → b ∈ Icc P.stateLo P.stateHi →
      |A b - A a| ≤ LA * |b - a|)
    (hlipf : ∀ a b : ℝ, a ∈ Icc P.stateLo P.stateHi → b ∈ Icc P.stateLo P.stateHi →
      |f b - f a| ≤ Lf * |b - a|)
    (hAmax : ∀ a : ℝ, a ∈ Icc P.stateLo P.stateHi → |A a| ≤ Amax) :
    |-(A (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t)
        - A (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t))
        * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
      - A (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t)
        * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
      - (f (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t)
        - f (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t))|
    ≤ (LA * |deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x| + Lf)
        * |corrTerm P φm φp Qm Qp E ε x t|
      + Amax * |deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x| := by
  have hU := (Un2_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx).deriv
  have hK := (corrTerm_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.1).deriv
  have hv := seg_lipschitz_values (A := A) (f := f) (lo := P.stateLo) (hi := P.stateHi)
    (u := Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
    (K := corrTerm P φm φp Qm Qp E ε x t) hseg hlipA hlipf hAmax
  rw [hU, hK]
  exact scalar_diff_bound hv.1 hv.2.1 hv.2.2
end DiplomPhysical.Pullback.ProtoR41
