import SingularPerturbation.FirstOrder.Rev15Periodic
import SingularPerturbation.FirstOrder.Rev15Un2OpenRight

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.RegularData
namespace DiplomPhysical.Pullback.Rev15
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem gLeft_value (P : EquationData) (φm : ℝ → ℝ → ℝ) (x c τ : ℝ) (h : x ≤ P.x0 τ) :
    gLeft P φm x c τ = φm x τ := by
  simp [gLeft, h]
theorem gRight_value (P : EquationData) (φp : ℝ → ℝ → ℝ) (x c τ : ℝ) (h : P.x0 τ ≤ x) :
    gRight P φp x c τ = φp x τ := by
  simp [gRight, h]
theorem gLeft_transport (i : Inputs P φm φp p₀ E) (x : ℝ) (c : ℝ) (hlo : -1 ≤ x)
    (k : ℤ) (t : ℝ) :
    gLeft P φm x c (t - k • P.T) = gLeft P φm x c t :=
  (gLeft_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i (x := x) (c := c)
    hlo).sub_zsmul_eq k
theorem gRight_transport (i : Inputs P φm φp p₀ E) (x : ℝ) (c : ℝ) (hhi : x ≤ 1)
    (k : ℤ) (t : ℝ) :
    gRight P φp x c (t - k • P.T) = gRight P φp x c t :=
  (gRight_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i (x := x) (c := c)
    hhi).sub_zsmul_eq k
theorem choose_k_left (i : Inputs P φm φp p₀ E) (t : ℝ) :
    ∃ k : ℤ, t - k • P.T ∈ Icc (0 : ℝ) P.T ∧ P.x0 (t - k • P.T) = P.x0 t := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico i.h.geometry.period_pos t 0
  exact ⟨k, ⟨hk.1, by simpa using hk.2.le⟩,
    (show Function.Periodic P.x0 P.T from i.h.geometry.interface_periodic).sub_zsmul_eq k⟩
theorem phi_value_transport_left (i : Inputs P φm φp p₀ E) {x : ℝ} (hlo : -1 ≤ x)
    {k : ℤ} {t : ℝ} (hx0 : P.x0 (t - k • P.T) = P.x0 t) (hx : x ≤ P.x0 t) :
    φm x (t - k • P.T) = φm x t := by
  have hside : x ≤ P.x0 (t - k • P.T) := by rw [hx0]; exact hx
  calc φm x (t - k • P.T) = gLeft P φm x 0 (t - k • P.T) := (gLeft_value P φm x 0 _ hside).symm
    _ = gLeft P φm x 0 t := gLeft_transport (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i x 0 hlo k t
    _ = φm x t := gLeft_value P φm x 0 t hx
theorem phi_value_transport_right (i : Inputs P φm φp p₀ E) {x : ℝ} (hhi : x ≤ 1)
    {k : ℤ} {t : ℝ} (hx0 : P.x0 (t - k • P.T) = P.x0 t) (hx : P.x0 t ≤ x) :
    φp x (t - k • P.T) = φp x t := by
  have hside : P.x0 (t - k • P.T) ≤ x := by rw [hx0]; exact hx
  calc φp x (t - k • P.T) = gRight P φp x 0 (t - k • P.T) := (gRight_value P φp x 0 _ hside).symm
    _ = gRight P φp x 0 t := gRight_transport (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i x 0 hhi k t
    _ = φp x t := gRight_value P φp x 0 t hx
theorem phi_variation_transport_left (i : Inputs P φm φp p₀ E) {x y : ℝ}
    (hlo : -1 ≤ x) (hlo' : -1 ≤ y) (t : ℝ) (hx : x ≤ P.x0 t) (hy : y ≤ P.x0 t) :
    ∃ t' ∈ Icc (0 : ℝ) P.T, P.x0 t' = P.x0 t ∧
      |φm x t - φm y t| = |φm x t' - φm y t'| := by
  obtain ⟨k, hk, hx0⟩ := choose_k_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  refine ⟨t - k • P.T, hk, hx0, ?_⟩
  rw [phi_value_transport_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hlo hx0 hx,
    phi_value_transport_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hlo' hx0 hy]
theorem phi_variation_transport_right (i : Inputs P φm φp p₀ E) {x y : ℝ}
    (hhi : x ≤ 1) (hhi' : y ≤ 1) (t : ℝ) (hx : P.x0 t ≤ x) (hy : P.x0 t ≤ y) :
    ∃ t' ∈ Icc (0 : ℝ) P.T, P.x0 t' = P.x0 t ∧
      |φp x t - φp y t| = |φp x t' - φp y t'| := by
  obtain ⟨k, hk, hx0⟩ := choose_k_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  refine ⟨t - k • P.T, hk, hx0, ?_⟩
  rw [phi_value_transport_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hhi hx0 hx,
    phi_value_transport_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i hhi' hx0 hy]
end DiplomPhysical.Pullback.Rev15
