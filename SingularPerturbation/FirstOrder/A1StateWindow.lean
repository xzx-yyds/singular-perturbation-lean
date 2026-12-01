import SingularPerturbation.FirstOrder.A1Loc
import SingularPerturbation.FirstOrder.A1P1

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR64
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
namespace DiplomPhysical.Pullback.A1StateWindow
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem exists_pos_forall_mem_Ioo {p : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), p s) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, p s := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε, hε, fun s hs => hball ?_ hs.1⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]
theorem UintFun_actual_expand (_i : Inputs P φm φp p₀ E) (_q : Fixed P φm φp p₀ Qm Qp)
    (t s : ℝ) :
    UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
      = φm (P.x0 t + s * ξ) t + Qm ξ t
        + s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t) := by
  rw [A1P1.UintFun_one_expand]
  simp only [ubarM, QlayM]
theorem left_state_mem_open (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ ∀ s ∈ Ioo (0 : ℝ) δ,
      (P.x0 t + s * ξ, t) ∈ leftClosed P.x0 ∧
      UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        ∈ Icc P.stateLo P.stateHi := by
  obtain ⟨hlo, hhi⟩ := k1V0_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  set k0 : ℝ := φm (P.x0 t) t + Qm ξ t with hk0
  set d : ℝ := min (k0 - P.stateLo) (P.stateHi - k0) with hd
  have hdpos : 0 < d := lt_min (by linarith) (by linarith)
  have hdk : d ≤ k0 - P.stateLo := by rw [hd]; exact min_le_left _ _
  have hdk' : d ≤ P.stateHi - k0 := by rw [hd]; exact min_le_right _ _

  have hphi := phiM_path_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ
  have hphi_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      φm (P.x0 t) t - d / 4 ≤ φm (P.x0 t + s * ξ) t ∧
      φm (P.x0 t + s * ξ) t ≤ φm (P.x0 t) t + d / 4 := by
    have hu : ∀ᶠ s in 𝓝[>] (0 : ℝ), φm (P.x0 t + s * ξ) t ≤ φm (P.x0 t) t + d / 4 :=
      hphi.eventually (eventually_le_nhds (by linarith))
    have hl : ∀ᶠ s in 𝓝[>] (0 : ℝ), φm (P.x0 t) t - d / 4 ≤ φm (P.x0 t + s * ξ) t := by
      have h2 : Tendsto (fun s => -φm (P.x0 t + s * ξ) t) (𝓝[>] (0:ℝ)) (𝓝 (-φm (P.x0 t) t)) :=
        hphi.neg
      have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), -φm (P.x0 t + s * ξ) t ≤ -(φm (P.x0 t) t - d / 4) :=
        h2.eventually (eventually_le_nhds (by linarith))
      filter_upwards [h3] with s hs
      linarith
    exact hl.and hu
  obtain ⟨δφ, hδφ, hδφ'⟩ := exists_pos_forall_mem_Ioo hphi_ev

  have hreg := regM_path_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ
  have hreg_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |regM P φm E (P.x0 t + s * ξ) t| ≤ |Vm P E φm t| + 1 := by
    have hu : ∀ᶠ s in 𝓝[>] (0 : ℝ), regM P φm E (P.x0 t + s * ξ) t ≤ |Vm P E φm t| + 1 :=
      hreg.eventually (eventually_le_nhds (by linarith [le_abs_self (Vm P E φm t)]))
    have hl : ∀ᶠ s in 𝓝[>] (0 : ℝ), -( |Vm P E φm t| + 1) ≤ regM P φm E (P.x0 t + s * ξ) t := by
      have h2 : Tendsto (fun s => -regM P φm E (P.x0 t + s * ξ) t) (𝓝[>] (0:ℝ))
          (𝓝 (-(Vm P E φm t))) := hreg.neg
      have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          -regM P φm E (P.x0 t + s * ξ) t ≤ |Vm P E φm t| + 1 :=
        h2.eventually (eventually_le_nhds (by linarith [neg_abs_le (Vm P E φm t)]))
      filter_upwards [h3] with s hs
      linarith
    filter_upwards [hu, hl] with s a b
    rw [abs_le]
    exact ⟨b, a⟩
  obtain ⟨δr, hδr, hδr'⟩ := exists_pos_forall_mem_Ioo hreg_ev

  obtain ⟨δ0, hδ0, hδ0E, hδ0le⟩ := left_side_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) i hE t hξ

  set C : ℝ := |Vm P E φm t| + 1 + |QlayM P φm φp Qm Qp E 1 ξ t| + 1 with hC
  have hCpos : 0 < C := by positivity
  set δs : ℝ := d / (4 * C) with hδs
  have hδspos : 0 < δs := by rw [hδs]; positivity

  set M : ℝ := min (min (min δ0 E) δφ) (min δr δs) with hM
  have hMpos : 0 < M := lt_min (lt_min (lt_min hδ0 hE) hδφ) (lt_min hδr hδspos)
  have hMleE : M ≤ E := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hMleδ0 : M ≤ δ0 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hMleφ : M ≤ δφ := (min_le_left _ _).trans (min_le_right _ _)
  have hMler : M ≤ δr := (min_le_right _ _).trans (min_le_left _ _)
  have hMles : M ≤ δs := (min_le_right _ _).trans (min_le_right _ _)

  refine ⟨M, hMpos, hMleE, fun s hs => ⟨?_, ?_⟩⟩
  · exact hδ0le s ⟨hs.1.le, le_of_lt (lt_of_lt_of_le hs.2 hMleδ0)⟩
  · have hφb := hδφ' s ⟨hs.1, lt_of_lt_of_le hs.2 hMleφ⟩
    have hrb := hδr' s ⟨hs.1, lt_of_lt_of_le hs.2 hMler⟩
    have hss : s ≤ δs := le_of_lt (lt_of_lt_of_le hs.2 hMles)
    have hkey : |s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t)| ≤ d / 4 := by
      have h1 : |regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t| ≤ C := by
        have h2 := abs_add_le (regM P φm E (P.x0 t + s * ξ) t) (QlayM P φm φp Qm Qp E 1 ξ t)
        rw [hC] at *
        linarith
      calc |s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t)|
          = s * |regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t| := by
            rw [abs_mul, abs_of_nonneg hs.1.le]
        _ ≤ s * C := mul_le_mul_of_nonneg_left h1 hs.1.le
        _ ≤ δs * C := mul_le_mul_of_nonneg_right hss hCpos.le
        _ = d / 4 := by rw [hδs]; field_simp
    have hab := abs_le.mp hkey
    rw [UintFun_actual_expand (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) (ξ := ξ) i q t s]
    constructor
    · nlinarith [hφb.1, hab.1, hdk]
    · nlinarith [hφb.2, hab.2, hdk']
theorem left_state_mem (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E)
    (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ ∀ s ∈ Icc (0 : ℝ) δ,
      (P.x0 t + s * ξ, t) ∈ leftClosed P.x0 ∧
      UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s
        ∈ Icc P.stateLo P.stateHi := by
  obtain ⟨δ, hδ, hδE, hδprop⟩ := left_state_mem_open (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  obtain ⟨hlo, hhi⟩ := k1V0_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  have hhalf : 0 < δ / 2 := by linarith
  refine ⟨δ / 2, hhalf, by linarith, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    refine ⟨?_, ?_⟩
    · have hx0 : P.x0 t + 0 * ξ = P.x0 t := by ring
      rw [hx0]
      exact ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
    · rw [A1Loc.UintFun_zero_val (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t ξ]
      exact ⟨hlo.le, hhi.le⟩
  · exact hδprop s ⟨hpos, by linarith [hs.2]⟩
end DiplomPhysical.Pullback.A1StateWindow
