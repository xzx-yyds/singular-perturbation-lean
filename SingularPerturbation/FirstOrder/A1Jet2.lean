import SingularPerturbation.FirstOrder.A1Jet

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1StateWindow
open DiplomPhysical.Pullback.A1Jet
namespace DiplomPhysical.Pullback.A1Jet2
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem UintFun_path_jet (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ HasDerivWithinAt
      (fun s => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (ξ * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t + Vm P E φm t
        + QlayM P φm φp Qm Qp E 1 ξ t)
      (Ioo (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hδmem⟩ := left_state_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  have hinner : HasDerivAt (fun s : ℝ => P.x0 t + s * ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ξ).const_add (P.x0 t)
  have hmaps : MapsTo (fun s : ℝ => P.x0 t + s * ξ) (Ioo (0:ℝ) δ) (Icc (-1) (P.x0 t)) := by
    intro s hs
    exact (hδmem s ⟨hs.1.le, hs.2.le⟩).1
  have hφ : HasDerivWithinAt (fun s => φm (P.x0 t + s * ξ) t)
      (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t * ξ) (Ioo (0:ℝ) δ) 0 := by
    have houter : HasDerivWithinAt (fun x => φm x t)
        (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t) (Icc (-1) (P.x0 t)) (P.x0 t + 0 * ξ) := by
      simpa using left_interface_slope (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
    have := HasDerivWithinAt.comp (0 : ℝ) houter
      (hinner.hasDerivWithinAt (s := Ioo (0:ℝ) δ)) hmaps
    simpa [Function.comp_def] using this
  have hg : Tendsto (fun s : ℝ => regM P φm E (P.x0 t + s * ξ) t
      + QlayM P φm φp Qm Qp E 1 ξ t) (𝓝[>] (0 : ℝ))
      (𝓝 (Vm P E φm t + QlayM P φm φp Qm Qp E 1 ξ t)) :=
    (regM_path_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ).add
      tendsto_const_nhds
  have hprod := hasDerivWithinAt_mul_of_tendsto (g0 := Vm P E φm t + QlayM P φm φp Qm Qp E 1 ξ t)
    (δ := δ) hg
  have hconst : HasDerivWithinAt (fun s : ℝ => Qm ξ t) 0 (Ioo (0:ℝ) δ) 0 :=
    hasDerivWithinAt_const (s := Ioo (0:ℝ) δ) (x := 0) (c := Qm ξ t)
  have hsum := (hφ.add hconst).add hprod
  change HasDerivWithinAt
    (fun s => (φm (P.x0 t + s * ξ) t + Qm ξ t)
      + s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t))
    ((slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t * ξ + 0)
      + (Vm P E φm t + QlayM P φm φp Qm Qp E 1 ξ t)) (Ioo (0 : ℝ) δ) 0 at hsum
  have hderiv : (slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t * ξ + 0)
      + (Vm P E φm t + QlayM P φm φp Qm Qp E 1 ξ t)
      = ξ * slope P.Am P.fm (φm (P.x0 t) t) (P.x0 t) t + Vm P E φm t
        + QlayM P φm φp Qm Qp E 1 ξ t := by ring
  rw [hderiv] at hsum
  have hexp : (fun s => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
      = fun s => (φm (P.x0 t + s * ξ) t + Qm ξ t)
        + s * (regM P φm E (P.x0 t + s * ξ) t + QlayM P φm φp Qm Qp E 1 ξ t) := by
    funext s
    exact UintFun_actual_expand (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) (ξ := ξ) i q t s
  rw [← hexp] at hsum
  exact ⟨δ, hδ, hδE, hsum⟩
end DiplomPhysical.Pullback.A1Jet2
