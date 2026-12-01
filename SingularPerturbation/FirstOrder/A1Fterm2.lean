import SingularPerturbation.FirstOrder.A1Path406

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1StateWindow
open DiplomPhysical.Pullback.A1Jet2
open DiplomPhysical.Pullback.A1Combined
namespace DiplomPhysical.Pullback.A1Fterm2
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem hasDerivWithinAt_mul_of_continuousWithinAt {F : ℝ → ℝ} {δ : ℝ}
    (hF : ContinuousWithinAt F (Icc (0:ℝ) δ) 0) :
    HasDerivWithinAt (fun s => s * F s) (F 0) (Icc (0:ℝ) δ) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hle : 𝓝[Icc (0:ℝ) δ \ {0}] (0:ℝ) ≤ 𝓝[Icc (0:ℝ) δ] (0:ℝ) :=
    nhdsWithin_mono _ Set.sdiff_subset
  refine Tendsto.congr' ?_ (hF.tendsto.mono_left hle)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsne : s ≠ 0 := hs.2
  show F s = _root_.slope (fun s => s * F s) 0 s
  show F s = (s - 0)⁻¹ • (s * F s - 0 * F 0)
  rw [zero_mul, sub_zero, sub_zero, smul_eq_mul]
  field_simp
theorem fm_path_continuousWithinAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ ContinuousWithinAt
      (fun s => P.fm (UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (P.x0 t + s * ξ) t s) (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hrange, hjet⟩ := window_jet_and_range (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨δ, hδ, hδE, ?_⟩
  have hstate : ContinuousWithinAt
      (fun s => UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (Icc (0 : ℝ) δ) 0 := hjet.continuousWithinAt
  have hspace : ContinuousWithinAt (fun s : ℝ => P.x0 t + s * ξ) (Icc (0 : ℝ) δ) 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
  have htime : ContinuousWithinAt (fun s : ℝ => s) (Icc (0 : ℝ) δ) 0 :=
    continuous_id.continuousWithinAt
  have hγ : ContinuousWithinAt
      (fun s => (((UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s),
        (P.x0 t + s * ξ, t)), s)) (Icc (0 : ℝ) δ) 0 :=
    (hstate.prodMk (hspace.prodMk continuousWithinAt_const)).prodMk htime
  have hpt : (((φm (P.x0 t) t + Qm ξ t), (P.x0 t, t)), 0)
      ∈ box P.stateLo P.stateHi E (leftClosed P.x0) :=
    ⟨⟨⟨(k1V0_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
          (E := E) i q t hξ).1.le,
        (k1V0_mem_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
          (E := E) i q t hξ).2.le⟩,
      ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩⟩, le_rfl, hE.le⟩
  have hγ0 : (((UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0),
      (P.x0 t + 0 * ξ, t)), 0)
      = (((φm (P.x0 t) t + Qm ξ t), (P.x0 t, t)), 0) := by
    rw [A1Loc.UintFun_zero_val (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q t ξ]
    simp
  have hcont' : ContinuousWithinAt (fun z : BoxPoint => P.fm z.1.1 z.1.2.1 z.1.2.2 z.2)
      (box P.stateLo P.stateHi E (leftClosed P.x0))
      (((φm (P.x0 t) t + Qm ξ t), (P.x0 t, t)), 0) :=
    i.hfm.continuousOn _ hpt
  have hcont : ContinuousWithinAt (fun z : BoxPoint => P.fm z.1.1 z.1.2.1 z.1.2.2 z.2)
      (box P.stateLo P.stateHi E (leftClosed P.x0))
      (((UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t 0),
        (P.x0 t + 0 * ξ, t)), 0) := by
    convert hcont' using 2
    exact congrArg Prod.fst hγ0
  have hmap : MapsTo (fun s => (((UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1
      P.x0 ξ t s), (P.x0 t + s * ξ, t)), s)) (Icc (0 : ℝ) δ)
      (box P.stateLo P.stateHi E (leftClosed P.x0)) := by
    intro s hs
    have hside := hrange s hs
    exact ⟨⟨hside.2, hside.1⟩, hs.1, hs.2.trans hδE⟩
  have hcomp := ContinuousWithinAt.comp (f := fun s => (((UintFun (ubarM P φm E)
      (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s), (P.x0 t + s * ξ, t)), s)) (x := (0 : ℝ))
    (g := fun z : BoxPoint => P.fm z.1.1 z.1.2.1 z.1.2.2 z.2)
    (t := box P.stateLo P.stateHi E (leftClosed P.x0)) hcont hγ hmap
  simpa [Function.comp_def] using hcomp
theorem sfm_path_hasDerivWithinAt_Icc (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ δ > 0, δ ≤ E ∧ HasDerivWithinAt
      (fun s => s * P.fm (UintFun (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (P.x0 t + s * ξ) t s)
      (P.fm (φm (P.x0 t) t + Qm ξ t) (P.x0 t) t 0) (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hF⟩ := fm_path_continuousWithinAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨δ, hδ, hδE, ?_⟩
  have := hasDerivWithinAt_mul_of_continuousWithinAt hF
  simpa only [A1Loc.UintFun_zero_val (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t ξ, zero_mul, add_zero] using this
end DiplomPhysical.Pullback.A1Fterm2
