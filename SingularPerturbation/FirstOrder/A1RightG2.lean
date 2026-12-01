import SingularPerturbation.FirstOrder.A1RightTime

open Set Filter
open Diplom
open scoped Topology ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.LayerSourceCurve
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.A1Loc
open DiplomPhysical.Pullback.A1P1
open DiplomPhysical.Pullback.A1Jet
open DiplomPhysical.Pullback.A1Jet2
open DiplomPhysical.Pullback.A1Combined
open DiplomPhysical.Pullback.A1Fterm2
open DiplomPhysical.Pullback.A1RightBase
open DiplomPhysical.Pullback.A1RightSlope
open DiplomPhysical.Pullback.A1RightUxi
open DiplomPhysical.Pullback.A1RightUxixi
open DiplomPhysical.Pullback.A1RightTime
open DiplomPhysical.Pullback.A1UxiLimit
open DiplomPhysical.Pullback.A1UxixiLimit
open ParameterDerivativeContract
namespace DiplomPhysical.Pullback.A1RightG2
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem UintFun_path_jet_right (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧ HasDerivWithinAt
      (fun s => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (ξ * slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t + Vp P E φp t
        + QlayP P φm φp Qm Qp E 1 ξ t) (Ioo (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hrange⟩ := right_state_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨δ, hδ, hδE, ?_⟩
  have hinner : HasDerivAt (fun z : ℝ => P.x0 t + z * ξ) ξ 0 := by
    simpa only [mul_comm] using path_hasDerivAt P t ξ 0
  have hmaps : MapsTo (fun s : ℝ => P.x0 t + s * ξ) (Ioo (0 : ℝ) δ) (Icc (P.x0 t) 1) :=
    fun s hs => (hrange s ⟨hs.1.le, hs.2.le⟩).1
  have hφ : HasDerivWithinAt (fun s => φp (P.x0 t + s * ξ) t)
      (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t * ξ) (Ioo (0 : ℝ) δ) 0 := by
    have houter : HasDerivWithinAt (fun x => φp x t)
        (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t) (Icc (P.x0 t) 1) (P.x0 t + 0 * ξ) := by
      simpa using right_trace_slope (P := P) (φm := φm) (φp := φp) i.h
        (sliceC1_of_data i.hE.le (i.hAp.of_le (by norm_num)))
        (sliceC1_of_data i.hE.le (i.hfp.of_le (by norm_num))) t
    exact HasDerivWithinAt.comp (0 : ℝ) houter
      (hinner.hasDerivWithinAt (s := Ioo (0 : ℝ) δ)) hmaps
  have hg : Tendsto (fun s => regP P φp E (P.x0 t + s * ξ) t
      + QlayP P φm φp Qm Qp E 1 ξ t) (𝓝[>] (0 : ℝ))
      (𝓝 (Vp P E φp t + QlayP P φm φp Qm Qp E 1 ξ t)) :=
    (regP_path_tendsto (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t hξ).add
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => QlayP P φm φp Qm Qp E 1 ξ t)
        (𝓝[>] (0 : ℝ)) (𝓝 (QlayP P φm φp Qm Qp E 1 ξ t)))
  have hprod := A1Jet.hasDerivWithinAt_mul_of_tendsto
    (g0 := Vp P E φp t + QlayP P φm φp Qm Qp E 1 ξ t) (δ := δ) hg
  have hconst : HasDerivWithinAt (fun z : ℝ => Qp ξ t) 0 (Ioo (0 : ℝ) δ) 0 :=
    hasDerivWithinAt_const 0 _ (Qp ξ t)
  have hsum := (hφ.add hconst).add hprod
  change HasDerivWithinAt
    (fun s => (φp (P.x0 t + s * ξ) t + Qp ξ t)
      + s * (regP P φp E (P.x0 t + s * ξ) t + QlayP P φm φp Qm Qp E 1 ξ t))
    ((slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t * ξ + 0)
      + (Vp P E φp t + QlayP P φm φp Qm Qp E 1 ξ t)) (Ioo (0 : ℝ) δ) 0 at hsum
  have hderiv : (slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t * ξ + 0)
      + (Vp P E φp t + QlayP P φm φp Qm Qp E 1 ξ t)
      = ξ * slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t + Vp P E φp t
        + QlayP P φm φp Qm Qp E 1 ξ t := by ring
  rw [hderiv] at hsum
  have hexp : (fun s => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
      = fun s => (φp (P.x0 t + s * ξ) t + Qp ξ t)
        + s * (regP P φp E (P.x0 t + s * ξ) t + QlayP P φm φp Qm Qp E 1 ξ t) := by
    funext s
    exact UintFun_actual_expand_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (E := E) i q t s
  rw [← hexp] at hsum
  exact hsum
theorem window_jet_and_range_right (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧
      (∀ s ∈ Icc (0 : ℝ) δ, (P.x0 t + s * ξ, t) ∈ rightClosed P.x0 ∧
        UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s
          ∈ Icc P.stateLo P.stateHi) ∧
      HasDerivWithinAt
        (fun s => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (ξ * slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t + Vp P E φp t
          + QlayP P φm φp Qm Qp E 1 ξ t) (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δj, hδj, hδjE, hjet⟩ := UintFun_path_jet_right (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  obtain ⟨δr, hδr, hδrE, hrange⟩ := right_state_mem (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨min (δj / 2) δr, lt_min (by linarith) hδr, (min_le_right _ _).trans hδrE,
    fun s hs => hrange s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩, ?_⟩
  have hδlt : min (δj / 2) δr < δj :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hjet ⊢
  refine hjet.mono_left ?_
  rw [nhdsWithin_le_iff]
  refine mem_of_superset self_mem_nhdsWithin ?_
  intro x hx
  refine ⟨?_, hx.2⟩
  show (0:ℝ) < x ∧ x < δj
  exact ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hx.2), lt_of_le_of_lt hx.1.2 hδlt⟩
theorem Ap_path_hasDerivWithinAt' (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧
      HasDerivWithinAt
        (fun z => P.Ap (UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t z)
            (P.x0 t + z * ξ) t z)
        (derivWithin (fun u => P.Ap u (P.x0 t) t 0) (Icc P.stateLo P.stateHi)
            (φp (P.x0 t) t + Qp ξ t)
          * (ξ * slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t + Vp P E φp t
              + QlayP P φm φp Qm Qp E 1 ξ t)
          + derivWithin (fun z => P.Ap (φp (P.x0 t) t + Qp ξ t) z t 0)
              (Icc (P.x0 t) 1) (P.x0 t) * ξ
          + derivWithin (fun e => P.Ap (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t e) (Icc 0 E) 0)
        (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hrange, hjet⟩ := window_jet_and_range_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨δ, hδ, hδE, ?_⟩
  have hA : ContDiffOn ℝ 1 (fun q : Point × ℝ => P.Ap q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((Icc P.stateLo P.stateHi ×ˢ rightClosed P.x0) ×ˢ Icc 0 E) :=
    i.hAp.of_le (by norm_num)
  have hl : P.stateLo < P.stateHi := state_interval_nondegenerate i.h
  have hx : P.x0 t ∈ Icc (P.x0 t) 1 := ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
  have hs : UniqueDiffWithinAt ℝ (Icc (P.x0 t) 1) (P.x0 t) :=
    uniqueDiffOn_Icc (i.h.geometry.interface_inside t).2 (P.x0 t) hx
  have hS : ∀ z ∈ Icc (P.x0 t) 1, (z, t) ∈ rightClosed P.x0 := fun z hz => ⟨hz.1, hz.2⟩
  have ha : MapsTo (fun z => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t z)
      (Icc (0 : ℝ) δ) (Icc P.stateLo P.stateHi) := fun z hz => (hrange z hz).2
  have hpath : ∀ z ∈ Icc (0 : ℝ) δ, P.x0 t + z * ξ ∈ Icc (P.x0 t) 1 :=
    fun z hz => (hrange z hz).1
  have h := sampled_derivative (A := P.Ap) hA hl hδ hδE hx hs hS ha hpath hjet
  simpa only [UintFun_zero_val_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (E := E) i q t ξ] using h
theorem fp_path_continuousWithinAt (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧ ContinuousWithinAt
      (fun s => P.fp (UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (P.x0 t + s * ξ) t s) (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hrange, hjet⟩ := window_jet_and_range_right (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨δ, hδ, hδE, ?_⟩
  have hstate : ContinuousWithinAt
      (fun s => UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
      (Icc (0 : ℝ) δ) 0 := hjet.continuousWithinAt
  have hspace : ContinuousWithinAt (fun s : ℝ => P.x0 t + s * ξ) (Icc (0 : ℝ) δ) 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
  have htime : ContinuousWithinAt (fun s : ℝ => s) (Icc (0 : ℝ) δ) 0 :=
    continuous_id.continuousWithinAt
  have hγ : ContinuousWithinAt
      (fun s => (((UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s),
        (P.x0 t + s * ξ, t)), s)) (Icc (0 : ℝ) δ) 0 :=
    (hstate.prodMk (hspace.prodMk continuousWithinAt_const)).prodMk htime
  have hpt : (((φp (P.x0 t) t + Qp ξ t), (P.x0 t, t)), 0)
      ∈ box P.stateLo P.stateHi E (rightClosed P.x0) :=
    ⟨⟨⟨(k1V0_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
          (E := E) i q t hξ).1.le,
        (k1V0_mem_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
          (E := E) i q t hξ).2.le⟩,
      ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩⟩, le_rfl, hE.le⟩
  have hγ0 : (((UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0),
      (P.x0 t + 0 * ξ, t)), 0)
      = (((φp (P.x0 t) t + Qp ξ t), (P.x0 t, t)), 0) := by
    rw [UintFun_zero_val_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
      (E := E) i q t ξ]
    simp
  have hcont' : ContinuousWithinAt (fun z : BoxPoint => P.fp z.1.1 z.1.2.1 z.1.2.2 z.2)
      (box P.stateLo P.stateHi E (rightClosed P.x0))
      (((φp (P.x0 t) t + Qp ξ t), (P.x0 t, t)), 0) :=
    i.hfp.continuousOn _ hpt
  have hcont : ContinuousWithinAt (fun z : BoxPoint => P.fp z.1.1 z.1.2.1 z.1.2.2 z.2)
      (box P.stateLo P.stateHi E (rightClosed P.x0))
      (((UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t 0),
        (P.x0 t + 0 * ξ, t)), 0) := by
    convert hcont' using 2
    exact congrArg Prod.fst hγ0
  have hmap : MapsTo (fun s => (((UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1
      P.x0 ξ t s), (P.x0 t + s * ξ, t)), s)) (Icc (0 : ℝ) δ)
      (box P.stateLo P.stateHi E (rightClosed P.x0)) := by
    intro s hs
    have hside := hrange s hs
    exact ⟨⟨hside.2, ⟨hside.1.1, hside.1.2⟩⟩, hs.1, hs.2.trans hδE⟩
  have hcomp := ContinuousWithinAt.comp (f := fun s => (((UintFun (ubarP P φp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s), (P.x0 t + s * ξ, t)), s)) (x := (0 : ℝ))
    (g := fun z : BoxPoint => P.fp z.1.1 z.1.2.1 z.1.2.2 z.2)
    (t := box P.stateLo P.stateHi E (rightClosed P.x0)) hcont hγ hmap
  simpa [Function.comp_def] using hcomp
theorem sfp_path_hasDerivWithinAt_Icc (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (hE : 0 < E) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧ HasDerivWithinAt
      (fun s => s * P.fp (UintFun (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t s)
        (P.x0 t + s * ξ) t s)
      (P.fp (φp (P.x0 t) t + Qp ξ t) (P.x0 t) t 0) (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨δ, hδ, hδE, hF⟩ := fp_path_continuousWithinAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q hE t hξ
  refine ⟨δ, hδ, hδE, ?_⟩
  have := hasDerivWithinAt_mul_of_continuousWithinAt hF
  simpa only [UintFun_zero_val_right (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (E := E) i q t ξ, zero_mul, add_zero] using this
theorem right_G2_of_spatial_jets (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    let b := ubarP P φp E
    let l := QlayP P φm φp Qm Qp E
    let Y := fun z => l 1 z t
    let d := slope P.Ap P.fp (φp (P.x0 t) t) (P.x0 t) t
    ∃ ρ > 0, ρ ≤ E ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      (HasDerivWithinAt (Uxi b l 1 P.x0 ξ t) (d + deriv Y ξ) (Icc 0 δ) 0 →
       HasDerivWithinAt (Uxixi b l 1 P.x0 ξ t) (deriv (deriv Y) ξ) (Icc 0 δ) 0 →
       HasDerivWithinAt (G2 P.Ap P.fp b l 1 P.x0 ξ t) 0 (Icc 0 δ) 0) := by
  intro b l Y d
  let x := P.x0 t
  let u := φp x t + Qp ξ t
  let a := P.Ap u x t 0
  let f := P.fp u x t 0
  let au := derivWithin (fun z => P.Ap z x t 0) (Icc P.stateLo P.stateHi) u
  let ax := derivWithin (fun z => P.Ap u z t 0) (Icc x 1) x
  let ae := derivWithin (fun z => P.Ap u x t z) (Icc 0 E) 0
  let Φ := deriv (fun z => Qp z t) ξ
  let v := deriv P.x0 t
  let R := Vp P E φp t
  let H := Hp P E φp Qp ξ t
  let W := fun z => outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
    (dPlus P φm φp Qm Qp E) z t
  let A := fun s => P.Ap (UintFun b l 1 P.x0 ξ t s) (x + s * ξ) t s
  let X := Uxi b l 1 P.x0 ξ t
  obtain ⟨δA, hδA, hEA, hA⟩ := Ap_path_hasDerivWithinAt' (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q i.hE t hξ
  obtain ⟨δf, hδf, -, hf⟩ := sfp_path_hasDerivWithinAt_Icc (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q i.hE t hξ
  refine ⟨min δA δf, lt_min hδA hδf, (min_le_left _ _).trans hEA, ?_⟩
  intro δ _hδ hδρ hX hXX
  have hA' : HasDerivWithinAt A (au * (ξ * d + R + Y ξ) + ax * ξ + ae) (Icc 0 δ) 0 :=
    hA.mono (Icc_subset_Icc_right (hδρ.trans (min_le_left _ _)))
  have hf' := hf.mono (Icc_subset_Icc_right (hδρ.trans (min_le_right _ _)))
  have ht := sqUt2_right_closed (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q t hξ δ
  have hv := (((hasDerivAt_id (0:ℝ)).mul_const v).hasDerivWithinAt (s := Icc 0 δ)).mul hX
  have h := ((((hXX.sub (hA'.mul hX)).add hv).sub ht).sub hf')
  have h0 : A 0 = a := by
    change P.Ap (UintFun b l 1 P.x0 ξ t 0) (x + 0 * ξ) t 0 = a
    rw [zero_mul, add_zero, UintFun_zero_val_right (P := P) (φm := φm) (φp := φp)
      (Qm := Qm) (Qp := Qp) (E := E) i q t ξ]
  have hΦ : X 0 = Φ := DiplomPhysical.Pullback.A1RightUxi.UxiR_zero (P := P) (φm := φm)
    (φp := φp) (Qm := Qm) (Qp := Qp) (E := E) t ξ
  have hj := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).plus.spatial t
  have hYW (z : ℝ) (hz : 0 < z) : deriv Y z = W z :=
    ((hj z (Set.mem_Ici.mpr hz.le)).1.hasDerivAt (Ici_mem_nhds hz)).deriv
  have hnear : deriv Y =ᶠ[𝓝 ξ] W := by
    filter_upwards [Ioi_mem_nhds hξ] with z hz
    exact hYW z hz
  have hYY : deriv (deriv Y) ξ = au * Φ * Y ξ + a * deriv Y ξ + H := by
    rw [hnear.deriv_eq, hYW ξ hξ]
    exact ((hj ξ (Set.mem_Ici.mpr hξ.le)).2.hasDerivAt (Ici_mem_nhds hξ)).deriv
  have hne := (i.h.sign_p (x, t) (show (x, t) ∈ rightClosed P.x0 from
    ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)).ne
  have hH : H = (au * (ξ * d + R) + ξ * ax + ae - v) * Φ + a * d + f :=
    sideSource_eq (S := Icc x 1) (Y := Icc P.stateLo P.stateHi) (E := E) (ξ := ξ) (v := R)
      (speed := v) (q := Qp ξ t) (Φ := Φ) hne
  change HasDerivWithinAt (G2 P.Ap P.fp b l 1 P.x0 ξ t) _ (Icc 0 δ) 0 at h
  convert h using 1
  change 0 = deriv (deriv Y) ξ
    - ((au * (ξ * d + R + Y ξ) + ax * ξ + ae) * X 0 + A 0 * (d + deriv Y ξ))
    + ((1 * v) * X 0 + (0 * v) * (d + deriv Y ξ)) - 0 - f
  rw [hYY, hH, hΦ, h0]
  ring
theorem right_G2_hasDerivWithinAt (i : Inputs P φm φp p₀ E)
    (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, δ ≤ E ∧ HasDerivWithinAt
      (G2 P.Ap P.fp (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ξ t)
      0 (Icc (0 : ℝ) δ) 0 := by
  obtain ⟨ρ, hρ0, hρE, hjet⟩ := right_G2_of_spatial_jets (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  obtain ⟨δ1, hδ1, hδ1E, hUxi⟩ := window_UxiR_jet_and_range (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q i.hE t hξ
  obtain ⟨δ2, hδ2, -, hUxixi⟩ := UxixiR_hasDerivWithinAt_window (P := P) (φm := φm)
    (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q t hξ
  set δ : ℝ := min (min δ1 ρ) δ2 with hδdef
  have hδpos : 0 < δ := lt_min (lt_min hδ1 hρ0) hδ2
  have hδle1 : δ ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hδE : δ ≤ E := hδle1.trans hδ1E
  refine ⟨δ, hδpos, hδE, ?_⟩
  exact hjet δ hδpos hδρ (hUxi.2.mono (Icc_subset_Icc_right hδle1))
    (hUxixi δ (min_le_right _ _))
end DiplomPhysical.Pullback.A1RightG2
