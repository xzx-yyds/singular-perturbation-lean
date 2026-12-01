import SingularPerturbation.FirstOrder.R44ResidualDiff

open Set Filter MeasureTheory
open Diplom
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
open DiplomPhysical.Pullback.ProtoR35
open DiplomPhysical.Pullback.ProtoR37
open DiplomPhysical.Pullback.ProtoR38
open DiplomPhysical.Pullback.ProtoR39
open DiplomPhysical.Pullback.ProtoR40
open DiplomPhysical.Pullback.ProtoR41
open DiplomPhysical.Pullback.ProtoR42
open DiplomPhysical.Pullback.ProtoR43
open DiplomPhysical.Pullback.ProtoR44
namespace DiplomPhysical.Pullback.ProtoR45
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 16000000 in
theorem Ux_add_ev_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) :
    (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + corrTerm P φm φp Qm Qp E ε x t) ε y t)
      =ᶠ[𝓝 x] ((fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t)
        + (fun y => Ux (fun x t ε => corrTerm P φm φp Qm Qp E ε x t) ε y t)) := by
  filter_upwards [Ioi_mem_nhds hx.1, Iio_mem_nhds hx.2] with y hy1 hy2
  have hU := Un2_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε ⟨hy1, hy2⟩
  have hK := corrTerm_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := y) (t := t) hy2
  have hval : deriv (fun z => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε z t
        + corrTerm P φm φp Qm Qp E ε z t) y
      = deriv (fun z => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε z t) y
        + deriv (fun z => corrTerm P φm φp Qm Qp E ε z t) y := by
    rw [show deriv (fun z => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε z t
          + corrTerm P φm φp Qm Qp E ε z t) y
        = deriv ((fun z => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε z t)
          + (fun z => corrTerm P φm φp Qm Qp E ε z t)) y from rfl]
    rw [(hU.add hK).deriv, hU.deriv, hK.deriv]
  simpa only [Ux, Pi.add_apply] using hval
set_option maxHeartbeats 16000000 in
theorem Ux_add_ev_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) :
    (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + corrTerm P φm φp Qm Qp E ε x t) ε y t)
      =ᶠ[𝓝 x] ((fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t)
        + (fun y => Ux (fun x t ε => corrTerm P φm φp Qm Qp E ε x t) ε y t)) := by
  filter_upwards [Ioi_mem_nhds hx.1, Iio_mem_nhds hx.2] with y hy1 hy2
  have hU := Un2_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε ⟨hy1, hy2⟩
  have hK := corrTerm_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := y) (t := t) hy1
  have hval : deriv (fun z => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε z t
        + corrTerm P φm φp Qm Qp E ε z t) y
      = deriv (fun z => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε z t) y
        + deriv (fun z => corrTerm P φm φp Qm Qp E ε z t) y := by
    rw [show deriv (fun z => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
          (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε z t
          + corrTerm P φm φp Qm Qp E ε z t) y
        = deriv ((fun z => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε z t)
          + (fun z => corrTerm P φm φp Qm Qp E ε z t)) y from rfl]
    rw [(hU.add hK).deriv, hU.deriv, hK.deriv]
  simpa only [Ux, Pi.add_apply] using hval
set_option maxHeartbeats 16000000 in
theorem hUKxx_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) {p2 : ℝ}
    (hUxx : HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) p2 x) :
    HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + corrTerm P φm φp Qm Qp E ε x t) ε y t) (p2 + 0) x := by
  have hKxx : HasDerivAt (fun y => Ux (fun x t ε => corrTerm P φm φp Qm Qp E ε x t) ε y t) 0 x := by
    simpa only [Ux] using corrTerm_hasDerivAt_x2_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.2
  exact (hUxx.add hKxx).congr_of_eventuallyEq
    (Ux_add_ev_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx)
set_option maxHeartbeats 16000000 in
theorem hUKxx_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) {p2 : ℝ}
    (hUxx : HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) p2 x) :
    HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
        + corrTerm P φm φp Qm Qp E ε x t) ε y t)
      (p2 + corrTermXX P φm φp Qm Qp E ε x t) x := by
  have hKxx0 := corrTerm_hasDerivAt_x2_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.1
  have hKxx : HasDerivAt (fun y => Ux (fun x t ε => corrTerm P φm φp Qm Qp E ε x t) ε y t)
      (corrTermXX P φm φp Qm Qp E ε x t) x := by
    simpa only [Ux, corrTermXX, hKxx0.deriv] using hKxx0
  exact (hUxx.add hKxx).congr_of_eventuallyEq
    (Ux_add_ev_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx)
theorem Res_sub_left' (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t)) {p2 ut : ℝ}
    (hUxx : HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) p2 x)
    (hUt : HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) ut t) :
    ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t) ε x t
      - ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t
      = ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
        - (P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
          * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
        - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
        - (P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε) :=
  Res_sub_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hε hx hUxx (hUKxx_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε hx hUxx) hUt
theorem Res_sub_right' (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1) {p2 ut : ℝ}
    (hUxx : HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) p2 x)
    (hUt : HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) ut t) :
    ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t) ε x t
      - ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
        (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t
      = ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
        - (P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
          * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
        - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
        - (P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) x t ε
          - P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε) :=
  Res_sub_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E)
    i q hε hx hUxx (hUKxx_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε hx hUxx) hUt
set_option maxHeartbeats 16000000 in
theorem res_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ε < E → ∀ t : ℝ,
      (∀ x : ℝ, x ∈ Ioo (-1) (P.x0 t) →
        uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) ⊆ Icc P.stateLo P.stateHi →
        ∀ (p2 ut : ℝ),
          HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) p2 x →
          HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) ut t →
          |ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
              (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) ε x t
            - ResidualSide (fun u x t ε => P.Am u x t ε) (fun u x t ε => P.fm u x t ε)
              (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t| ≤ C * ε) ∧
      (∀ x : ℝ, x ∈ Ioo (P.x0 t) 1 →
        uIcc (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
          (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
            + corrTerm P φm φp Qm Qp E ε x t) ⊆ Icc P.stateLo P.stateHi →
        ∀ (p2 ut : ℝ),
          HasDerivAt (fun y => Ux (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) p2 x →
          HasDerivAt (fun s => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
            (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x s) ut t →
          |ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
              (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) ε x t
            - ResidualSide (fun u x t ε => P.Ap u x t ε) (fun u x t ε => P.fp u x t ε)
              (fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε x t| ≤ C * ε) := by
  obtain ⟨C5, hC5, h5⟩ := linOp_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q
  obtain ⟨C43, hC43, h43⟩ := nonlinear_diff_uniform_eps (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (Qm := Qm) (Qp := Qp) (E := E) i q
  refine ⟨C5 + C43 + 1, by positivity, fun ε hε hε1 hεE t => ⟨?_, ?_⟩⟩
  · intro x hx hseg p2 ut hUxx hUt
    rw [Res_sub_left' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx hUxx hUt]
    have h5' := h5 ε hε hε1 x t (Or.inl hx.2)
    have h43' := (h43 ε hε hε1 hεE t).1 x hx hseg
    have heq : ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
          - (P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
              + corrTerm P φm φp Qm Qp E ε x t) x t ε
            - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
            * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
          - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
              + corrTerm P φm φp Qm Qp E ε x t) x t ε
            * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
          - (P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
              + corrTerm P φm φp Qm Qp E ε x t) x t ε
            - P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
        = linOp P φm φp Qm Qp E ε x t
          + (-(P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
              * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
            - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
            - (P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              - P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)) := by
      rw [linOp]
      ring
    rw [heq]
    calc |linOp P φm φp Qm Qp E ε x t
            + (-(P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                  + corrTerm P φm φp Qm Qp E ε x t) x t ε
                - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
                * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
              - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                  + corrTerm P φm φp Qm Qp E ε x t) x t ε
                * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
              - (P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                  + corrTerm P φm φp Qm Qp E ε x t) x t ε
                - P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε))|
        ≤ |linOp P φm φp Qm Qp E ε x t|
          + |-(P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
              * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
            - P.Am (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
            - (P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              - P.fm (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)| := abs_add_le _ _
      _ ≤ C5 * ε + C43 * ε := add_le_add h5' h43'
      _ ≤ (C5 + C43 + 1) * ε := by nlinarith [hε.le]
  · intro x hx hseg p2 ut hUxx hUt
    rw [Res_sub_right' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx hUxx hUt]
    have h5' := h5 ε hε hε1 x t (Or.inr hx.1)
    have h43' := (h43 ε hε hε1 hεE t).2 x hx hseg
    have heq : ε * (corrTermXX P φm φp Qm Qp E ε x t - corrTermT P φm φp Qm Qp E ε x t)
          - (P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
              + corrTerm P φm φp Qm Qp E ε x t) x t ε
            - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
            * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
          - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
              + corrTerm P φm φp Qm Qp E ε x t) x t ε
            * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
          - (P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
              + corrTerm P φm φp Qm Qp E ε x t) x t ε
            - P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
        = linOp P φm φp Qm Qp E ε x t
          + (-(P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
              * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
            - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
            - (P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              - P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)) := by
      rw [linOp]
      ring
    rw [heq]
    calc |linOp P φm φp Qm Qp E ε x t
            + (-(P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                  + corrTerm P φm φp Qm Qp E ε x t) x t ε
                - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
                * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
              - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                  + corrTerm P φm φp Qm Qp E ε x t) x t ε
                * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
              - (P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                  + corrTerm P φm φp Qm Qp E ε x t) x t ε
                - P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                    (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε))|
        ≤ |linOp P φm φp Qm Qp E ε x t|
          + |-(P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)
              * deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x
            - P.Ap (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              * deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x
            - (P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
                + corrTerm P φm φp Qm Qp E ε x t) x t ε
              - P.fp (Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
                  (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε)| := abs_add_le _ _
      _ ≤ C5 * ε + C43 * ε := add_le_add h5' h43'
      _ ≤ (C5 + C43 + 1) * ε := by nlinarith [hε.le]
end DiplomPhysical.Pullback.ProtoR45
