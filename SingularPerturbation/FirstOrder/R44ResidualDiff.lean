import SingularPerturbation.FirstOrder.R43EpsWeighted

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
namespace DiplomPhysical.Pullback.ProtoR44
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem ResidualSide_sub_eq {A f : ℝ → ℝ → ℝ → ℝ → ℝ} {U K : ℝ → ℝ → ℝ → ℝ} {ε x t : ℝ}
    {p q p2 q2 ut kt : ℝ}
    (hUx : HasDerivAt (fun y => U y t ε) p x)
    (hKx : HasDerivAt (fun y => K y t ε) q x)
    (hUxx : HasDerivAt (fun y => Ux U ε y t) p2 x)
    (hKxx : HasDerivAt (fun y => Ux K ε y t) q2 x)
    (hUKxx : HasDerivAt (fun y => Ux (fun x t ε => U x t ε + K x t ε) ε y t) (p2 + q2) x)
    (hUt : HasDerivAt (fun s => U x s ε) ut t)
    (hKt : HasDerivAt (fun s => K x s ε) kt t) :
    ResidualSide A f (fun x t ε => U x t ε + K x t ε) ε x t - ResidualSide A f U ε x t
      = ε * (q2 - kt)
        - (A (U x t ε + K x t ε) x t ε - A (U x t ε) x t ε) * p
        - A (U x t ε + K x t ε) x t ε * q
        - (f (U x t ε + K x t ε) x t ε - f (U x t ε) x t ε) := by
  have hKxxId : Uxx K ε x t = q2 := hKxx.deriv
  have hUKx : Ux (fun x t ε => U x t ε + K x t ε) ε x t = p + q := (hUx.add hKx).deriv
  have hUKt : Ut (fun x t ε => U x t ε + K x t ε) ε x t = ut + kt := (hUt.add hKt).deriv
  have hUKxx' : Uxx (fun x t ε => U x t ε + K x t ε) ε x t = p2 + q2 := hUKxx.deriv
  have hUx' : Ux U ε x t = p := hUx.deriv
  have hUxx' : Uxx U ε x t = p2 := hUxx.deriv
  have hUt' : Ut U ε x t = ut := hUt.deriv
  simp only [ResidualSide, hUKx, hUKt, hUKxx', hUx', hUxx', hUt']
  ring
set_option maxHeartbeats 16000000 in
theorem Res_sub_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (-1) (P.x0 t))
    {p2 ut : ℝ}
    (hUxx : HasDerivAt (fun y => Ux (fun x t ε =>
        Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) p2 x)
    (hUKxx : HasDerivAt (fun y => Ux (fun x t ε =>
        Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t) ε y t) (p2 + 0) x)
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
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε) := by
  have hU0 := Un2_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx
  have hUx : HasDerivAt (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      (deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x) x := by
    rw [hU0.deriv]; exact hU0
  have hK0 := corrTerm_hasDerivAt_x_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.2
  have hKx : HasDerivAt (fun y => corrTerm P φm φp Qm Qp E ε y t)
      (deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x) x := by
    rw [hK0.deriv]; exact hK0
  have hKxx0 := corrTerm_hasDerivAt_x2_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.2
  have hKxx : HasDerivAt (fun y => Ux (fun x t ε => corrTerm P φm φp Qm Qp E ε x t) ε y t) 0 x := by
    simpa only [Ux] using hKxx0
  have hKt0 := corrTerm_hasDerivAt_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.2
  have hKt : HasDerivAt (fun s => corrTerm P φm φp Qm Qp E ε x s) 0 t := hKt0
  have hres := ResidualSide_sub_eq (A := fun u x t ε => P.Am u x t ε)
    (f := fun u x t ε => P.fm u x t ε)
    (U := fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
    (K := fun x t ε => corrTerm P φm φp Qm Qp E ε x t) (ε := ε) (x := x) (t := t)
    (p := deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x)
    (q := deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x)
    (p2 := p2) (q2 := 0) (ut := ut) (kt := 0) hUx hKx hUxx hKxx hUKxx hUt hKt
  rw [corrTermXX_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε hx.2,
    corrTermT_left (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε hx.2]
  exact hres
set_option maxHeartbeats 16000000 in
theorem Res_sub_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : x ∈ Ioo (P.x0 t) 1)
    {p2 ut : ℝ}
    (hUxx : HasDerivAt (fun y => Ux (fun x t ε =>
        Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) ε y t) p2 x)
    (hUKxx : HasDerivAt (fun y => Ux (fun x t ε =>
        Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
            (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t
          + corrTerm P φm φp Qm Qp E ε x t) ε y t)
      (p2 + corrTermXX P φm φp Qm Qp E ε x t) x)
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
              (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t) x t ε) := by
  have hU0 := Un2_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q hε hx
  have hUx : HasDerivAt (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
      (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t)
      (deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x) x := by
    rw [hU0.deriv]; exact hU0
  have hK0 := corrTerm_hasDerivAt_x_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.1
  have hKx : HasDerivAt (fun y => corrTerm P φm φp Qm Qp E ε y t)
      (deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x) x := by
    rw [hK0.deriv]; exact hK0
  have hKxx0 := corrTerm_hasDerivAt_x2_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.1
  have hKxx : HasDerivAt (fun y => Ux (fun x t ε => corrTerm P φm φp Qm Qp E ε x t) ε y t)
      (corrTermXX P φm φp Qm Qp E ε x t) x := by
    simpa only [Ux, corrTermXX, hKxx0.deriv] using hKxx0
  have hKt0 := corrTerm_hasDerivAt_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
    (Qp := Qp) (E := E) i q (ε := ε) hε (x := x) (t := t) hx.1
  have hKt : HasDerivAt (fun s => corrTerm P φm φp Qm Qp E ε x s)
      (corrTermT P φm φp Qm Qp E ε x t) t := by
    rw [corrTermT, hKt0.deriv]; exact hKt0
  have hres := ResidualSide_sub_eq (A := fun u x t ε => P.Ap u x t ε)
    (f := fun u x t ε => P.fp u x t ε)
    (U := fun x t ε => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
    (K := fun x t ε => corrTerm P φm φp Qm Qp E ε x t) (ε := ε) (x := x) (t := t)
    (p := deriv (fun y => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
      (QlayP P φm φp Qm Qp E) 1 P.x0 ε y t) x)
    (q := deriv (fun y => corrTerm P φm φp Qm Qp E ε y t) x)
    (p2 := p2) (q2 := corrTermXX P φm φp Qm Qp E ε x t) (ut := ut)
    (kt := corrTermT P φm φp Qm Qp E ε x t) hUx hKx hUxx hKxx hUKxx hUt hKt
  exact hres
end DiplomPhysical.Pullback.ProtoR44
