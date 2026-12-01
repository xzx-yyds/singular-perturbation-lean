import SingularPerturbation.FirstOrder.R27BranchLeft

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.ThirdCoefficients
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.InterfaceJets
open DiplomPhysical.Pullback.HalfDecay
open DiplomPhysical.Pullback.HalfLineResponse
open DiplomPhysical.Pullback.TailComparison
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.LayerTailSign
open DiplomPhysical.Pullback.JointCThree
open DiplomPhysical.Pullback.FiniteLayerTime
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.ProtoR4Proof
open DiplomPhysical.Pullback.ProtoR4Fix
open DiplomPhysical.Pullback.ProtoR5
open DiplomPhysical.Pullback.ProtoR6B
open DiplomPhysical.Pullback.ProtoR6D
open DiplomPhysical.Pullback.ProtoR9
open DiplomPhysical.Pullback.ProtoR9Phys
open DiplomPhysical.Pullback.ProtoR10
open DiplomPhysical.Pullback.ProtoR10Gap
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open ParameterDerivativeContract
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
namespace DiplomPhysical.Pullback.ProtoR28
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def Wp (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun t => traceS P.Ap P.fp P.x0 φp t
    + deriv (fun ξ => Qp ξ t) 0 / ε
    + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t
    + ε * wRight P φp E t
noncomputable def branchP (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) (ε : ℝ) : ℝ → ℝ → ℝ :=
  fun x t => φp x t + Qp ((x - P.x0 t) / ε) t
    + ε * (regP P φp E x t
        + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
            ((x - P.x0 t) / ε) t)
set_option maxHeartbeats 8000000 in
theorem branchP_hasDerivWithinAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivWithinAt (fun x => branchP P φm φp Qm Qp E ε x t) (Wp P φm φp Qm Qp E ε t)
      (Icc (P.x0 t) 1) (P.x0 t) := by
  have h13 : (1 : ℕ∞ω) ≤ 3 := by norm_num
  have hφ : HasDerivWithinAt (fun x => φp x t) (traceS P.Ap P.fp P.x0 φp t)
      (Icc (P.x0 t) 1) (P.x0 t) :=
    right_trace_slope (P := P) (φm := φm) (φp := φp) i.h (i.sAp.of_le h13) (i.sfp.of_le h13) t
  have hx : HasDerivAt (fun x : ℝ => (x - P.x0 t) / ε) (1 / ε) (P.x0 t) :=
    ((hasDerivAt_id (P.x0 t)).sub_const (P.x0 t)).div_const ε
  have hmaps : MapsTo (fun x : ℝ => (x - P.x0 t) / ε) (Icc (P.x0 t) 1) (Ici 0) := by
    intro x hx2
    exact div_nonneg (by linarith [hx2.1]) hε.le
  have hQ : HasDerivWithinAt (fun x => Qp ((x - P.x0 t) / ε) t) (deriv (fun ξ => Qp ξ t) 0 / ε)
      (Icc (P.x0 t) 1) (P.x0 t) := by
    have h0 := (q.R t).first_integral 0 le_rfl
    have hf : HasDerivWithinAt (fun ξ => Qp ξ t) (deriv (fun ξ => Qp ξ t) 0) (Ici 0) 0 := by
      have h' : HasDerivAt (fun ξ => Qp ξ t) (deriv (fun ξ => Qp ξ t) 0) 0 := by
        rw [h0.deriv]; exact h0
      exact h'.hasDerivWithinAt
    have hc := hf.comp_of_eq (P.x0 t) hx.hasDerivWithinAt hmaps (by simp)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_one, one_mul] using hc
  have hY : HasDerivWithinAt (fun x => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) ((x - P.x0 t) / ε) t)
      (outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t / ε)
      (Icc (P.x0 t) 1) (P.x0 t) := by
    have hJ := ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).plus).spatial t 0 (by simp)
    have hf : HasDerivWithinAt (fun z => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) z t)
        (outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t) (Ici 0) 0 :=
      hJ.1
    have hc := hf.comp_of_eq (P.x0 t) hx.hasDerivWithinAt hmaps (by simp)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_one, one_mul] using hc
  have hreg := regP_hasDerivWithinAt_right (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hsum := ((hφ.add hQ).add ((hreg.add hY).const_mul ε))
  have hv : traceS P.Ap P.fp P.x0 φp t + deriv (fun ξ => Qp ξ t) 0 / ε
        + ε * (wRight P φp E t
            + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t / ε)
      = Wp P φm φp Qm Qp E ε t := by
    simp only [Wp]
    field_simp [ne_of_gt hε]
    ring
  exact hv ▸ hsum
set_option maxHeartbeats 8000000 in
theorem Un2_eqOn_branchM (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    EqOn (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      (fun x => branchM P φm φp Qm Qp E ε x t) (Icc (-1) (P.x0 t)) := by
  intro x hx
  simp only []
  by_cases hlt : x < P.x0 t
  · rw [Diplom.Un2_one_eq_Upiece]
    simp only [Diplom.Upiece, hlt, ite_true]
    rw [PaperUint_one_zero]
    simp only [ubarM, QlayM, Diplom.xi, branchM]
  · have hxeq : x = P.x0 t := le_antisymm hx.2 (not_lt.mp hlt)
    subst hxeq
    rw [ProtoR23.Un2_interface i q ε t]
    simp only [branchM]
    rw [show (P.x0 t - P.x0 t) / ε = 0 from by simp]
    rw [regM_interface]
    rw [ProtoR23.zero_layer_interface_left q t, ProtoR23.interface_value_left i q t]
set_option maxHeartbeats 8000000 in
theorem Un2_eqOn_branchP (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    EqOn (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      (fun x => branchP P φm φp Qm Qp E ε x t) (Icc (P.x0 t) 1) := by
  intro x hx
  simp only []
  by_cases hlt : P.x0 t < x
  · rw [Diplom.Un2_one_eq_Upiece]
    have hlt' : ¬ (x < P.x0 t) := not_lt.mpr hlt.le
    simp only [Diplom.Upiece, hlt', ite_false]
    rw [PaperUint_one_zero]
    simp only [ubarP, QlayP, Diplom.xi, branchP]
  · have hxeq : x = P.x0 t := by
      have h1 : x ≤ P.x0 t := not_lt.mp hlt
      linarith [hx.1, h1]
    subst hxeq
    rw [ProtoR23.Un2_interface i q ε t]
    simp only [branchP]
    rw [show (P.x0 t - P.x0 t) / ε = 0 from by simp]
    rw [regP_interface]
    rw [ProtoR23.zero_layer_interface_right q t, ProtoR23.interface_value_right i q t]
set_option maxHeartbeats 8000000 in
theorem Un2_hasDerivWithinAt_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivWithinAt (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      (Wm P φm φp Qm Qp E ε t) (Icc (-1) (P.x0 t)) (P.x0 t) :=
  (branchM_hasDerivWithinAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t).congr
    (fun _ hx => Un2_eqOn_branchM (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε t hx)
    (Un2_eqOn_branchM (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩)
set_option maxHeartbeats 8000000 in
theorem Un2_hasDerivWithinAt_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivWithinAt (fun x => Diplom.Un2 (ubarM P φm E) (ubarP P φp E)
        (QlayM P φm φp Qm Qp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε x t)
      (Wp P φm φp Qm Qp E ε t) (Icc (P.x0 t) 1) (P.x0 t) :=
  (branchP_hasDerivWithinAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t).congr
    (fun _ hx => Un2_eqOn_branchP (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm)
      (Qp := Qp) (E := E) i q hε t hx)
    (Un2_eqOn_branchP (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε t ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩)
set_option maxHeartbeats 8000000 in
theorem beyond_eps_only (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Wp P φm φp Qm Qp E ε t - Wm P φm φp Qm Qp E ε t
      = ε * (wRight P φp E t - wLeft P φm E t) := by
  have hder := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).derivatives t
  have hm0 := q.match0 t
  have key : Wp P φm φp Qm Qp E ε t - Wm P φm φp Qm Qp E ε t
      = (traceS P.Ap P.fp P.x0 φp t
          + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t)
        - (traceS P.Am P.fm P.x0 φm t
          + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t)
        + (deriv (fun ξ => Qp ξ t) 0 - deriv (fun ξ => Qm ξ t) 0) / ε
        + ε * (wRight P φp E t - wLeft P φm E t) := by
    simp only [Wm, Wp]
    field_simp [ne_of_gt hε]
    ring
  have hder' : traceS P.Am P.fm P.x0 φm t
        + leftV (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t
      = traceS P.Ap P.fp P.x0 φp t
        + outwardV (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t :=
    hder
  rw [key, ← hder', ← hm0]
  ring
end DiplomPhysical.Pullback.ProtoR28
