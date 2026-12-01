import SingularPerturbation.FirstOrder.R21Left

open Set Filter MeasureTheory
open scoped Topology intervalIntegral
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
namespace DiplomPhysical.Pullback.ProtoR23
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
noncomputable def regM (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun x t => DiplomPhysical.Pullback.RegularData.correction P.Am P.fm
    (DiplomPhysical.Pullback.RegularData.box P.stateLo P.stateHi E (leftClosed P.x0))
    (leftClosed P.x0) (Function.uncurry φm) (-1) P.x0 x t
noncomputable def regP (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ → ℝ :=
  fun x t => DiplomPhysical.Pullback.RegularData.correction P.Ap P.fp
    (DiplomPhysical.Pullback.RegularData.box P.stateLo P.stateHi E (rightClosed P.x0))
    (rightClosed P.x0) (Function.uncurry φp) 1 P.x0 x t
noncomputable def ubarM (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => φm
  | 1 => regM P φm E
  | _ => 0
noncomputable def ubarP (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => φp
  | 1 => regP P φp E
  | _ => 0
noncomputable def QlayM (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => Qm
  | 1 => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E)
  | _ => 0
noncomputable def QlayP (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => Qp
  | 1 => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E)
  | _ => 0
theorem regM_interface (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) (t : ℝ) :
    regM P φm E (P.x0 t) t = Vm P E φm t := rfl
theorem regP_interface (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) (t : ℝ) :
    regP P φp E (P.x0 t) t = Vp P E φp t := rfl
theorem physLevel_eq_physicalLevel (P : EquationData) (φm φp Qm Qp : ℝ → ℝ → ℝ) (E : ℝ) :
    physLevel P φm φp Qm Qp E = physicalLevel P E φm φp Qm Qp := rfl
theorem PaperUint_one_zero (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ε x t : ℝ) :
    Diplom.PaperUint ubar Q 1 x0 ε x t
      = (ubar 0 x t + Q 0 (Diplom.xi x0 x t ε) t)
        + ε * (ubar 1 x t + Q 1 (Diplom.xi x0 x t ε) t) := by
  unfold Diplom.PaperUint
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
theorem xi_interface (x0 : ℝ → ℝ) (t ε : ℝ) : Diplom.xi x0 (x0 t) t ε = 0 := by
  simp [Diplom.xi]
theorem PaperUint_interface_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ε : ℝ) (t : ℝ) :
    Diplom.PaperUint (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t
      = p₀ t + ε * physicalLevel P E φm φp Qm Qp t := by
  have hξ := xi_interface P.x0 t ε
  have h0 : Qm 0 t + φm (P.x0 t) t = p₀ t := (q.L t).match_value
  have h1 : Vm P E φm t
      + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t
      = physicalLevel P E φm φp Qm Qp t := by
    have hv := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).values t
    exact hv.1
  rw [PaperUint_one_zero, hξ]
  simp only [ubarM, QlayM, regM_interface]
  have h0' : φm (P.x0 t) t + Qm 0 t = p₀ t := by linarith
  rw [h0', h1]
theorem PaperUint_interface_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ε : ℝ) (t : ℝ) :
    Diplom.PaperUint (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t
      = p₀ t + ε * physicalLevel P E φm φp Qm Qp t := by
  have hξ := xi_interface P.x0 t ε
  have h0 : Qp 0 t + φp (P.x0 t) t = p₀ t := (q.R t).match_value
  have h1 : Vp P E φp t
      + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t
      = physicalLevel P E φm φp Qm Qp t := by
    have hv := (physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (Qm := Qm) (Qp := Qp) (E := E) i q).values t
    exact hv.2
  rw [PaperUint_one_zero, hξ]
  simp only [ubarP, QlayP, regP_interface]
  have h0' : φp (P.x0 t) t + Qp 0 t = p₀ t := by linarith
  rw [h0', h1]
theorem interface_two_branches_eq (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ε : ℝ) (t : ℝ) :
    Diplom.PaperUint (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t
      = Diplom.PaperUint (ubarP P φp E) (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t := by
  rw [PaperUint_interface_left i q ε t, PaperUint_interface_right i q ε t]
theorem Un2_interface (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ε : ℝ) (t : ℝ) :
    Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
        (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t
      = p₀ t + ε * physicalLevel P E φm φp Qm Qp t := by
  rw [Diplom.Un2_one_eq_Upiece]
  simp only [Diplom.Upiece, lt_irrefl, ite_false]
  exact PaperUint_interface_right i q ε t
theorem Un2_interface_two_sided (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (ε : ℝ) (t : ℝ) :
    Diplom.PaperUint (ubarM P φm E) (QlayM P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t
      = Diplom.Un2 (ubarM P φm E) (ubarP P φp E) (QlayM P φm φp Qm Qp E)
          (QlayP P φm φp Qm Qp E) 1 P.x0 ε (P.x0 t) t := by
  rw [Un2_interface i q ε t, PaperUint_interface_left i q ε t]
theorem interface_value_left (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    Vm P E φm t
      + leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t
      = physicalLevel P E φm φp Qm Qp t :=
  ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).values t).1
theorem interface_value_right (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    Vp P E φp t
      + outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t
      = physicalLevel P E φm φp Qm Qp t :=
  ((physical_first_order_of_fixed (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (Qm := Qm) (Qp := Qp) (E := E) i q).values t).2
theorem zero_layer_interface_left (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    φm (P.x0 t) t + Qm 0 t = p₀ t := by
  have h := (q.L t).match_value
  linarith
theorem zero_layer_interface_right (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    φp (P.x0 t) t + Qp 0 t = p₀ t := by
  have h := (q.R t).match_value
  linarith
end DiplomPhysical.Pullback.ProtoR23
