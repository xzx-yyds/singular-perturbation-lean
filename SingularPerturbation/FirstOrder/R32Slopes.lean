import SingularPerturbation.FirstOrder.R31CorrDiff

open Set Filter MeasureTheory
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.SecondCoefficients
open DiplomPhysical.Pullback.JointCTwo
open DiplomPhysical.Pullback.LayerForcing
open DiplomPhysical.Pullback.WeightedSource
open DiplomPhysical.Pullback.HalfLineResponse
open ParameterDerivativeContract
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.ProtoR7
open DiplomPhysical.Pullback.ProtoR7Phys
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR24
open DiplomPhysical.Pullback.ProtoR25
open DiplomPhysical.Pullback.ProtoR26
open DiplomPhysical.Pullback.ProtoR27
open DiplomPhysical.Pullback.ProtoR28
open DiplomPhysical.Pullback.ProtoR29
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
namespace DiplomPhysical.Pullback.ProtoR32
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem strip_slice_hasDerivAt {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F strip) (t : ℝ) :
    HasDerivAt (fun z => F ((1 : ℝ), z)) (direction strip F ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) t := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hm : ((1 : ℝ), t) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  have H : HasFDerivWithinAt F (fderivWithin ℝ F strip ((1 : ℝ), t)) strip ((1 : ℝ), t) :=
    (hF.differentiableOn one_ne_zero _ hm).hasFDerivWithinAt
  have hpath : HasDerivAt (fun z : ℝ => ((1 : ℝ), z)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t (1 : ℝ)).prodMk (hasDerivAt_id t)
  have hmem : ∀ᶠ z in 𝓝 t, ((1 : ℝ), z) ∈ strip :=
    Eventually.of_forall (fun z => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩)
  have c := H.comp_hasDerivAt t hpath hmem
  simpa only [direction, Function.comp_def] using c
theorem strip_slice_deriv_continuous {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F strip) :
    Continuous (fun t => direction strip F ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hfd : ContDiffOn ℝ 0 (fun p : ℝ × ℝ => fderivWithin ℝ F strip p) strip :=
    hF.fderivWithin hu (by norm_num)
  have hpt : Continuous (fun t : ℝ => ((1 : ℝ), t)) := continuous_const.prodMk continuous_id
  have hmap : ∀ t, ((1 : ℝ), t) ∈ strip := fun t => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  have hcomp : ContinuousOn (fun p : ℝ × ℝ => fderivWithin ℝ F strip p) strip := hfd.continuousOn
  have := hcomp.comp_continuous hpt hmap
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp this
theorem coordinate_one_left (P : EquationData) (t : ℝ) :
    coordinate (-1) P.x0 1 t = P.x0 t := by
  simp only [coordinate]; ring
theorem coordinate_one_right (P : EquationData) (t : ℝ) :
    coordinate 1 P.x0 1 t = P.x0 t := by
  simp only [coordinate]; ring
set_option maxHeartbeats 8000000 in
theorem wLeft_eq_alpha_beta (i : Inputs P φm φp p₀ E) (t : ℝ) :
    wLeft P φm E t
      = (alphaL P E φm 1 t * regSolM P φm E 1 t + betaL P E φm 1 t) / (P.x0 t + 1) := by
  have harg := coordinate_one_left (P := P) t
  have hA : regAM P φm 1 t ≠ 0 := by
    rw [regAM_one_eq]
    exact (i.h.sign_m (P.x0 t, t) ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩).ne'
  have hL : P.x0 t + 1 ≠ 0 := by linarith [(i.h.geometry.interface_inside t).1]
  simp only [wLeft, regHM_one_eq, regWM_one_eq, regAM_one_eq, alphaL, betaL, harg]
  rw [regSolM_one i t]
  field_simp
  ring
set_option maxHeartbeats 8000000 in
theorem wRight_eq_alpha_beta (i : Inputs P φm φp p₀ E) (t : ℝ) :
    wRight P φp E t
      = (alphaR P E φp 1 t * regSolP P φp E 1 t + betaR P E φp 1 t) / (P.x0 t - 1) := by
  have harg := coordinate_one_right (P := P) t
  have hA : regAP P φp 1 t ≠ 0 := by
    rw [regAP_one_eq]
    exact (i.h.sign_p (P.x0 t, t) ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩).ne
  have hL : P.x0 t - 1 ≠ 0 := by linarith [(i.h.geometry.interface_inside t).2]
  simp only [wRight, regHP_one_eq, regWP_one_eq, regAP_one_eq, alphaR, betaR, harg]
  rw [regSolP_one i t]
  field_simp
  ring
noncomputable def wLeftD (P : EquationData) (φm : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ :=
  fun t => ((direction strip (fun p : ℝ × ℝ => alphaL P E φm p.1 p.2) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)
        * Vm P E φm t
      + alphaL P E φm 1 t
        * direction strip (fun p : ℝ × ℝ => variation (fun z => alphaL P E φm z p.2)
            (fun z => betaL P E φm z p.2) 0 p.1) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)
      + direction strip (fun p : ℝ × ℝ => betaL P E φm p.1 p.2) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t))
        * (P.x0 t + 1)
      - (alphaL P E φm 1 t * Vm P E φm t + betaL P E φm 1 t) * deriv P.x0 t) / (P.x0 t + 1) ^ 2
set_option maxHeartbeats 8000000 in
theorem wLeft_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivAt (wLeft P φm E) (wLeftD P φm E t) t := by
  have hc1 := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hA := strip_slice_hasDerivAt (F := fun p : ℝ × ℝ => alphaL P E φm p.1 p.2) hc1.1 t
  have hB := strip_slice_hasDerivAt (F := fun p : ℝ × ℝ => betaL P E φm p.1 p.2) hc1.2 t
  have hV := left_Vm_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hL : HasDerivAt (fun s => P.x0 s + 1) (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt).add_const 1
  have hLne : P.x0 t + 1 ≠ 0 := by linarith [(i.h.geometry.interface_inside t).1]
  have hq := ((hA.mul hV).add hB).div hL hLne
  have hfun : (fun s => (alphaL P E φm 1 s * Vm P E φm s + betaL P E φm 1 s) / (P.x0 s + 1))
      = wLeft P φm E := by
    funext s
    rw [wLeft_eq_alpha_beta (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i s,
      regSolM_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i s]
  simp only [wLeftD]
  rw [← hfun]
  exact hq
set_option maxHeartbeats 8000000 in
theorem wLeft_deriv_continuous (i : Inputs P φm φp p₀ E) :
    Continuous (wLeftD P φm E) := by
  have hc1 := left_alpha_beta_c1' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hA' := strip_slice_deriv_continuous (F := fun p : ℝ × ℝ => alphaL P E φm p.1 p.2) hc1.1
  have hB' := strip_slice_deriv_continuous (F := fun p : ℝ × ℝ => betaL P E φm p.1 p.2) hc1.2
  have hV' : Continuous (fun t => direction strip
      (fun p : ℝ × ℝ => variation (fun z => alphaL P E φm z p.2) (fun z => betaL P E φm z p.2) 0 p.1)
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) :=
    varTrace_deriv_continuous (α := alphaL P E φm) (β := betaL P E φm) 0 hc1.1 hc1.2
  have hx' : Continuous (deriv P.x0) :=
    (i.hx.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 3))
  have hL : Continuous (fun t => P.x0 t + 1) := i.hx.continuous.add continuous_const
  have hslice (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F strip) :
      Continuous (fun t => F ((1 : ℝ), t)) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩)
  have hA1 : Continuous (fun t => alphaL P E φm 1 t) :=
    hslice _ hc1.1
  have hB1 : Continuous (fun t => betaL P E φm 1 t) :=
    hslice _ hc1.2
  have hV : Continuous (fun t => Vm P E φm t) :=
    left_correction_trace_continuous (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
      (i.hx.of_le (by norm_num)) (i.hum.of_le (by norm_num)) i.hAm i.hfm i.pAm i.pfm
  have hLne : ∀ t, (P.x0 t + 1) ^ 2 ≠ 0 := fun t => pow_ne_zero 2 (by
    linarith [(i.h.geometry.interface_inside t).1])
  exact ((((hA'.mul hV).add (hA1.mul hV')).add hB').mul hL
    |>.sub ((hA1.mul hV).add hB1 |>.mul hx')).div (hL.pow 2) hLne
noncomputable def wRightD (P : EquationData) (φp : ℝ → ℝ → ℝ) (E : ℝ) : ℝ → ℝ :=
  fun t => ((direction strip (fun p : ℝ × ℝ => alphaR P E φp p.1 p.2) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)
        * Vp P E φp t
      + alphaR P E φp 1 t
        * direction strip (fun p : ℝ × ℝ => variation (fun z => alphaR P E φp z p.2)
            (fun z => betaR P E φp z p.2) 0 p.1) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)
      + direction strip (fun p : ℝ × ℝ => betaR P E φp p.1 p.2) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t))
        * (P.x0 t - 1)
      - (alphaR P E φp 1 t * Vp P E φp t + betaR P E φp 1 t) * deriv P.x0 t) / (P.x0 t - 1) ^ 2
set_option maxHeartbeats 8000000 in
theorem wRight_hasDerivAt (i : Inputs P φm φp p₀ E) (t : ℝ) :
    HasDerivAt (wRight P φp E) (wRightD P φp E t) t := by
  have hc1 := right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hA := strip_slice_hasDerivAt (F := fun p : ℝ × ℝ => alphaR P E φp p.1 p.2) hc1.1 t
  have hB := strip_slice_hasDerivAt (F := fun p : ℝ × ℝ => betaR P E φp p.1 p.2) hc1.2 t
  have hV := right_Vp_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t
  have hL : HasDerivAt (fun s => P.x0 s - 1) (deriv P.x0 t) t :=
    ((i.hx.differentiable (by norm_num : (3 : ℕ∞ω) ≠ 0) t).hasDerivAt).sub_const 1
  have hLne : P.x0 t - 1 ≠ 0 := by linarith [(i.h.geometry.interface_inside t).2]
  have hq := ((hA.mul hV).add hB).div hL hLne
  have hfun : (fun s => (alphaR P E φp 1 s * Vp P E φp s + betaR P E φp 1 s) / (P.x0 s - 1))
      = wRight P φp E := by
    funext s
    rw [wRight_eq_alpha_beta (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i s,
      regSolP_one (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i s]
  simp only [wRightD]
  rw [← hfun]
  exact hq
set_option maxHeartbeats 8000000 in
theorem wRight_deriv_continuous (i : Inputs P φm φp p₀ E) :
    Continuous (wRightD P φp E) := by
  have hc1 := right_alpha_beta_c1 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  have hA' := strip_slice_deriv_continuous (F := fun p : ℝ × ℝ => alphaR P E φp p.1 p.2) hc1.1
  have hB' := strip_slice_deriv_continuous (F := fun p : ℝ × ℝ => betaR P E φp p.1 p.2) hc1.2
  have hV' : Continuous (fun t => direction strip
      (fun p : ℝ × ℝ => variation (fun z => alphaR P E φp z p.2) (fun z => betaR P E φp z p.2) 0 p.1)
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), t)) :=
    varTrace_deriv_continuous (α := alphaR P E φp) (β := betaR P E φp) 0 hc1.1 hc1.2
  have hx' : Continuous (deriv P.x0) :=
    (i.hx.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 3))
  have hL : Continuous (fun t => P.x0 t - 1) := i.hx.continuous.sub continuous_const
  have hslice (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F strip) :
      Continuous (fun t => F ((1 : ℝ), t)) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩)
  have hA1 : Continuous (fun t => alphaR P E φp 1 t) := hslice _ hc1.1
  have hB1 : Continuous (fun t => betaR P E φp 1 t) := hslice _ hc1.2
  have hV : Continuous (fun t => Vp P E φp t) :=
    right_correction_trace_continuous (P := P) (φm := φm) (φp := φp) (E := E) i.h i.hE
      (i.hx.of_le (by norm_num)) (i.hup.of_le (by norm_num)) i.hAp i.hfp i.pAp i.pfp
  have hLne : ∀ t, (P.x0 t - 1) ^ 2 ≠ 0 := fun t => pow_ne_zero 2 (by
    linarith [(i.h.geometry.interface_inside t).2])
  exact ((((hA'.mul hV).add (hA1.mul hV')).add hB').mul hL
    |>.sub ((hA1.mul hV).add hB1 |>.mul hx')).div (hL.pow 2) hLne
set_option maxHeartbeats 8000000 in
theorem Jc_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (Jc P φm φp Qm Qp E ε) (ε * (wRightD P φp E t - wLeftD P φm E t)) t := by
  have hfun : Jc P φm φp Qm Qp E ε
      = fun s => ε * (wRight P φp E s - wLeft P φm E s) := by
    funext s
    simp only [Jc]
    rw [beyond_eps_only (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
      (E := E) i q hε s]
  rw [hfun]
  exact ((wRight_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).sub
    (wLeft_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t)).const_mul ε
set_option maxHeartbeats 8000000 in
theorem wDiffD_bound (i : Inputs P φm φp p₀ E) :
    ∃ C > 0, ∀ t, |wRightD P φp E t - wLeftD P φm E t| ≤ C := by
  have hc : Continuous (fun t => wRightD P φp E t - wLeftD P φm E t) :=
    (wRight_deriv_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i).sub
      (wLeft_deriv_continuous (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)
  have hp : Function.Periodic (fun t => wRightD P φp E t - wLeftD P φm E t) P.T := by
    have h1 : wLeftD P φm E = deriv (wLeft P φm E) := by
      funext t
      exact (wLeft_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm
    have h2 : wRightD P φp E = deriv (wRight P φp E) := by
      funext t
      exact (wRight_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t).deriv.symm
    rw [h1, h2]
    exact (period_deriv (periodic_wRight (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i)).sub
      (period_deriv (periodic_wLeft (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i))
  obtain ⟨C, hC, hb⟩ := bounded_phase i.h.geometry.period_pos hc hp
  exact ⟨C + 1, by linarith, fun t => (hb t).trans (le_add_of_nonneg_right zero_le_one)⟩
set_option maxHeartbeats 8000000 in
theorem Jc_deriv_bound (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ∀ t,
      |deriv (Jc P φm φp Qm Qp E ε) t| ≤ C * ε := by
  obtain ⟨C, hC, hb⟩ := wDiffD_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
  refine ⟨C + 1, by linarith, fun ε hε t => ?_⟩
  have hder := (Jc_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (Qm := Qm) (Qp := Qp)
    (E := E) i q hε t).deriv
  rw [hder, abs_mul, abs_of_pos hε]
  calc ε * |wRightD P φp E t - wLeftD P φm E t| ≤ ε * C :=
        mul_le_mul_of_nonneg_left (hb t) hε.le
    _ ≤ (C + 1) * ε := by nlinarith [hε.le, hC]
end DiplomPhysical.Pullback.ProtoR32
