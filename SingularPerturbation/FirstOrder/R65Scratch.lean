import SingularPerturbation.FirstOrder.R64SegEndpoints

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.ProtoR23
open DiplomPhysical.Pullback.ProtoR30
open DiplomPhysical.Pullback.ProtoR31
open DiplomPhysical.Pullback.ProtoR33
open DiplomPhysical.Pullback.ThirdCoefficients
namespace DiplomPhysical.Pullback.ProtoR65Scratch
noncomputable def d425 : EquationData where
  Am := fun _ _ _ _ => 1
  Ap := fun _ _ _ _ => -1
  fm := fun _ _ _ ε => ε
  fp := fun _ _ _ _ => 1 / 4
  x0 := fun _ => 0
  um := fun _ => 0
  up := fun _ => 5 / 4
  T := 1
  stateLo := 0
  stateHi := 2
def phiM : ℝ → ℝ → ℝ := fun _ _ => 0
noncomputable def phiP : ℝ → ℝ → ℝ := fun x _ => 1 + x / 4
noncomputable def p0 : ℝ → ℝ := fun _ => 1 / 2
private theorem H0_form (t z : ℝ) : H0 d425.Am d425.Ap d425.x0 phiM phiP t z = 1 - 2 * z := by
  simp [H0, d425, phiM, phiP, intervalIntegral.integral_const]
  ring
theorem reducedOnSides : ReducedOnSides d425 phiM phiP where
  geometry :=
    { period_pos := by norm_num [d425]
      interface_continuous := continuous_const
      interface_periodic := fun t => rfl
      interface_inside := fun t => by norm_num [d425]
      state_order := by norm_num [d425] }
  continuous_m := fun t => continuous_const.continuousOn
  continuous_p := fun t => (by fun_prop : Continuous fun x : ℝ => 1 + x / 4).continuousOn
  range_m := by
    intro p hp
    have h0 : phiM p.1 p.2 = 0 := rfl
    rw [h0]
    exact ⟨by norm_num [d425], by norm_num [d425]⟩
  range_p := by
    intro p hp
    have h0 : phiP p.1 p.2 = 1 + p.1 / 4 := rfl
    have h1 : p.1 ∈ Icc (0 : ℝ) 1 := by
      rw [d425] at hp
      exact ⟨hp.1, hp.2⟩
    rw [h0]
    simp only [d425]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  periodic_m := fun p hp => rfl
  periodic_p := fun p hp => rfl
  ode_m := by
    intro p hp
    have h0 : phiM p.1 p.2 = 0 := rfl
    have hd : HasDerivAt (fun x : ℝ => phiM x p.2) 0 p.1 := by
      simpa [phiM] using hasDerivAt_const (x := p.1) (c := (0 : ℝ))
    convert hd using 1
    simp [d425, h0]
  ode_p := by
    intro p hp
    have h0 : phiP p.1 p.2 = 1 + p.1 / 4 := rfl
    have hd : HasDerivAt (fun x : ℝ => phiP x p.2) (1 / 4) p.1 := by
      have h : HasDerivAt (fun x : ℝ => 1 + x / 4) (1 / 4) p.1 := by
        simpa using (hasDerivAt_id p.1).div_const (4 : ℝ) |>.const_add (1 : ℝ)
      simpa [phiP] using h
    convert hd using 1
    simp [d425, h0]
  sign_m := by intro p hp; norm_num [d425, phiM]
  sign_p := by intro p hp; norm_num [d425, phiP]
  boundary_m := by intro t; rfl
  boundary_p := by intro t; norm_num [d425, phiP]
  interface_order := by intro t; norm_num [d425, phiM, phiP]
theorem transversality : Transversality d425.Am d425.Ap d425.x0 phiM phiP d425.T p0 where
  periodic := fun t => rfl
  in_interval := by intro t; norm_num [p0, phiM, phiP, d425]
  root := by intro t; rw [H0_form]; norm_num [p0]
  deriv_neg := by
    intro t
    have hfun : (fun z : ℝ => H0 d425.Am d425.Ap d425.x0 phiM phiP t z) = fun z => 1 - 2 * z :=
      funext fun z => H0_form t z
    rw [hfun]
    have hd : HasDerivAt (fun z : ℝ => 1 - 2 * z) (-2) (1 / 2) := by
      have hmul : HasDerivAt (fun z : ℝ => 2 * z) 2 (1 / 2) := by
        simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ)
      have h1 : HasDerivAt (fun z : ℝ => (1 : ℝ) - 2 * z) (0 - 2) (1 / 2) :=
        (hasDerivAt_const (x := (1 / 2 : ℝ)) (c := (1 : ℝ))).sub hmul
      simpa using h1
    have hp0 : p0 t = 1 / 2 := rfl
    rw [hp0, hd.deriv]
    norm_num
  unique := by
    intro q hper hq hroot
    funext t
    have hH : H0 d425.Am d425.Ap d425.x0 phiM phiP t (q t) = 1 - 2 * q t := H0_form t (q t)
    have h0 : 1 - 2 * q t = 0 := by
      rw [← hH]
      exact hroot t
    have hp0 : p0 t = 1 / 2 := rfl
    linarith
theorem phaseCondition : PhaseCondition d425.Am d425.Ap d425.x0 phiM phiP := by
  constructor
  · intro t u hu
    have h0 : phiM (d425.x0 t) t = 0 := rfl
    have hu0 : 0 < u := by rw [h0] at hu; exact hu.1
    have hInt : (∫ s in (phiM (d425.x0 t) t)..u, d425.Am s (d425.x0 t) t 0)
        = (∫ s in (0 : ℝ)..u, (1 : ℝ)) := by
      rw [h0]
      simp [d425]
    rw [hInt, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    linarith
  · intro t u hu
    have h0 : phiP (d425.x0 t) t = 1 := by norm_num [phiP, d425]
    have hu1 : u < 1 := by rw [h0] at hu; exact hu.2
    have hInt : (∫ s in (phiP (d425.x0 t) t)..u, d425.Ap s (d425.x0 t) t 0)
        = (∫ s in (1 : ℝ)..u, (-1 : ℝ)) := by
      rw [h0]
      simp [d425]
    rw [hInt, intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [hu1]
theorem inputs425 : Inputs d425 phiM phiP p0 1 where
  h := reducedOnSides
  hE := by norm_num
  hx := contDiff_const
  hum := contDiff_const
  hup := contDiff_const
  hAm := by unfold full; fun_prop
  sAm := by unfold SliceC3; fun_prop
  pAm := by intro z hz; rfl
  hfm := by unfold full; fun_prop
  sfm := by unfold SliceC3; fun_prop
  pfm := by intro z hz; rfl
  hAp := by unfold full; fun_prop
  sAp := by unfold SliceC3; fun_prop
  pAp := by intro z hz; rfl
  hfp := by unfold full; fun_prop
  sfp := by unfold SliceC3; fun_prop
  pfp := by intro z hz; rfl
  tr := transversality
  ph := phaseCondition
end DiplomPhysical.Pullback.ProtoR65Scratch
