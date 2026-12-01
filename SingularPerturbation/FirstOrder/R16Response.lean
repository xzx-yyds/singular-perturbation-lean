import SingularPerturbation.FirstOrder.R12D
import SingularPerturbation.FirstOrder.R15Kernel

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
open DiplomPhysical.Pullback.ProtoR11
open DiplomPhysical.Pullback.ProtoR12
open DiplomPhysical.Pullback.ProtoR13
open DiplomPhysical.Pullback.ProtoR15
namespace DiplomPhysical.Pullback.ProtoR16
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
theorem outwardY_decomp_of (b H : ℝ → ℝ → ℝ) (d : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (hb : ContinuousOn (fun z => b z t) (Ici 0)) :
    outwardY b H d r t
      = d t * kernel (fun z => b z t) 0 r
        + ∫ s in (0:ℝ)..r, kernel (fun z => b z t) s r * tailFlux (fun z => H z t) s :=
  response_duhamel hb (tailFlux (fun z => H z t)) (d t) hr
noncomputable abbrev rightK (P : EquationData) (φp Qp : ℝ → ℝ → ℝ) (s r t : ℝ) : ℝ :=
  kernel (fun z => layerA P.Ap P.x0 φp Qp z t) s r
noncomputable abbrev leftK (P : EquationData) (φm Qm : ℝ → ℝ → ℝ) (s r t : ℝ) : ℝ :=
  kernel (fun z => -layerA P.Am P.x0 φm Qm (-z) t) s r
theorem right_b_continuous (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    ContinuousOn (fun z => layerA P.Ap P.x0 φp Qp z t) (Ici 0) :=
  (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont.comp
    ((continuousOn_id (s := Ici (0:ℝ))).prodMk
      (continuousOn_const (s := Ici (0:ℝ)) (c := t))) (fun _ hz => ⟨hz, trivial⟩)
theorem left_b_continuous (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    ContinuousOn (fun z => -layerA P.Am P.x0 φm Qm (-z) t) (Ici 0) := by
  have hc : ContinuousOn (fun z => layerA P.Am P.x0 φm Qm (-z) t) (Ici 0) := by
    refine (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont.comp
      (f := fun z : ℝ => (-z, t)) ?_ ?_
    · exact (((continuous_neg.comp continuous_id).prodMk continuous_const)).continuousOn
    · intro z hz
      refine ⟨?_, trivial⟩
      have hz0 : 0 ≤ z := hz
      show -z ≤ 0
      linarith
  have hneg := hc.neg
  simpa only [Pi.neg_def] using hneg
theorem outwardY_decomp (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) :
    outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) r t
      = dPlus P φm φp Qm Qp E t * rightK P φp Qp 0 r t
        + ∫ s in (0:ℝ)..r, rightK P φp Qp s r t
            * tailFlux (fun z => Hp P E φp Qp z t) s :=
  outwardY_decomp_of (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) hr t
    (right_b_continuous i q t)
theorem left_outwardY_decomp (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) :
    outwardY (fun z v => -layerA P.Am P.x0 φm Qm (-z) v) (fun z v => Hm P E φm Qm (-z) v)
        (dMinus P φm φp Qm Qp E) r t
      = dMinus P φm φp Qm Qp E t * leftK P φm Qm 0 r t
        + ∫ s in (0:ℝ)..r, leftK P φm Qm s r t
            * tailFlux (fun z => Hm P E φm Qm (-z) t) s :=
  outwardY_decomp_of _ _ (dMinus P φm φp Qm Qp E) hr t (left_b_continuous i q t)
theorem leftY_decomp (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) :
    leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) (-r) t
      = dMinus P φm φp Qm Qp E t * leftK P φm Qm 0 r t
        + ∫ s in (0:ℝ)..r, leftK P φm Qm s r t
            * tailFlux (fun z => Hm P E φm Qm (-z) t) s := by
  show outwardY (fun z v => -layerA P.Am P.x0 φm Qm (-z) v)
      (fun z v => Hm P E φm Qm (-z) v) (dMinus P φm φp Qm Qp E) (-(-r)) t = _
  rw [neg_neg]
  exact left_outwardY_decomp i q hr t
theorem right_dK_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (fun t' => dPlus P φm φp Qm Qp E t' * rightK P φp Qp 0 r t')
      ((physSlope P φm φp Qm Qp E t - dVp P E φp t) * rightK P φp Qp 0 r t
        + dPlus P φm φp Qm Qp E t
            * (rightK P φp Qp 0 r t
                * ∫ z in (0:ℝ)..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)) t := by
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  have hd := dPlus_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t
  have hcont0 : ContinuousOn (Function.uncurry (layerA P.Ap P.x0 φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hcont : ContinuousOn (Function.uncurry (fun z v => layerA P.Ap P.x0 φp Qp z v))
      (uIcc 0 r ×ˢ univ) := by
    refine hcont0.mono (fun p hp => ⟨?_, hp.2⟩)
    have hp1 : p.1 ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hp.1
    exact hp1.1
  have hder : ∀ z u, z ∈ uIcc 0 r →
      HasDerivAt (fun v => layerA P.Ap P.x0 φp Qp z v)
        (deriv (fun v => layerA P.Ap P.x0 φp Qp z v) u) u := by
    intro z u hz
    have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
    have h := layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) i q z u hz'.1
    simpa only [h.deriv] using h
  have hbd : ∀ u z, z ∈ uIcc 0 r →
      |deriv (fun v => layerA P.Ap P.x0 φp Qp z v) u| ≤ K5 := by
    intro u z hz
    have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
    rw [(layerA_right_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
      i q z u hz'.1).deriv]
    exact (hdir u).2 z hz'.1
  exact hd.mul (kernel_hasDerivAt (b := fun z v => layerA P.Ap P.x0 φp Qp z v) (s := 0) (r := r)
    (B' := K5) hr hcont hder hbd t)
theorem left_dK_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (fun t' => dMinus P φm φp Qm Qp E t' * leftK P φm Qm 0 r t')
      ((physSlope P φm φp Qm Qp E t - dVm P E φm t) * leftK P φm Qm 0 r t
        + dMinus P φm φp Qm Qp E t
            * (leftK P φm Qm 0 r t
                * ∫ z in (0:ℝ)..r, deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) t)) t := by
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  have hd := dMinus_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q t
  have hcont0 : ContinuousOn (Function.uncurry (layerA P.Am P.x0 φm Qm)) (Iic 0 ×ˢ univ) :=
    (left_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  have hcont : ContinuousOn (Function.uncurry (fun z v => -layerA P.Am P.x0 φm Qm (-z) v))
      (uIcc 0 r ×ˢ univ) := by
    refine (hcont0.comp (f := fun p : ℝ × ℝ => (-p.1, p.2))
      ((continuous_fst.neg).prodMk continuous_snd).continuousOn ?_).neg
    intro p hp
    have hp1 : p.1 ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hp.1
    exact ⟨show -p.1 ≤ 0 by linarith [hp1.1], hp.2⟩
  have hder : ∀ z u, z ∈ uIcc 0 r →
      HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) u) u := by
    intro z u hz
    have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
    have hneg : HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) u + deriv (Qm (-z)) u), deriv P.x0 u, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 u) u + Qm (-z) u), P.x0 u, u), (0 : ℝ)))) u := by
      have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i q (-z) u (by linarith [hz'.1])).neg
      convert h using 1
    simpa only [hneg.deriv] using hneg
  have hbd : ∀ u z, z ∈ uIcc 0 r →
      |deriv (fun v => -layerA P.Am P.x0 φm Qm (-z) v) u| ≤ K5 := by
    intro u z hz
    have hz' : z ∈ Icc 0 r := by simpa only [uIcc_of_le hr] using hz
    have hneg : HasDerivAt (fun v => -layerA P.Am P.x0 φm Qm (-z) v)
        (-(direction (box P.stateLo P.stateHi E (leftClosed P.x0)) (full P.Am)
          (((deriv (fun s => φm (P.x0 s) s) u + deriv (Qm (-z)) u), deriv P.x0 u, (1 : ℝ)), (0 : ℝ))
          (((φm (P.x0 u) u + Qm (-z) u), P.x0 u, u), (0 : ℝ)))) u := by
      have h := (layerA_left_hasDerivAt_time (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
        (E := E) i q (-z) u (by linarith [hz'.1])).neg
      convert h using 1
    rw [hneg.deriv, abs_neg]
    exact (hdir u).1 (-z) (by linarith [hz'.1])
  exact hd.mul (kernel_hasDerivAt (b := fun z v => -layerA P.Am P.x0 φm Qm (-z) v)
    (s := 0) (r := r) (B' := K5) hr hcont hder hbd t)
theorem outwardY_zero (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp) (dPlus P φm φp Qm Qp E) 0 t
      = dPlus P φm φp Qm Qp E t := by
  rw [outwardY_decomp i q le_rfl t]
  simp only [rightK, kernel, intervalIntegral.integral_same, Real.exp_zero, mul_one, add_zero]
theorem leftY_zero (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) (t : ℝ) :
    leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm) (dMinus P φm φp Qm Qp E) 0 t
      = dMinus P φm φp Qm Qp E t := by
  show outwardY (fun z v => -layerA P.Am P.x0 φm Qm (-z) v)
    (fun z v => Hm P E φm Qm (-z) v) (dMinus P φm φp Qm Qp E) (-(0:ℝ)) t = _
  rw [neg_zero]
  rw [left_outwardY_decomp i q le_rfl t]
  simp only [leftK, kernel, intervalIntegral.integral_same, Real.exp_zero, mul_one, add_zero]
theorem outwardY_zero_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) :
    HasDerivAt (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) 0 t') (physSlope P φm φp Qm Qp E t - dVp P E φp t) t := by
  have h := right_dK_hasDerivAt i q (r := 0) le_rfl t
  have hfun : (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
      (dPlus P φm φp Qm Qp E) 0 t')
      = (fun t' => dPlus P φm φp Qm Qp E t' * rightK P φp Qp 0 0 t') := by
    funext t'
    rw [outwardY_zero i q t']
    simp only [rightK, kernel, intervalIntegral.integral_same, Real.exp_zero, mul_one]
  rw [hfun]
  convert h using 1
  simp only [rightK, kernel, intervalIntegral.integral_same, Real.exp_zero, mul_one, mul_zero,
    add_zero]
theorem leftY_zero_hasDerivAt (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp)
    (t : ℝ) :
    HasDerivAt (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) 0 t') (physSlope P φm φp Qm Qp E t - dVm P E φm t) t := by
  have h := left_dK_hasDerivAt i q (r := 0) le_rfl t
  have hfun : (fun t' => leftY (layerA P.Am P.x0 φm Qm) (Hm P E φm Qm)
      (dMinus P φm φp Qm Qp E) 0 t')
      = (fun t' => dMinus P φm φp Qm Qp E t' * leftK P φm Qm 0 0 t') := by
    funext t'
    rw [leftY_zero i q t']
    simp only [leftK, kernel, intervalIntegral.integral_same, Real.exp_zero, mul_one]
  rw [hfun]
  convert h using 1
  simp only [leftK, kernel, intervalIntegral.integral_same, Real.exp_zero, mul_one, mul_zero,
    add_zero]
end DiplomPhysical.Pullback.ProtoR16
