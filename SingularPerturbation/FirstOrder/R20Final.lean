import SingularPerturbation.FirstOrder.R19Conv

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
open DiplomPhysical.Pullback.ProtoR13
open DiplomPhysical.Pullback.ProtoR15
open DiplomPhysical.Pullback.ProtoR16
open DiplomPhysical.Pullback.ProtoR17
open DiplomPhysical.Pullback.ProtoR17b
open DiplomPhysical.Pullback.ProtoR17e
open DiplomPhysical.Pullback.ProtoR18
open DiplomPhysical.Pullback.ProtoR19
namespace DiplomPhysical.Pullback.ProtoR20
variable {P : EquationData} {φm φp Qm Qp : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ} {E : ℝ}
set_option maxHeartbeats 8000000 in
theorem right_uniform_decay (i : Inputs P φm φp p₀ E) (q : Fixed P φm φp p₀ Qm Qp) :
    ∃ C > 0, ∃ lam > 0, ∀ r : ℝ, 0 ≤ r → ∀ t,
      |deriv (fun t' => outwardY (layerA P.Ap P.x0 φp Qp) (Hp P E φp Qp)
        (dPlus P φm φp Qm Qp E) r t') t|
        ≤ C * Real.exp (-lam * r) := by
  obtain ⟨K5, hK5, hdir⟩ := layerA_direction_bound (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
    (E := E) i q
  obtain ⟨Mp, hMp, bMp⟩ := phase_bound (F := fun y t => P.Ap y (P.x0 t) t 0)
    (l := P.stateLo) (r := P.stateHi) (T := P.T) i.h.geometry.period_pos
    (sampled_Ap_c3 i).continuousOn (by
      intro y hy t'
      show P.Ap y (P.x0 (t' + P.T)) (t' + P.T) 0 = P.Ap y (P.x0 t') t' 0
      rw [i.h.geometry.interface_periodic t']
      exact i.ip.2 y hy t')
  obtain ⟨R, hR, μ0, hμ0, sgn⟩ := physical_tail_sign i.h i.hx i.sAm i.sfm i.hum i.sAp i.sfp i.hup
    i.ip.1 i.ip.2 i.tr i.ph
  obtain ⟨Ck, hCk, μk, hμk, hKbd⟩ := right_kernel_deriv_bound (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨D0, hD0, bd0⟩ := dPlus_abs_bound (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q
  obtain ⟨D1, hD1, bd1⟩ := dPlus_deriv_abs_bound (P := P) (φm := φm) (φp := φp) (Qm := Qm)
    (Qp := Qp) (p₀ := p₀) (E := E) i q
  obtain ⟨A, hA, lam0, hlam0, hint⟩ := right_integral_decay (P := P) (φm := φm) (φp := φp)
    (Qm := Qm) (Qp := Qp) (p₀ := p₀) (E := E) i q
  set Ck0 : ℝ := Real.exp ((Mp + μ0) * R) with hCk0
  set lam : ℝ := min lam0 (min μ0 (μk / 2)) with hlamdef
  have hlampos : 0 < lam := by
    rw [hlamdef]; exact lt_min hlam0 (lt_min hμ0 (by linarith))
  have hlam_lam0 : lam ≤ lam0 := (min_le_left _ _)
  have hlamμ0 : lam ≤ μ0 := (min_le_right _ _).trans (min_le_left _ _)
  have hlamμk : lam ≤ μk / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcap : ∀ t' z, 0 ≤ z → layerA P.Ap P.x0 φp Qp z t' ≤ Mp := by
    intro t' z hz
    obtain ⟨hz1, hz2⟩ := (q.R t').amplitude z hz
    have hpr := i.tr.in_interval t'
    have hrm := i.h.range_m (P.x0 t', t') ⟨(i.h.geometry.interface_inside t').1.le, le_rfl⟩
    have hrp := i.h.range_p (P.x0 t', t') ⟨le_rfl, (i.h.geometry.interface_inside t').2.le⟩
    have hstate : φp (P.x0 t') t' + Qp z t' ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hpr.1, hrm.1, hz1], by linarith [hz2, hrp.2]⟩
    exact (le_abs_self _).trans (bMp _ hstate t')
  have htail : ∀ t' z, R ≤ z → layerA P.Ap P.x0 φp Qp z t' ≤ -μ0 :=
    fun t' z hz => (sgn t' (fun x => Qm x t') (fun x => Qp x t') (q.L t') (q.R t')).2 z hz
  have hbj : ContinuousOn (Function.uncurry (layerA P.Ap P.x0 φp Qp)) (Ici 0 ×ˢ univ) :=
    (right_facts (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q).coeff.cont
  refine ⟨D1 * Ck0 + D0 * (Ck * (1 + 2 / μk)) + A + 1, by positivity, lam, hlampos, fun r hr t => ?_⟩
  have hderiv := right_response_hasDerivAt (P := P) (φm := φm) (φp := φp) (Qm := Qm) (Qp := Qp)
    (p₀ := p₀) (E := E) i q hr t
  rw [hderiv.deriv]

  have hA1 : |(physSlope P φm φp Qm Qp E t - dVp P E φp t) * rightK P φp Qp 0 r t|
      ≤ D1 * Ck0 * Real.exp (-lam * r) := by
    rw [abs_mul]
    have hbcont : ContinuousOn (fun z => layerA P.Ap P.x0 φp Qp z t) (Ici 0) :=
      hbj.comp ((continuousOn_id (s := Ici (0:ℝ))).prodMk
        (continuousOn_const (s := Ici (0:ℝ)) (c := t))) (fun _ hz => ⟨hz, trivial⟩)
    have hK := kernel_bound hbcont hMp hμ0.le hR.le (fun z hz => hcap t z hz)
      (fun z hz => htail t z hz) le_rfl hr
    have hK' : |rightK P φp Qp 0 r t| ≤ Ck0 * Real.exp (-lam * r) := by
      simp only [sub_zero] at hK
      have he : Real.exp (-μ0 * r) ≤ Real.exp (-lam * r) := by
        apply Real.exp_le_exp.mpr
        have h1 := neg_le_neg (mul_le_mul_of_nonneg_right hlamμ0 hr)
        simpa only [neg_mul] using h1
      have hpos : 0 ≤ rightK P φp Qp 0 r t := (Real.exp_pos _).le
      rw [abs_of_nonneg hpos, hCk0]
      exact hK.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    calc |physSlope P φm φp Qm Qp E t - dVp P E φp t| * |rightK P φp Qp 0 r t|
        ≤ D1 * (Ck0 * Real.exp (-lam * r)) := mul_le_mul (bd1 t) hK' (abs_nonneg _) hD1
      _ = D1 * Ck0 * Real.exp (-lam * r) := by ring
  have hA2 : |dPlus P φm φp Qm Qp E t * (rightK P φp Qp 0 r t
      * ∫ z in (0:ℝ)..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)|
      ≤ D0 * (Ck * (1 + 2 / μk)) * Real.exp (-lam * r) := by
    have hKt0 : HasDerivAt (fun t'' => rightK P φp Qp 0 r t'')
        (rightK P φp Qp 0 r t * ∫ z in (0:ℝ)..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t) t :=
      right_kernel_hasDerivAt (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i q
        (s := 0) (r := r) le_rfl hr t
    have h := hKbd 0 r le_rfl hr t
    rw [hKt0.deriv] at h
    simp only [sub_zero] at h
    have habs := absorb_linear hμk r
    have hle : r * Real.exp (-μk * r) ≤ (1 + 2 / μk) * Real.exp (-(μk / 2) * r) := by
      have h1 : r * Real.exp (-μk * r) ≤ (1 + |r|) * Real.exp (-μk * |r|) := by
        rw [abs_of_nonneg hr]
        nlinarith [Real.exp_pos (-μk * r), hr]
      calc r * Real.exp (-μk * r) ≤ (1 + |r|) * Real.exp (-μk * |r|) := h1
        _ ≤ (1 + 2 / μk) * Real.exp (-(μk / 2) * |r|) := habs
        _ = (1 + 2 / μk) * Real.exp (-(μk / 2) * r) := by rw [abs_of_nonneg hr]
    have hKt : |rightK P φp Qp 0 r t * ∫ z in (0:ℝ)..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t|
        ≤ Ck * (1 + 2 / μk) * Real.exp (-lam * r) := by
      have h2 : Ck * r * Real.exp (-μk * r) ≤ Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * r) := by
        calc Ck * r * Real.exp (-μk * r) = Ck * (r * Real.exp (-μk * r)) := by ring
          _ ≤ Ck * ((1 + 2 / μk) * Real.exp (-(μk / 2) * r)) :=
              mul_le_mul_of_nonneg_left hle hCk.le
          _ = Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * r) := by ring
      have h3 : Ck * (1 + 2 / μk) * Real.exp (-(μk / 2) * r)
          ≤ Ck * (1 + 2 / μk) * Real.exp (-lam * r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have h1 := neg_le_neg (mul_le_mul_of_nonneg_right hlamμk hr)
        simpa only [neg_mul] using h1
      exact (h.trans h2).trans h3
    rw [abs_mul]
    calc |dPlus P φm φp Qm Qp E t| * |rightK P φp Qp 0 r t
            * ∫ z in (0:ℝ)..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t|
        ≤ D0 * ((Ck * (1 + 2 / μk)) * Real.exp (-lam * r)) :=
          mul_le_mul (bd0 t) hKt (abs_nonneg _) hD0
      _ = D0 * (Ck * (1 + 2 / μk)) * Real.exp (-lam * r) := by ring
  have hA3 : |∫ s in (0:ℝ)..r,
        (rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
            * tailFlux (fun z => Hp P E φp Qp z t) s
          + rightK P φp Qp s r t
              * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t))|
      ≤ A * Real.exp (-lam * r) := by
    have he : Real.exp (-lam0 * r) ≤ Real.exp (-lam * r) := by
      apply Real.exp_le_exp.mpr; nlinarith [hr, hlam_lam0]
    exact (hint r hr t).trans (mul_le_mul_of_nonneg_left he hA.le)
  have hsum : |((physSlope P φm φp Qm Qp E t - dVp P E φp t) * rightK P φp Qp 0 r t
        + dPlus P φm φp Qm Qp E t * (rightK P φp Qp 0 r t
            * ∫ z in (0:ℝ)..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t))
      + ∫ s in (0:ℝ)..r,
          (rightK P φp Qp s r t * ∫ z in s..r, deriv (fun v => layerA P.Ap P.x0 φp Qp z v) t)
              * tailFlux (fun z => Hp P E φp Qp z t) s
            + rightK P φp Qp s r t
                * (-(∫ x in Ioi s, deriv (fun v => Hp P E φp Qp x v) t))|
      ≤ D1 * Ck0 * Real.exp (-lam * r) + D0 * (Ck * (1 + 2 / μk)) * Real.exp (-lam * r)
        + A * Real.exp (-lam * r) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hA3)
    exact (abs_add_le _ _).trans (add_le_add hA1 hA2)
  have hfin : D1 * Ck0 * Real.exp (-lam * r) + D0 * (Ck * (1 + 2 / μk)) * Real.exp (-lam * r)
      + A * Real.exp (-lam * r)
      ≤ (D1 * Ck0 + D0 * (Ck * (1 + 2 / μk)) + A + 1) * Real.exp (-lam * r) := by
    have he : 0 < Real.exp (-lam * r) := Real.exp_pos _
    nlinarith [he]
  exact hsum.trans hfin
end DiplomPhysical.Pullback.ProtoR20
