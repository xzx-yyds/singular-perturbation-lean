import SingularPerturbation.SecondOrder.Rev128SecCoeffC3
import SingularPerturbation.SecondOrder.Rev128SecP0C3

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {Qm Qp : Field}
noncomputable def traceBoxCurve (P : EquationData) (φ : Field) (t : ℝ) : (ℝ × (ℝ × ℝ)) × ℝ :=
  ((φ (P.x0 t) t, (P.x0 t, t)), (0 : ℝ))
theorem traceBoxCurve_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (traceBoxCurve P (outer φm φp side)) := by
  have hu : ContDiff ℝ 3 (fun t => outer φm φp side (P.x0 t) t) := outer_trace_contDiff i side
  have hx : ContDiff ℝ 3 (fun t : ℝ => (P.x0 t, t)) := i.hx.prodMk contDiff_id
  exact (hu.prodMk hx).prodMk contDiff_const
theorem traceBoxCurve_mapsTo_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    MapsTo (traceBoxCurve P φm) univ (Kminus P E) := by
  intro t _
  exact ⟨⟨rangeM i t, interface_mem_left i t⟩, ⟨le_rfl, i.hE.le⟩⟩
theorem traceBoxCurve_mapsTo_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    MapsTo (traceBoxCurve P φp) univ (Kplus P E) := by
  intro t _
  exact ⟨⟨rangeP i t, interface_mem_right i t⟩, ⟨le_rfl, i.hE.le⟩⟩
theorem traceS_contDiff_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 2 (fun t => traceS P.Am P.fm P.x0 φm t) := by
  have hcurve : ContDiffOn ℝ 3 (traceBoxCurve P (outer φm φp .minus)) univ :=
    (traceBoxCurve_contDiff i .minus).contDiffOn
  have hcurve2 : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) (traceBoxCurve P (outer φm φp .minus)) univ :=
    ((traceBoxCurve_contDiff i .minus).of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 3)).contDiffOn
  have hmap := traceBoxCurve_mapsTo_minus (φm := φm) i
  have hAon : ContDiffOn ℝ ((3 : ℕ) : ℕ∞ω)
      (fun t => full P.Am (traceBoxCurve P φm t)) univ := by
    have h := (i.hAm4.of_le (by norm_num : ((3 : ℕ) : ℕ∞ω) ≤ 4)).comp hcurve hmap
    simpa only [Function.comp_def, outer] using h
  have hfon : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => full P.fm (traceBoxCurve P φm t)) univ := by
    have h := (i.hfm3.of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 3)).comp hcurve2 hmap
    simpa only [Function.comp_def, outer] using h
  have hA : ContDiff ℝ ((3 : ℕ) : ℕ∞ω) (fun t => full P.Am (traceBoxCurve P φm t)) :=
    contDiffOn_univ.mp hAon
  have hf : ContDiff ℝ ((2 : ℕ) : ℕ∞ω) (fun t => full P.fm (traceBoxCurve P φm t)) :=
    contDiffOn_univ.mp hfon
  have hA2 : ContDiff ℝ ((2 : ℕ) : ℕ∞ω) (fun t => full P.Am (traceBoxCurve P φm t)) :=
    hA.of_le (by norm_num)
  have hne : ∀ t, full P.Am (traceBoxCurve P φm t) ≠ 0 := by
    intro t
    have hpos : full P.Am (traceBoxCurve P φm t) = P.Am (φm (P.x0 t) t) (P.x0 t) t 0 := rfl
    rw [hpos]
    exact ne_of_gt (i.h.sign_m (P.x0 t, t) (interface_mem_left i t))
  have hdiv : ContDiff ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => -(full P.fm (traceBoxCurve P φm t) / full P.Am (traceBoxCurve P φm t))) :=
    (hf.div hA2 hne).neg
  have hfun : (fun t => traceS P.Am P.fm P.x0 φm t)
      = fun t => -(full P.fm (traceBoxCurve P φm t) / full P.Am (traceBoxCurve P φm t)) := by
    funext t
    simp only [traceS, LayerSourceJet.slope, full, traceBoxCurve, neg_div]
  rw [hfun]
  exact hdiv
theorem traceS_contDiff_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 2 (fun t => traceS P.Ap P.fp P.x0 φp t) := by
  have hcurve : ContDiffOn ℝ 3 (traceBoxCurve P (outer φm φp .plus)) univ :=
    (traceBoxCurve_contDiff i .plus).contDiffOn
  have hcurve2 : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) (traceBoxCurve P (outer φm φp .plus)) univ :=
    ((traceBoxCurve_contDiff i .plus).of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 3)).contDiffOn
  have hmap := traceBoxCurve_mapsTo_plus (φm := φm) (p₀ := p₀) i
  have hAon : ContDiffOn ℝ ((3 : ℕ) : ℕ∞ω)
      (fun t => full P.Ap (traceBoxCurve P φp t)) univ := by
    have h := (i.hAp4.of_le (by norm_num : ((3 : ℕ) : ℕ∞ω) ≤ 4)).comp hcurve hmap
    simpa only [Function.comp_def, outer] using h
  have hfon : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => full P.fp (traceBoxCurve P φp t)) univ := by
    have h := (i.hfp3.of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 3)).comp hcurve2 hmap
    simpa only [Function.comp_def, outer] using h
  have hA : ContDiff ℝ ((3 : ℕ) : ℕ∞ω) (fun t => full P.Ap (traceBoxCurve P φp t)) :=
    contDiffOn_univ.mp hAon
  have hf : ContDiff ℝ ((2 : ℕ) : ℕ∞ω) (fun t => full P.fp (traceBoxCurve P φp t)) :=
    contDiffOn_univ.mp hfon
  have hA2 : ContDiff ℝ ((2 : ℕ) : ℕ∞ω) (fun t => full P.Ap (traceBoxCurve P φp t)) :=
    hA.of_le (by norm_num)
  have hne : ∀ t, full P.Ap (traceBoxCurve P φp t) ≠ 0 := by
    intro t
    have hval : full P.Ap (traceBoxCurve P φp t) = P.Ap (φp (P.x0 t) t) (P.x0 t) t 0 := rfl
    rw [hval]
    exact ne_of_lt (i.h.sign_p (P.x0 t, t) (interface_mem_right i t))
  have hdiv : ContDiff ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => -(full P.fp (traceBoxCurve P φp t) / full P.Ap (traceBoxCurve P φp t))) :=
    (hf.div hA2 hne).neg
  have hfun : (fun t => traceS P.Ap P.fp P.x0 φp t)
      = fun t => -(full P.fp (traceBoxCurve P φp t) / full P.Ap (traceBoxCurve P φp t)) := by
    funext t
    simp only [traceS, LayerSourceJet.slope, full, traceBoxCurve, neg_div]
  rw [hfun]
  exact hdiv
noncomputable def levelNum (P : EquationData) (E : ℝ) (φm φp Qm Qp : Field) (t : ℝ) : ℝ :=
  traceS P.Am P.fm P.x0 φm t - traceS P.Ap P.fp P.x0 φp t
    + layerA P.Ap P.x0 φp Qp 0 t * Vp P E φp t
    - layerA P.Am P.x0 φm Qm 0 t * Vm P E φm t
    + massM (Hm P E φm Qm) t + massP (Hp P E φp Qp) t
noncomputable def levelDen (P : EquationData) (φm φp Qm Qp : Field) (t : ℝ) : ℝ :=
  layerA P.Ap P.x0 φp Qp 0 t - layerA P.Am P.x0 φm Qm 0 t
theorem levelDen_nonzero {φm φp Qm Qp : Field} {t : ℝ}
    (hpos : 0 < layerA P.Am P.x0 φm Qm 0 t)
    (hneg : layerA P.Ap P.x0 φp Qp 0 t < 0) :
    levelDen P φm φp Qm Qp t ≠ 0 := by
  simp only [levelDen]
  intro h
  linarith
theorem physicalLevel_eq_div (P : EquationData) (E : ℝ) (φm φp Qm Qp : Field) (t : ℝ) :
    physicalLevel P E φm φp Qm Qp t
      = levelNum P E φm φp Qm Qp t / levelDen P φm φp Qm Qp t := rfl
theorem p1_eq_div (P : EquationData) (E : ℝ) (φm φp Qm Qp : Field) :
    p1 P φm φp Qm Qp E = fun t => levelNum P E φm φp Qm Qp t / levelDen P φm φp Qm Qp t := by
  funext t
  exact physicalLevel_eq_div P E φm φp Qm Qp t
theorem p1_c2_of_parts (P : EquationData) (E : ℝ) (φm φp Qm Qp : Field)
    (hnum : ContDiff ℝ 2 (levelNum P E φm φp Qm Qp))
    (hden : ContDiff ℝ 2 (levelDen P φm φp Qm Qp))
    (hne : ∀ t, levelDen P φm φp Qm Qp t ≠ 0) :
    ContDiff ℝ 2 (p1 P φm φp Qm Qp E) := by
  have h : ContDiff ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => levelNum P E φm φp Qm Qp t / levelDen P φm φp Qm Qp t) := hnum.div hden hne
  have hfun : p1 P φm φp Qm Qp E
      = fun t => levelNum P E φm φp Qm Qp t / levelDen P φm φp Qm Qp t := p1_eq_div P E φm φp Qm Qp
  rw [hfun]
  exact h
theorem boxAnchored_contDiff (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiff ℝ 3 (fun t => (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ)) := by
  have hp : ContDiff ℝ 3 p₀ := contDiff_p0 i
  have hx : ContDiff ℝ 3 (fun t : ℝ => (P.x0 t, t)) := i.hx.prodMk contDiff_id
  exact (hp.prodMk hx).prodMk contDiff_const
theorem p0_mem_state_Icc (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (htube : ∀ t, φm (P.x0 t) t < p₀ t ∧ p₀ t < φp (P.x0 t) t) :
    ∀ t, p₀ t ∈ Icc P.stateLo P.stateHi := by
  intro t
  have h1 : P.stateLo ≤ φm (P.x0 t) t := (rangeM i t).1
  have h2 : φp (P.x0 t) t ≤ P.stateHi := (rangeP i t).2
  exact ⟨le_trans h1 (htube t).1.le, le_trans (htube t).2.le h2⟩
theorem layerA_zero_contDiff_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) {Q : Field}
    (hQ : ∀ t, Q 0 t = p₀ t - φm (P.x0 t) t)
    (htube : ∀ t, φm (P.x0 t) t < p₀ t ∧ p₀ t < φp (P.x0 t) t) :
    ContDiff ℝ 2 (fun t => layerA P.Am P.x0 φm Q 0 t) := by
  have hmem := p0_mem_state_Icc (p₀ := p₀) i htube
  have hmap : MapsTo (fun t => (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ))
      univ (Kminus P E) := by
    intro t _
    exact ⟨⟨hmem t, interface_mem_left i t⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hc : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ)) univ :=
    ((boxAnchored_contDiff (p₀ := p₀) i).of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 3)).contDiffOn
  have hcompOn : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => full P.Am (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ)) univ := by
    have h := (i.hAm4.of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 4)).comp hc hmap
    simpa only [Function.comp_def] using h
  have hcomp : ContDiff ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => full P.Am (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ)) :=
    contDiffOn_univ.mp hcompOn
  have hfun : (fun t => layerA P.Am P.x0 φm Q 0 t)
      = fun t => full P.Am (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ) := by
    funext t
    simp only [layerA, full, hQ t]
    congr 1
    ring
  rw [hfun]
  exact hcomp
theorem layerA_zero_contDiff_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) {Q : Field}
    (hQ : ∀ t, Q 0 t = p₀ t - φp (P.x0 t) t)
    (htube : ∀ t, φm (P.x0 t) t < p₀ t ∧ p₀ t < φp (P.x0 t) t) :
    ContDiff ℝ 2 (fun t => layerA P.Ap P.x0 φp Q 0 t) := by
  have hmem := p0_mem_state_Icc (p₀ := p₀) i htube
  have hmap : MapsTo (fun t => (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ))
      univ (Kplus P E) := by
    intro t _
    exact ⟨⟨hmem t, interface_mem_right i t⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hc : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ)) univ :=
    ((boxAnchored_contDiff (p₀ := p₀) i).of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 3)).contDiffOn
  have hcompOn : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => full P.Ap (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ)) univ := by
    have h := (i.hAp4.of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 4)).comp hc hmap
    simpa only [Function.comp_def] using h
  have hcomp : ContDiff ℝ ((2 : ℕ) : ℕ∞ω)
      (fun t => full P.Ap (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ)) :=
    contDiffOn_univ.mp hcompOn
  have hfun : (fun t => layerA P.Ap P.x0 φp Q 0 t)
      = fun t => full P.Ap (((p₀ t, (P.x0 t, t)), (0 : ℝ)) : (ℝ × (ℝ × ℝ)) × ℝ) := by
    funext t
    simp only [layerA, full, hQ t]
    congr 1
    ring
  rw [hfun]
  exact hcomp
end Rev128SecondOrderBarrier
