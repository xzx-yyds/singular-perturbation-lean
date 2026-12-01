import SingularPerturbation.SecondOrder.Rev128SecQ2SourceC1

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.Pullback.JointVariation
open DiplomPhysical.Pullback.SideJets
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side} {r : ℝ}
def zT (T : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (z.1, (z.2.1 + T, z.2.2))
def boxShift (T : ℝ) : ((ℝ × ℝ × ℝ) × ℝ) := ((0, ((0 : ℝ), T)), (0 : ℝ))
theorem boxT_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    boxT P E side (t + P.T) = boxT P E side t := by
  have hx := i.h.geometry.interface_periodic t
  simp only [boxT, sideInterval, hx]
theorem asl_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) {t u x e : ℝ}
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) (he : e ∈ Icc 0 E) :
    asl P side (t + P.T) ((u, x), e) = asl P side t ((u, x), e) := by
  have hd : (x, t) ∈ sideDomain P side := by
    have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact hmem
  have hpt : ((u, (x, t)), e) ∈ box P.stateLo P.stateHi E (sideDomain P side) :=
    ⟨⟨hu, hd⟩, he⟩
  have hT : sideA P side u x (t + P.T) e = sideA P side u x t e := by
    cases side with
    | minus => exact i.toInputs.pAm ((u, (x, t)), e) hpt
    | plus => exact i.toInputs.pAp ((u, (x, t)), e) hpt
  simp only [asl]
  exact hT
theorem fsl_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) {t u x e : ℝ}
    (hu : u ∈ Icc P.stateLo P.stateHi) (hx : x ∈ sideInterval P side t) (he : e ∈ Icc 0 E) :
    fsl P side (t + P.T) ((u, x), e) = fsl P side t ((u, x), e) := by
  have hd : (x, t) ∈ sideDomain P side := by
    have hmem : x ∈ {y : ℝ | (y, t) ∈ sideDomain P side} := by
      rw [slice_set_eq_sideInterval (P := P) (side := side) t]
      exact hx
    exact hmem
  have hpt : ((u, (x, t)), e) ∈ box P.stateLo P.stateHi E (sideDomain P side) :=
    ⟨⟨hu, hd⟩, he⟩
  have hT : sideF P side u x (t + P.T) e = sideF P side u x t e := by
    cases side with
    | minus => exact i.toInputs.pfm ((u, (x, t)), e) hpt
    | plus => exact i.toInputs.pfp ((u, (x, t)), e) hpt
  simp only [fsl]
  exact hT
theorem dirc_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (v : (ℝ × ℝ) × ℝ)
    {t : ℝ} {q : (ℝ × ℝ) × ℝ} (hq : q ∈ boxT P E side t) :
    dirc P E side (t + P.T) (asl P side (t + P.T)) v q
      = dirc P E side t (asl P side t) v q := by
  have hset : boxT P E side (t + P.T) = boxT P E side t := boxT_periodic (P := P) (E := E)
    (side := side) i t
  show direction (boxT P E side (t + P.T)) (asl P side (t + P.T)) v q
      = direction (boxT P E side t) (asl P side t) v q
  rw [hset]
  have hclm : fderivWithin ℝ (asl P side (t + P.T)) (boxT P E side t) q
      = fderivWithin ℝ (asl P side t) (boxT P E side t) q :=
    fderivWithin_congr' (fun q'' hq'' =>
      asl_periodic (P := P) (side := side) (E := E) i hq''.1.1 hq''.1.2 hq''.2) hq
  simp only [direction, hclm]
theorem fdirc_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (v : (ℝ × ℝ) × ℝ)
    {t : ℝ} {q : (ℝ × ℝ) × ℝ} (hq : q ∈ boxT P E side t) :
    fdirc P E side (t + P.T) v q = fdirc P E side t v q := by
  have hset : boxT P E side (t + P.T) = boxT P E side t := boxT_periodic (P := P) (E := E)
    (side := side) i t
  show direction (boxT P E side (t + P.T)) (fsl P side (t + P.T)) v q
      = direction (boxT P E side t) (fsl P side t) v q
  rw [hset]
  have hclm : fderivWithin ℝ (fsl P side (t + P.T)) (boxT P E side t) q
      = fderivWithin ℝ (fsl P side t) (boxT P E side t) q :=
    fderivWithin_congr' (fun q'' hq'' =>
      fsl_periodic (P := P) (side := side) (E := E) i hq''.1.1 hq''.1.2 hq''.2) hq
  simp only [direction, hclm]
theorem coefBox_shift_mem (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ p : (ℝ × ℝ × ℝ) × ℝ, p + boxShift P.T ∈ coefBox P E side ↔ p ∈ coefBox P E side := by
  rintro ⟨⟨u, x, t⟩, e⟩
  have hx := i.h.geometry.interface_periodic t
  cases side with
  | minus =>
    simp only [coefBox, box, boxShift, sideDomain, leftClosed, Prod.mk_add_mk, add_zero,
      zero_add, mem_prod, mem_Icc, mem_ofPred_eq, hx]
  | plus =>
    simp only [coefBox, box, boxShift, sideDomain, rightClosed, Prod.mk_add_mk, add_zero,
      zero_add, mem_prod, mem_Icc, mem_ofPred_eq, hx]
theorem fullA_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ p ∈ coefBox P E side, full (sideA P side) (p + boxShift P.T) = full (sideA P side) p := by
  rintro ⟨⟨u, x, t⟩, e⟩ hp
  have hmem : ((u, (x, t)), e) ∈ box P.stateLo P.stateHi E (sideDomain P side) := hp
  have hT : sideA P side u x (t + P.T) e = sideA P side u x t e := by
    cases side with
    | minus => exact i.toInputs.pAm ((u, (x, t)), e) hmem
    | plus => exact i.toInputs.pAp ((u, (x, t)), e) hmem
  simp only [full, boxShift, Prod.mk_add_mk, add_zero, zero_add]
  exact hT
theorem fullF_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ p ∈ coefBox P E side, full (sideF P side) (p + boxShift P.T) = full (sideF P side) p := by
  rintro ⟨⟨u, x, t⟩, e⟩ hp
  have hmem : ((u, (x, t)), e) ∈ box P.stateLo P.stateHi E (sideDomain P side) := hp
  have hT : sideF P side u x (t + P.T) e = sideF P side u x t e := by
    cases side with
    | minus => exact i.toInputs.pfm ((u, (x, t)), e) hmem
    | plus => exact i.toInputs.pfp ((u, (x, t)), e) hmem
  simp only [full, boxShift, Prod.mk_add_mk, add_zero, zero_add]
  exact hT
theorem traceBoxCurve_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    traceBoxCurve P (outer φm φp side) (t + P.T)
      = traceBoxCurve P (outer φm φp side) t + boxShift P.T := by
  have hx := i.h.geometry.interface_periodic t
  have he := outer_trace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side t
  simp only [traceBoxCurve, boxShift, Prod.mk_add_mk, add_zero, zero_add]
  rw [he, hx]
theorem traceBoxCurve_mem_coefBox (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    traceBoxCurve P (outer φm φp side) t ∈ coefBox P E side := by
  cases side with
  | minus => exact traceBoxCurve_mapsTo_minus (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i trivial
  | plus => exact traceBoxCurve_mapsTo_plus (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i trivial
theorem iface_dir_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (v : (ℝ × ℝ × ℝ) × ℝ) (t : ℝ) :
    direction (coefBox P E side) (full (sideA P side)) v
        (traceBoxCurve P (outer φm φp side) (t + P.T))
      = direction (coefBox P E side) (full (sideA P side)) v
          (traceBoxCurve P (outer φm φp side) t) := by
  rw [traceBoxCurve_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t]
  exact direction_shift (coefBox_shift_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i) (fullA_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
    v _ (traceBoxCurve_mem_coefBox (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t)
theorem iface_dirF_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (v : (ℝ × ℝ × ℝ) × ℝ) (t : ℝ) :
    direction (coefBox P E side) (full (sideF P side)) v
        (traceBoxCurve P (outer φm φp side) (t + P.T))
      = direction (coefBox P E side) (full (sideF P side)) v
          (traceBoxCurve P (outer φm φp side) t) := by
  rw [traceBoxCurve_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i t]
  exact direction_shift (coefBox_shift_mem (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i) (fullF_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
    v _ (traceBoxCurve_mem_coefBox (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t)
theorem base3_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) (z : ℝ × (ℝ × ℝ))
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    base3 P φm φp D side z.1 (z.2.1 + P.T) z.2.2 = base3 P φm φp D side z.1 z.2.1 z.2.2 := by
  have he := outer_trace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side z.2.1
  have hx := i.h.geometry.interface_periodic z.2.1
  have hq := hQ0per z.1 z.2.1 z.2.2 hξz hpz
  simp only [base3]
  rw [he, hx, hq]
theorem dirc2_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (v1 v2 : (ℝ × ℝ) × ℝ)
    {t : ℝ} {q : (ℝ × ℝ) × ℝ} (hq : q ∈ boxT P E side t) :
    dirc P E side (t + P.T) (dirc P E side (t + P.T) (asl P side (t + P.T)) v1) v2 q
      = dirc P E side t (dirc P E side t (asl P side t) v1) v2 q := by
  have hset : boxT P E side (t + P.T) = boxT P E side t := boxT_periodic (P := P) (E := E)
    (side := side) i t
  show direction (boxT P E side (t + P.T))
      (dirc P E side (t + P.T) (asl P side (t + P.T)) v1) v2 q
    = direction (boxT P E side t) (dirc P E side t (asl P side t) v1) v2 q
  rw [hset]
  have hclm : fderivWithin ℝ (dirc P E side (t + P.T) (asl P side (t + P.T)) v1)
        (boxT P E side t) q
      = fderivWithin ℝ (dirc P E side t (asl P side t) v1) (boxT P E side t) q :=
    fderivWithin_congr' (fun q'' hq'' => dirc_periodic (P := P) (E := E) (side := side) i v1 hq'') hq
  simp only [direction, hclm]
theorem A0f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    A0f P φm φp D side (zT P.T z) = A0f P φm φp D side z := by
  simp only [A0f, zT]
  rw [base3_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per z hξz hpz]
  exact asl_periodic (P := P) (side := side) (E := E) i hq.1.1 hq.1.2 hq.2
theorem A02f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    A02f P φm φp D side E (zT P.T z) = A02f P φm φp D side E z := by
  simp only [A02f, zT]
  rw [base3_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per z hξz hpz]
  exact dirc_periodic (P := P) (E := E) (side := side) i ((1, 0), 0) hq
theorem A12f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    A12f P φm φp D side E (zT P.T z) = A12f P φm φp D side E z := by
  simp only [A12f, zT]
  rw [base3_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per z hξz hpz]
  exact dirc_periodic (P := P) (E := E) (side := side) i ((0, 1), 0) hq
theorem Ae2f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Ae2f P φm φp D side E (zT P.T z) = Ae2f P φm φp D side E z := by
  simp only [Ae2f, zT]
  rw [base3_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per z hξz hpz]
  exact dirc_periodic (P := P) (E := E) (side := side) i ((0, 0), 1) hq
theorem A22f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r)
    (v1 v2 : (ℝ × ℝ) × ℝ) :
    A22f P φm φp D side E v1 v2 (zT P.T z) = A22f P φm φp D side E v1 v2 z := by
  simp only [A22f, zT]
  rw [base3_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per z hξz hpz]
  exact dirc2_periodic (P := P) (E := E) (side := side) i v1 v2 hq
theorem fu2f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    fu2f P φm φp D side E (zT P.T z) = fu2f P φm φp D side E z := by
  simp only [fu2f, zT]
  rw [base3_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per z hξz hpz]
  exact fdirc_periodic (P := P) (E := E) (side := side) i ((1, 0), 0) hq
theorem fx2f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    fx2f P φm φp D side E (zT P.T z) = fx2f P φm φp D side E z := by
  simp only [fx2f, zT]
  rw [base3_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per z hξz hpz]
  exact fdirc_periodic (P := P) (E := E) (side := side) i ((0, 1), 0) hq
theorem fe2f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    fe2f P φm φp D side E (zT P.T z) = fe2f P φm φp D side E z := by
  simp only [fe2f, zT]
  rw [base3_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per z hξz hpz]
  exact fdirc_periodic (P := P) (E := E) (side := side) i ((0, 0), 1) hq
theorem Abarf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    Abarf P φm φp side (zT P.T z) = Abarf P φm φp side z := by
  simp only [Abarf, zT]
  rw [traceBoxCurve_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i z.2.1]
  exact fullA_shift (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i _
    (traceBoxCurve_mem_coefBox (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z.2.1)
theorem Abaruf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    Abaruf P φm φp side E (zT P.T z) = Abaruf P φm φp side E z := by
  simp only [Abaruf, zT]
  exact iface_dir_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    ((1, 0, 0), 0) z.2.1
theorem Abarxf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    Abarxf P φm φp side E (zT P.T z) = Abarxf P φm φp side E z := by
  simp only [Abarxf, zT]
  exact iface_dir_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    ((0, 1, 0), 0) z.2.1
theorem Abaref_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    Abaref P φm φp side E (zT P.T z) = Abaref P φm φp side E z := by
  simp only [Abaref, zT]
  exact iface_dir_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    ((0, 0, 0), 1) z.2.1
theorem fbaruf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    fbaruf P φm φp side E (zT P.T z) = fbaruf P φm φp side E z := by
  simp only [fbaruf, zT]
  exact iface_dirF_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    ((1, 0, 0), 0) z.2.1
theorem fbarxf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    fbarxf P φm φp side E (zT P.T z) = fbarxf P φm φp side E z := by
  simp only [fbarxf, zT]
  exact iface_dirF_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    ((0, 1, 0), 0) z.2.1
theorem fbaref_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    fbaref P φm φp side E (zT P.T z) = fbaref P φm φp side E z := by
  simp only [fbaref, zT]
  exact iface_dirF_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    ((0, 0, 0), 1) z.2.1
theorem hTrace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    hTrace P φm φp side (t + P.T) = hTrace P φm φp side t := by
  rw [hTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i (t + P.T),
    hTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t]
  have hx := i.h.geometry.interface_periodic t
  have hset : sideInterval P side (t + P.T) = sideInterval P side t := by
    simp only [sideInterval, hx]
  have hxt : P.x0 t ∈ sideInterval P side t :=
    x0_mem_sideInterval (i.h.geometry.interface_inside t)
  have hEqOn : Set.EqOn (fun y : ℝ => outer φm φp side y (t + P.T))
      (fun y : ℝ => outer φm φp side y t) (sideInterval P side t) := by
    intro y hy
    have hd : (y, t) ∈ sideDomain P side := by
      have hmem : y ∈ {z : ℝ | (z, t) ∈ sideDomain P side} := by
        rw [slice_set_eq_sideInterval (P := P) (side := side) t]
        exact hy
      exact hmem
    cases side with
    | minus => exact i.h.periodic_m (y, t) hd
    | plus => exact i.h.periodic_p (y, t) hd
  simp only [sideDx]
  rw [hset, hx]
  exact derivWithin_congr hEqOn (hEqOn hxt)
theorem tauTrace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    tauTrace P φm φp side (t + P.T) = tauTrace P φm φp side t := by
  rw [tauTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i (t + P.T),
    tauTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t]
  have h1 : deriv (fun σ => outer φm φp side (P.x0 σ) σ) (t + P.T)
      = deriv (fun σ => outer φm φp side (P.x0 σ) σ) t :=
    periodic_deriv (fun s =>
      outer_trace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side s) t
  have h2 : deriv P.x0 (t + P.T) = deriv P.x0 t :=
    periodic_deriv i.h.geometry.interface_periodic t
  have h3 := hTrace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t
  rw [h1, h2, ← hTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i (t + P.T),
    ← hTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t, h3]
theorem hf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    hf P φm φp side (zT P.T z) = hf P φm φp side z :=
  hTrace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z.2.1
theorem cf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    cf P (zT P.T z) = cf P z :=
  periodic_deriv i.h.geometry.interface_periodic z.2.1
theorem rhof_periodic {hp0per : Function.Periodic p₀ P.T} (z : ℝ × (ℝ × ℝ)) :
    rhof p₀ (zT P.T z) = rhof p₀ z :=
  periodic_deriv hp0per z.2.1
theorem vf_periodic {D : Pieces} (hO2per : ∀ t,
    D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t)
    (z : ℝ × (ℝ × ℝ)) : vf P D side (zT P.T z) = vf P D side z :=
  hO2per z.2.1
theorem wTrace_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    wTrace P φm φp E side (t + P.T) = wTrace P φm φp E side t := by
  cases side with
  | minus =>
    obtain ⟨-, hper, -, -⟩ := DiplomPhysical.Pullback.RegularData.left_correction (P := P)
      (φm := φm) (φp := φp) (E := E) i.toInputs.h i.toInputs.hE
      (i.toInputs.hx.of_le (by norm_num)) (i.toInputs.hum.of_le (by norm_num))
      i.toInputs.hAm i.toInputs.hfm i.toInputs.pAm i.toInputs.pfm
    simpa only [wTrace, regular1, DiplomPhysical.Pullback.ProtoR23.regM] using hper t
  | plus =>
    obtain ⟨-, hper, -, -⟩ := DiplomPhysical.Pullback.RegularData.right_correction (P := P)
      (φm := φm) (φp := φp) (E := E) i.toInputs.h i.toInputs.hE
      (i.toInputs.hx.of_le (by norm_num)) (i.toInputs.hup.of_le (by norm_num))
      i.toInputs.hAp i.toInputs.hfp i.toInputs.pAp i.toInputs.pfp
    simpa only [wTrace, regular1, DiplomPhysical.Pullback.ProtoR23.regP] using hper t
theorem wf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (z : ℝ × (ℝ × ℝ)) :
    wf P φm φp E side (zT P.T z) = wf P φm φp E side z :=
  wTrace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z.2.1
theorem jf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces)
    (z : ℝ × (ℝ × ℝ)) : jf P φm φp side (zT P.T z) = jf P φm φp side z := by
  simp only [jf_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D,
    hf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    Abaruf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    Abarxf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    fbaruf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    fbarxf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    Abarf_periodic (P := P) (φm := φm) (φp := φp) (side := side) i z]
theorem zf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces)
    (z : ℝ × (ℝ × ℝ)) : zf P φm φp side E (zT P.T z) = zf P φm φp side E z := by
  have h1 : deriv (fun σ => outer φm φp side (P.x0 σ) σ) (z.2.1 + P.T)
      = deriv (fun σ => outer φm φp side (P.x0 σ) σ) z.2.1 :=
    periodic_deriv (fun s =>
      outer_trace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side s) z.2.1
  simp only [zf_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D,
    hf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    wf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    jf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D z,
    Abaruf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    fbaruf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    Abaref_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    fbaref_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    Abarf_periodic (P := P) (φm := φm) (φp := φp) (side := side) i z]
  try simp only [zT]
  rw [h1, periodic_deriv i.h.geometry.interface_periodic z.2.1]
theorem Phif_periodic {D : Pieces}
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) (z : ℝ × (ℝ × ℝ))
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Phif D side (zT P.T z) = Phif D side z := by
  simp only [Phif, zT, familyXi]
  refine derivWithin_congr (fun y hy => hQ0per y z.2.1 z.2.2 hy hpz)
    (hQ0per z.1 z.2.1 z.2.2 hξz hpz)
theorem Q1f_periodic {D : Pieces}
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p) (z : ℝ × (ℝ × ℝ))
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Q1f D side (zT P.T z) = Q1f D side z := by
  simp only [Q1f, zT]
  exact hQ1per z.1 z.2.1 z.2.2 hξz hpz
theorem Q1xif_periodic {D : Pieces}
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p) (z : ℝ × (ℝ × ℝ))
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Q1xif D side (zT P.T z) = Q1xif D side z := by
  simp only [Q1xif, zT, familyXi]
  refine derivWithin_congr (fun y hy => hQ1per y z.2.1 z.2.2 hy hpz)
    (hQ1per z.1 z.2.1 z.2.2 hξz hpz)
theorem Q0tf_periodic {D : Pieces}
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) (z : ℝ × (ℝ × ℝ))
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r)
    (hp0c : Continuous p₀) :
    Q0tf D side (zT P.T z) = Q0tf D side z := by
  simp only [Q0tf, zT, familyT]
  have hcont : Continuous fun q : ℝ => |z.2.2 - p₀ q| :=
    (continuous_const.sub (hp0c.comp continuous_id)).abs
  have hev : (fun q : ℝ => D.Q0 side z.1 (q + P.T) z.2.2)
      =ᶠ[𝓝 z.2.1] fun q => D.Q0 side z.1 q z.2.2 := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hpz)] with q hq
    exact hQ0per z.1 q z.2.2 hξz hq
  rw [← deriv_comp_add_const (f := fun q : ℝ => D.Q0 side z.1 q z.2.2) (a := P.T)]
  exact hev.deriv_eq
theorem Q0pf_periodic {D : Pieces}
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p) (z : ℝ × (ℝ × ℝ))
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Q0pf D side (zT P.T z) = Q0pf D side z := by
  simp only [Q0pf, zT, familyP]
  have hcont : Continuous fun q : ℝ => |q - p₀ z.2.1| :=
    (continuous_id.sub continuous_const).abs
  have hev : (fun q : ℝ => D.Q0 side z.1 (z.2.1 + P.T) q)
      =ᶠ[𝓝 z.2.2] fun q => D.Q0 side z.1 z.2.1 q := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hpz)] with q hq
    exact hQ0per z.1 z.2.1 q hξz hq
  exact hev.deriv_eq
theorem Lf_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (z : ℝ × (ℝ × ℝ)) : Lf P φm φp side E (zT P.T z) = Lf P φm φp side E z := by
  simp only [Lf, idf, hf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i z, wf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i z]
  try simp only [zT]
theorem Bf_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p) (z : ℝ × (ℝ × ℝ))
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    Bf P D φm φp side E (zT P.T z) = Bf P D φm φp side E z := by
  simp only [Bf, Lf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    Q1f_periodic (P := P) (side := side) hQ1per z hξz hpz]
theorem Mf_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t)
    (z : ℝ × (ℝ × ℝ)) : Mf P D φm φp side E (zT P.T z) = Mf P D φm φp side E z := by
  simp only [Mf, idf, jf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i D z, zf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i D z, vf_periodic (P := P) (side := side) hO2per z]
  try simp only [zT]
theorem A1f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p)
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p) {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    A1f P D φm φp side E (zT P.T z) = A1f P D φm φp side E z := by
  simp only [A1f, idf,
    A02f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    A12f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    Ae2f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    Bf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ1per z hξz hpz]
  try simp only [zT]
theorem A2f_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p)
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p)
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t)
    {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    A2f P D φm φp side E (zT P.T z) = A2f P D φm φp side E z := by
  have hB := Bf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ1per z hξz hpz
  have hM := Mf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hO2per z
  have huu := A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    hQ0per hq hξz hpz ((1, 0), 0) ((1, 0), 0)
  have hux := A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    hQ0per hq hξz hpz ((0, 1), 0) ((1, 0), 0)
  have hue := A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    hQ0per hq hξz hpz ((0, 0), 1) ((1, 0), 0)
  have hxx := A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    hQ0per hq hξz hpz ((0, 1), 0) ((0, 1), 0)
  have hxe := A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    hQ0per hq hξz hpz ((0, 0), 1) ((0, 1), 0)
  have hee := A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    hQ0per hq hξz hpz ((0, 0), 1) ((0, 0), 1)
  have hA0 := A02f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz
  simp only [A2f, idf, hA0, hM, huu, hux, hue, hxx, hxe, hee, hB]
  try simp only [zT]
theorem S4fun_periodic {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hp0per : Function.Periodic p₀ P.T)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p)
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p)
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t)
    {z : ℝ × (ℝ × ℝ)}
    (hq : base3 P φm φp D side z.1 z.2.1 z.2.2 ∈ boxT P E side z.2.1)
    (hξz : z.1 ∈ layerDomain side) (hpz : |z.2.2 - p₀ z.2.1| < r) :
    S4fun P φm φp p₀ D side E (zT P.T z) = S4fun P φm φp p₀ D side E z := by
  have hp0c : Continuous p₀ := (contDiff_p0 i).continuous
  have hQ0tf : Q0tf D side (zT P.T z) = Q0tf D side z :=
    Q0tf_periodic (side := side) hQ0per z hξz hpz hp0c
  have hL := Lf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z
  have hB := Bf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ1per z hξz hpz
  have hM := Mf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hO2per z
  have hA1 := A1f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    hQ0per hQ1per hq hξz hpz
  have hA2 := A2f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
    hQ0per hQ1per hO2per hq hξz hpz
  simp only [S4fun, idf, hL, hB, hM, hA1, hA2,
    A0f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    A02f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    A12f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    Ae2f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz
      ((1, 0), 0) ((1, 0), 0),
    A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz
      ((0, 1), 0) ((1, 0), 0),
    A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz
      ((0, 0), 1) ((1, 0), 0),
    A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz
      ((0, 1), 0) ((0, 1), 0),
    A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz
      ((0, 0), 1) ((0, 1), 0),
    A22f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz
      ((0, 0), 1) ((0, 0), 1),
    fu2f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    fx2f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    fe2f_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hQ0per hq hξz hpz,
    Abarf_periodic (P := P) (φm := φm) (φp := φp) (side := side) i z,
    Abaruf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    Abarxf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    Abaref_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    fbaruf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    fbarxf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    fbaref_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    hf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    jf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D z,
    zf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D z,
    wf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i z,
    vf_periodic (P := P) (side := side) hO2per z,
    cf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i z,
    rhof_periodic (P := P) (p₀ := p₀) (hp0per := hp0per) z,
    Phif_periodic (side := side) hQ0per z hξz hpz, Q1f_periodic (side := side) hQ1per z hξz hpz,
    Q1xif_periodic (side := side) hQ1per z hξz hpz, hQ0tf,
    Q0pf_periodic (side := side) hQ0per z hξz hpz]
  try simp only [zT]
theorem S4fun_periodic' {D : Pieces} (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hp0per : Function.Periodic p₀ P.T)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p)
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p)
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t)
    (ξ t p : ℝ) (hq : base3 P φm φp D side ξ t p ∈ boxT P E side t)
    (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r) :
    S4fun P φm φp p₀ D side E (ξ, (t + P.T, p)) = S4fun P φm φp p₀ D side E (ξ, (t, p)) := by
  have := S4fun_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) i hp0per hQ0per hQ1per hO2per (z := (ξ, (t, p))) hq hξ hp
  simpa only [zT] using this
set_option maxHeartbeats 2000000 in
theorem q2Scalars_S_eq (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces)
    (ξ t p : ℝ) :
    (q2Scalars (p₀ := p₀) P φm φp D E side ξ t p).S
      = S4fun P φm φp p₀ D side E (ξ, (t, p)) := by
  simp only [Q2Scalars.S, Q2Scalars.A1, Q2Scalars.A2, Q2Scalars.L, Q2Scalars.B, Q2Scalars.M,
    q2Scalars]
  rw [show ((outer φm φp side (P.x0 t) t, P.x0 t), (0 : ℝ)) = ifaceBox P φm φp side t from rfl]
  rw [iface_Abar_eq t, iface_Abaru_eq i t, iface_Abarx_eq i t, iface_Abare_eq i t,
    iface_fbaru_eq i t, iface_fbarx_eq i t, iface_fbare_eq i t]
  simp only [S4fun, Lf, Bf, Mf, A1f, A2f, idf, A0f, A02f, A12f, Ae2f, A22f, fu2f, fx2f, fe2f,
    Abarf, Abaruf, Abarxf, Abaref, fbaruf, fbarxf, fbaref, Phif, Q1f, Q1xif, Q0tf, Q0pf,
    hf, jf, zf, wf, vf, cf, rhof, jTrace, zTrace, wTrace, vTrace,
    hTrace_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t]
set_option maxHeartbeats 2000000 in
theorem q2Source_periodic {D : Pieces} {q q' r : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hQ0 : ∀ s, D.Q0 s = Q0cand P φm φp s)
    (hQ1 : D.Q1 side = Q1cand P φm φp q q' E side)
    (hQ0c : FamilyClass (layerDomain side) p₀ r (D.Q0 side))
    (hQ1c : FamilyClass (layerDomain side) p₀ r (D.Q1 side))
    (hS2 : ∀ t, ContDiffOn ℝ 1 (sideDx P side (D.outer2 side) t) (sideInterval P side t))
    (hp0c : Continuous p₀)
    (hQ0t : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q0 side x σ p) (familyT (D.Q0 side) x t p) t)
    (hQ1t : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q1 side x σ p) (familyT (D.Q1 side) x t p) t)
    (hQ0p : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q0 side x t σ) (familyP (D.Q0 side) x t p) p)
    (hQ1p : ∀ x t p, x ∈ layerDomain side → |p - p₀ t| < r →
      HasDerivAt (fun σ => D.Q1 side x t σ) (familyP (D.Q1 side) x t p) p)
    (hQ0law : ∀ τ p, |p - p₀ τ| < r → D.Q0 side 0 τ p = p - outer φm φp side (P.x0 τ) τ)
    (hQ1law : ∀ τ p, |p - p₀ τ| < r → D.Q1 side 0 τ p = -regular1 P φm φp E side (P.x0 τ) τ)
    (hOeq : D.outer2 side = outer2Frozen P φm φp E side)
    (hq : 0 < q) (hq' : 0 < q')
    (hg : ∀ t, traceM P φm t + q ≤ p₀ t ∧ p₀ t + q' ≤ traceP P φp t)
    (ht : ∀ t p, |p - p₀ t| < r → traceM P φm t < p ∧ p < traceP P φp t)
    (hrr : r ≤ min (q / 2) (q' / 2))
    (hp0per : Function.Periodic p₀ P.T)
    (hQ0per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q0 side ξ (t + P.T) p = D.Q0 side ξ t p)
    (hQ1per : ∀ ξ t p, ξ ∈ layerDomain side → |p - p₀ t| < r →
      D.Q1 side ξ (t + P.T) p = D.Q1 side ξ t p)
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t)
    {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side) (hp : |p - p₀ t| < r)
    (hpT : |p - p₀ (t + P.T)| < r) :
    q2Source P φm φp p₀ E D side ξ (t + P.T) p = q2Source P φm φp p₀ E D side ξ t p := by
  have hq3 : base3 P φm φp D side ξ t p ∈ boxT P E side t :=
    base3_mem_boxT (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (D := D)
      (r := r) (z := (ξ, (t, p))) i hQ0 hξ hp ht
  have hS_T := q2Source_eq_S (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (D := D)
      (q := q) (q' := q') (r := r) (ξ := ξ) (t := t + P.T) (p := p) i hO hQ0 hQ1 hQ0c hQ1c
      (hS2 (t + P.T)) (fun x hx => hQ0t x (t + P.T) p hx hpT) (fun x hx => hQ1t x (t + P.T) p hx hpT)
      (fun x hx => hQ0p x (t + P.T) p hx hpT) (fun x hx => hQ1p x (t + P.T) p hx hpT)
      hp0c (fun τ hτ => hQ0law τ p hτ) (fun τ hτ => hQ1law τ p hτ) hOeq hq hq' hg ht hrr hξ hpT
  have hS_0 := q2Source_eq_S (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (D := D)
      (q := q) (q' := q') (r := r) (ξ := ξ) (t := t) (p := p) i hO hQ0 hQ1 hQ0c hQ1c
      (hS2 t) (fun x hx => hQ0t x t p hx hp) (fun x hx => hQ1t x t p hx hp)
      (fun x hx => hQ0p x t p hx hp) (fun x hx => hQ1p x t p hx hp)
      hp0c (fun τ hτ => hQ0law τ p hτ) (fun τ hτ => hQ1law τ p hτ) hOeq hq hq' hg ht hrr hξ hp
  rw [hS_T, hS_0]
  rw [q2Scalars_S_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D ξ
      (t + P.T) p,
    q2Scalars_S_eq (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D ξ t p]
  exact S4fun_periodic' (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) (D := D)
    i hp0per hQ0per hQ1per hO2per ξ t p hq3 hξ hp
end Rev128SecondOrderBarrier
