import SingularPerturbation.SecondOrder.Rev128SecQ2CoefBound

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side} {D : Pieces} {r : ℝ}
noncomputable def tr (P : EquationData) (φm φp : Field) (side : Side)
    (Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) : ℝ → ℝ := fun t => Ψ (trace4 P φm φp side t)
private theorem contDiff_tr (i : SecondBarrierInputsSimple P φm φp p₀ E) {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ}
    (hΨ : ContDiffOn ℝ 1 Ψ (coefBox P E side)) : ContDiff ℝ 1 (tr P φm φp side Ψ) := by
  have htr : ContDiffOn ℝ 1 (fun t => trace4 P φm φp side t) (univ : Set ℝ) :=
    ((traceBoxCurve_contDiff i side).of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffOn
  have hmaps : MapsTo (fun t => trace4 P φm φp side t) univ (coefBox P E side) :=
    fun t _ => trace4_mem_coefBox (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t
  exact contDiffOn_univ.mp (hΨ.comp htr hmaps)
noncomputable def hAtomOf (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (contDiff_hTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
    (fun t => hTrace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t)
noncomputable def wAtomOf (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (contDiff_wTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
    (fun t => wTrace_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i t)
noncomputable def vAtomOf (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (hO : ContDiffOn ℝ 1 (Function.uncurry (D.outer2 side)) (sideDomain P side))
    (hO2per : ∀ t, D.outer2 side (P.x0 (t + P.T)) (t + P.T) = D.outer2 side (P.x0 t) t) :
    Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    (contDiff_vTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i hO)
    (fun t => vf_periodic (P := P) (D := D) hO2per (0, (t, 0)))
noncomputable def cAtomOf (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos
    ((i.toInputs.hx.deriv' (n := 2)).of_le (by norm_num))
    (fun t => cf_periodic (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i (0, (t, 0)))
noncomputable def rAtomOf (i : SecondBarrierInputsSimple P φm φp p₀ E) {hp0 : ContDiff ℝ 3 p₀}
    (hp0per : Function.Periodic p₀ P.T) : Atom p₀ r (layerDomain side) :=
  tAtomOf i.toInputs.h.geometry.period_pos ((hp0.deriv' (n := 2)).of_le (by norm_num))
    (fun t => rhof_periodic (P := P) (p₀ := p₀) (hp0per := hp0per) (0, (t, 0)))
private theorem tr_iff_33 (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) :
    jTrace P φm φp side
      = fun t => -(((tr P φm φp side (direction (coefBox P E side) (full (sideA P side))
              ((1, 0, 0), 0)) t * hTrace P φm φp side t
            + tr P φm φp side (direction (coefBox P E side) (full (sideA P side))
              ((0, 1, 0), 0)) t) * hTrace P φm φp side t)
          + tr P φm φp side (direction (coefBox P E side) (full (sideF P side))
              ((1, 0, 0), 0)) t * hTrace P φm φp side t
          + tr P φm φp side (direction (coefBox P E side) (full (sideF P side))
              ((0, 1, 0), 0)) t)
        / tr P φm φp side (full (sideA P side)) t := by
  funext t
  have h := jTrace_eq_33 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D t
  simpa only [tr, Abaruf, Abarxf, fbaruf, fbarxf, Abarf, trace4] using h
private theorem tr_iff_34 (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) :
    zTrace P φm φp side E
      = fun t => -(((tr P φm φp side (direction (coefBox P E side) (full (sideA P side))
              ((1, 0, 0), 0)) t * hTrace P φm φp side t
            + tr P φm φp side (direction (coefBox P E side) (full (sideF P side))
              ((1, 0, 0), 0)) t) * wTrace P φm φp E side t)
          + tr P φm φp side (direction (coefBox P E side) (full (sideA P side))
              ((0, 0, 0), 1)) t * hTrace P φm φp side t
          + tr P φm φp side (direction (coefBox P E side) (full (sideF P side))
              ((0, 0, 0), 1)) t
          + (deriv (fun σ => outer φm φp side (P.x0 σ) σ) t - deriv P.x0 t * hTrace P φm φp side t)
          - jTrace P φm φp side t)
        / tr P φm φp side (full (sideA P side)) t := by
  funext t
  have h := zTrace_eq_34 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D t
  simpa only [tr, Abaruf, fbaruf, Abaref, fbaref, Abarf, trace4] using h
theorem contDiff_jTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) :
    ContDiff ℝ 1 (jTrace P φm φp side) := by
  have hAu := contDiff_tr (p₀ := p₀) i
    ((direction_smooth (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i) (n := 2)
      (sideA_contDiffOn_three (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      ((1, 0, 0), 0)).of_le (by norm_num))
  have hAx := contDiff_tr (p₀ := p₀) i
    ((direction_smooth (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i) (n := 2)
      (sideA_contDiffOn_three (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      ((0, 1, 0), 0)).of_le (by norm_num))
  have hFu := contDiff_tr (p₀ := p₀) i
    ((direction_smooth (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i) (n := 1)
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      ((1, 0, 0), 0)))
  have hFx := contDiff_tr (p₀ := p₀) i
    ((direction_smooth (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i) (n := 1)
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      ((0, 1, 0), 0)))
  have hA := contDiff_tr (p₀ := p₀) i
    ((sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i).of_le
      (by norm_num))
  have hh := contDiff_hTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
  rw [tr_iff_33 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D]
  have hN : ContDiff ℝ 1 (fun t => ((tr P φm φp side (direction (coefBox P E side)
        (full (sideA P side)) ((1, 0, 0), 0)) t * hTrace P φm φp side t
      + tr P φm φp side (direction (coefBox P E side) (full (sideA P side)) ((0, 1, 0), 0)) t)
        * hTrace P φm φp side t)
      + tr P φm φp side (direction (coefBox P E side) (full (sideF P side)) ((1, 0, 0), 0)) t
        * hTrace P φm φp side t
      + tr P φm φp side (direction (coefBox P E side) (full (sideF P side)) ((0, 1, 0), 0)) t) :=
    (((hAu.mul hh).add hAx).mul hh).add (hFu.mul hh) |>.add hFx
  exact hN.neg.div hA (fun t => Abarf_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i (0, (t, 0)))
theorem contDiff_zTrace (i : SecondBarrierInputsSimple P φm φp p₀ E) (D : Pieces) :
    ContDiff ℝ 1 (zTrace P φm φp side E) := by
  have hAu := contDiff_tr (p₀ := p₀) i
    ((direction_smooth (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i) (n := 2)
      (sideA_contDiffOn_three (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      ((1, 0, 0), 0)).of_le (by norm_num))
  have hFu := contDiff_tr (p₀ := p₀) i
    ((direction_smooth (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i) (n := 1)
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      ((1, 0, 0), 0)))
  have hAe := contDiff_tr (p₀ := p₀) i
    ((direction_smooth (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i) (n := 2)
      (sideA_contDiffOn_three (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      ((0, 0, 0), 1)).of_le (by norm_num))
  have hFe := contDiff_tr (p₀ := p₀) i
    ((direction_smooth (uniqueDiffOn_coefBox (P := P) (E := E) (side := side) i) (n := 1)
      (sideF_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i)
      ((0, 0, 0), 1)))
  have hA := contDiff_tr (p₀ := p₀) i
    ((sideA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i).of_le
      (by norm_num))
  have hh := contDiff_hTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
  have hw := contDiff_wTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i
  have hO : ContDiff ℝ 1 (fun t => deriv (fun σ => outer φm φp side (P.x0 σ) σ) t) :=
    (((outer_trace_contDiff (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side).of_le
      (m := 2) (by norm_num)).deriv' (n := 1)).of_le (by norm_num)
  have hcx : ContDiff ℝ 1 (fun t => deriv P.x0 t) :=
    ((i.toInputs.hx.deriv' (n := 2)).of_le (m := 1) (by norm_num))
  have hj := contDiff_jTrace (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D
  rw [tr_iff_34 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side) i D]
  have htau : ContDiff ℝ 1 (fun t => deriv (fun σ => outer φm φp side (P.x0 σ) σ) t
      - deriv P.x0 t * hTrace P φm φp side t) := hO.sub (hcx.mul hh)
  have hN : ContDiff ℝ 1 (fun t => ((tr P φm φp side (direction (coefBox P E side)
        (full (sideA P side)) ((1, 0, 0), 0)) t * hTrace P φm φp side t
      + tr P φm φp side (direction (coefBox P E side) (full (sideF P side)) ((1, 0, 0), 0)) t)
        * wTrace P φm φp E side t)
      + tr P φm φp side (direction (coefBox P E side) (full (sideA P side)) ((0, 0, 0), 1)) t
        * hTrace P φm φp side t
      + tr P φm φp side (direction (coefBox P E side) (full (sideF P side)) ((0, 0, 0), 1)) t
      + (deriv (fun σ => outer φm φp side (P.x0 σ) σ) t - deriv P.x0 t * hTrace P φm φp side t)
      - jTrace P φm φp side t) :=
    ((((hAu.mul hh).add hFu).mul hw).add (hAe.mul hh)).add hFe |>.add htau |>.sub hj
  exact hN.neg.div hA (fun t => Abarf_ne (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E)
    (side := side) i (0, (t, 0)))
theorem atom_t_hasDerivAt_trace (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {Ψ : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ (coefBox P E side))
    {z : ℝ × (ℝ × ℝ)} :
    HasDerivAt (fun s : ℝ => Ψ (trace4 P φm φp side s))
      (fderivWithin ℝ Ψ (coefBox P E side) (trace4 P φm φp side z.2.1)
        (trace4T P φm φp side z.2.1)) z.2.1 := by
  have hd : DifferentiableWithinAt ℝ Ψ (coefBox P E side) (trace4 P φm φp side z.2.1) :=
    hΨ.differentiableOn one_ne_zero _ (trace4_mem_coefBox (P := P) (φm := φm) (φp := φp) (p₀ := p₀)
      (E := E) (side := side) i z.2.1)
  exact hd.hasFDerivWithinAt.comp_hasDerivAt z.2.1 (trace4_t_hasDerivAt (P := P) (φm := φm) (φp := φp)
    (p₀ := p₀) (E := E) (side := side) i z.2.1)
    (Filter.Eventually.of_forall (fun s => trace4_mem_coefBox (P := P) (φm := φm) (φp := φp)
      (p₀ := p₀) (E := E) (side := side) i s))
theorem exp_neg_le_one {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) : Real.exp (-κ * x) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith
end Rev128SecondOrderBarrier
