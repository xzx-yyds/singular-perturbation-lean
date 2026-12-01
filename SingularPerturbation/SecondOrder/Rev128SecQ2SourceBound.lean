import SingularPerturbation.SecondOrder.Rev128SecQ2SrcAtoms

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter
open scoped Topology ContDiff Pointwise
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side} {D : Pieces}
variable {r : ℝ}
theorem sideF_contDiffOn_three (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (full (sideF P side)) (coefBox P E side) := by
  cases side with
  | minus => exact i.hfm3
  | plus => exact i.hfp3
section Psi
variable (P) (E) (side)
noncomputable def psiAu : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (full (sideA P side)) (((1 : ℝ), 0, 0), 0)
noncomputable def psiAx : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (full (sideA P side)) (((0 : ℝ), 1, 0), 0)
noncomputable def psiAe : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (full (sideA P side)) (((0 : ℝ), 0, 0), 1)
noncomputable def psiAuu : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (psiAu P E side) (((1 : ℝ), 0, 0), 0)
noncomputable def psiAxu : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (psiAx P E side) (((1 : ℝ), 0, 0), 0)
noncomputable def psiAeu : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (psiAe P E side) (((1 : ℝ), 0, 0), 0)
noncomputable def psiAxx : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (psiAx P E side) (((0 : ℝ), 1, 0), 0)
noncomputable def psiAex : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (psiAe P E side) (((0 : ℝ), 1, 0), 0)
noncomputable def psiAee : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (psiAe P E side) (((0 : ℝ), 0, 0), 1)
noncomputable def psiFu : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (full (sideF P side)) (((1 : ℝ), 0, 0), 0)
noncomputable def psiFx : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (full (sideF P side)) (((0 : ℝ), 1, 0), 0)
noncomputable def psiFe : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  direction (coefBox P E side) (full (sideF P side)) (((0 : ℝ), 0, 0), 1)
end Psi
theorem psiAu_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAu P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) (sideA_contDiffOn_two i side) (((1 : ℝ), 0, 0), 0)
theorem psiAx_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAx P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) (sideA_contDiffOn_two i side) (((0 : ℝ), 1, 0), 0)
theorem psiAe_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAe P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) (sideA_contDiffOn_two i side) (((0 : ℝ), 0, 0), 1)
theorem psiFu_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiFu P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) (sideF_contDiffOn_two i side) (((1 : ℝ), 0, 0), 0)
theorem psiFx_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiFx P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) (sideF_contDiffOn_two i side) (((0 : ℝ), 1, 0), 0)
theorem psiFe_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiFe P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) (sideF_contDiffOn_two i side) (((0 : ℝ), 0, 0), 1)
theorem psiA_cd2 (i : SecondBarrierInputsSimple P φm φp p₀ E) {v : (ℝ × ℝ × ℝ) × ℝ} :
    ContDiffOn ℝ 2 (direction (coefBox P E side) (full (sideA P side)) v) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) (sideA_contDiffOn_three i side) v
theorem psiF_cd2 (i : SecondBarrierInputsSimple P φm φp p₀ E) {v : (ℝ × ℝ × ℝ) × ℝ} :
    ContDiffOn ℝ 2 (direction (coefBox P E side) (full (sideF P side)) v) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side) (sideF_contDiffOn_three i side) v
theorem psiAuu_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAuu P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side)
    (psiA_cd2 i (v := (((1 : ℝ), 0, 0), 0))) (((1 : ℝ), 0, 0), 0)
theorem psiAxu_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAxu P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side)
    (psiA_cd2 i (v := (((0 : ℝ), 1, 0), 0))) (((1 : ℝ), 0, 0), 0)
theorem psiAeu_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAeu P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side)
    (psiA_cd2 i (v := (((0 : ℝ), 0, 0), 1))) (((1 : ℝ), 0, 0), 0)
theorem psiAxx_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAxx P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side)
    (psiA_cd2 i (v := (((0 : ℝ), 1, 0), 0))) (((0 : ℝ), 1, 0), 0)
theorem psiAex_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAex P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side)
    (psiA_cd2 i (v := (((0 : ℝ), 0, 0), 1))) (((0 : ℝ), 1, 0), 0)
theorem psiAee_cd1 (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 1 (psiAee P E side) (coefBox P E side) :=
  direction_smooth (uniqueDiffOn_coefBox i side)
    (psiA_cd2 i (v := (((0 : ℝ), 0, 0), 1))) (((0 : ℝ), 0, 0), 1)
theorem psiAu_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAu P E side (p + m • boxShift P.T) = psiAu P E side p :=
  direction_add_zsmul i (fullA_add_zsmul i) (((1 : ℝ), 0, 0), 0)
theorem psiAx_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAx P E side (p + m • boxShift P.T) = psiAx P E side p :=
  direction_add_zsmul i (fullA_add_zsmul i) (((0 : ℝ), 1, 0), 0)
theorem psiAe_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAe P E side (p + m • boxShift P.T) = psiAe P E side p :=
  direction_add_zsmul i (fullA_add_zsmul i) (((0 : ℝ), 0, 0), 1)
theorem psiFu_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiFu P E side (p + m • boxShift P.T) = psiFu P E side p :=
  direction_add_zsmul i (fullF_add_zsmul i) (((1 : ℝ), 0, 0), 0)
theorem psiFx_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiFx P E side (p + m • boxShift P.T) = psiFx P E side p :=
  direction_add_zsmul i (fullF_add_zsmul i) (((0 : ℝ), 1, 0), 0)
theorem psiFe_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiFe P E side (p + m • boxShift P.T) = psiFe P E side p :=
  direction_add_zsmul i (fullF_add_zsmul i) (((0 : ℝ), 0, 0), 1)
theorem psiAuu_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAuu P E side (p + m • boxShift P.T) = psiAuu P E side p :=
  direction_add_zsmul i (psiAu_shift i) (((1 : ℝ), 0, 0), 0)
theorem psiAxu_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAxu P E side (p + m • boxShift P.T) = psiAxu P E side p :=
  direction_add_zsmul i (psiAx_shift i) (((1 : ℝ), 0, 0), 0)
theorem psiAeu_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAeu P E side (p + m • boxShift P.T) = psiAeu P E side p :=
  direction_add_zsmul i (psiAe_shift i) (((1 : ℝ), 0, 0), 0)
theorem psiAxx_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAxx P E side (p + m • boxShift P.T) = psiAxx P E side p :=
  direction_add_zsmul i (psiAx_shift i) (((0 : ℝ), 1, 0), 0)
theorem psiAex_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAex P E side (p + m • boxShift P.T) = psiAex P E side p :=
  direction_add_zsmul i (psiAe_shift i) (((0 : ℝ), 1, 0), 0)
theorem psiAee_shift (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (m : ℤ) p, p ∈ coefBox P E side →
      psiAee P E side (p + m • boxShift P.T) = psiAee P E side p :=
  direction_add_zsmul i (psiAe_shift i) (((0 : ℝ), 0, 0), 1)
section Atoms
variable (S : SrcPack P φm φp p₀ E D side r)
noncomputable def hAt : Atom p₀ r (layerDomain side) := hAtomOf S.i
noncomputable def wAt : Atom p₀ r (layerDomain side) := wAtomOf S.i
noncomputable def vAt : Atom p₀ r (layerDomain side) := vAtomOf S.i S.hO S.hO2per
noncomputable def cAt : Atom p₀ r (layerDomain side) := cAtomOf S.i
noncomputable def rAt : Atom p₀ r (layerDomain side) :=
  rAtomOf (p₀ := p₀) (r := r) (side := side) S.i (hp0 := S.hp0) S.hp0per
noncomputable def jAt : Atom p₀ r (layerDomain side) :=
  tAtomOf (J := layerDomain side) (p₀ := p₀) (r := r) (g := jTrace P φm φp side)
    S.i.toInputs.h.geometry.period_pos (contDiff_jTrace S.i D)
    (fun t => jf_periodic S.i D (0, (t, 0)))
noncomputable def zAt : Atom p₀ r (layerDomain side) :=
  tAtomOf (J := layerDomain side) (p₀ := p₀) (r := r) (g := zTrace P φm φp side E)
    S.i.toInputs.h.geometry.period_pos (contDiff_zTrace S.i D)
    (fun t => zf_periodic S.i D (0, (t, 0)))
noncomputable def xiAt (_S : SrcPack P φm φp p₀ E D side r) : Atom p₀ r (layerDomain side) := xiAtom
noncomputable def halfAt (_S : SrcPack P φm φp p₀ E D side r) :
    Atom p₀ r (layerDomain side) := atomConst ((2 : ℝ)⁻¹)
noncomputable def cAu : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAu P E side) (psiAu_cd1 S.i) (psiAu_shift S.i)
noncomputable def cAx : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAx P E side) (psiAx_cd1 S.i) (psiAx_shift S.i)
noncomputable def cAe : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAe P E side) (psiAe_cd1 S.i) (psiAe_shift S.i)
noncomputable def cFu : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiFu P E side) (psiFu_cd1 S.i) (psiFu_shift S.i)
noncomputable def cFx : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiFx P E side) (psiFx_cd1 S.i) (psiFx_shift S.i)
noncomputable def cFe : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiFe P E side) (psiFe_cd1 S.i) (psiFe_shift S.i)
noncomputable def cAuu : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAuu P E side) (psiAuu_cd1 S.i) (psiAuu_shift S.i)
noncomputable def cAxu : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAxu P E side) (psiAxu_cd1 S.i) (psiAxu_shift S.i)
noncomputable def cAeu : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAeu P E side) (psiAeu_cd1 S.i) (psiAeu_shift S.i)
noncomputable def cAxx : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAxx P E side) (psiAxx_cd1 S.i) (psiAxx_shift S.i)
noncomputable def cAex : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAex P E side) (psiAex_cd1 S.i) (psiAex_shift S.i)
noncomputable def cAee : Atom p₀ r (layerDomain side) :=
  S.chartAtom (Ψ := psiAee P E side) (psiAee_cd1 S.i) (psiAee_shift S.i)
noncomputable def dA : Atom p₀ r (layerDomain side) :=
  S.diffAt (Ψ := full (sideA P side)) ((sideA_contDiffOn_two S.i side).of_le (by norm_num))
    (sideA_contDiffOn_two S.i side) (fullA_add_zsmul S.i)
noncomputable def dAu : Atom p₀ r (layerDomain side) :=
  S.diffAt (Ψ := psiAu P E side) (psiAu_cd1 S.i) (psiA_cd2 S.i (v := (((1 : ℝ), 0, 0), 0)))
    (psiAu_shift S.i)
noncomputable def dAx : Atom p₀ r (layerDomain side) :=
  S.diffAt (Ψ := psiAx P E side) (psiAx_cd1 S.i) (psiA_cd2 S.i (v := (((0 : ℝ), 1, 0), 0)))
    (psiAx_shift S.i)
noncomputable def dAe : Atom p₀ r (layerDomain side) :=
  S.diffAt (Ψ := psiAe P E side) (psiAe_cd1 S.i) (psiA_cd2 S.i (v := (((0 : ℝ), 0, 0), 1)))
    (psiAe_shift S.i)
noncomputable def dFu : Atom p₀ r (layerDomain side) :=
  S.diffAt (Ψ := psiFu P E side) (psiFu_cd1 S.i) (psiF_cd2 S.i (v := (((1 : ℝ), 0, 0), 0)))
    (psiFu_shift S.i)
noncomputable def dFx : Atom p₀ r (layerDomain side) :=
  S.diffAt (Ψ := psiFx P E side) (psiFx_cd1 S.i) (psiF_cd2 S.i (v := (((0 : ℝ), 1, 0), 0)))
    (psiFx_shift S.i)
noncomputable def dFe : Atom p₀ r (layerDomain side) :=
  S.diffAt (Ψ := psiFe P E side) (psiFe_cd1 S.i) (psiF_cd2 S.i (v := (((0 : ℝ), 0, 0), 1)))
    (psiFe_shift S.i)
end Atoms
section Rates
variable (S : SrcPack P φm φp p₀ E D side r)
theorem atomAdd_dec {A B : Atom p₀ r (layerDomain side)} (hA : S.κ ≤ A.k) (hB : S.κ ≤ B.k) :
    S.κ ≤ (atomAdd A B).k := by
  rw [atomAdd_k]
  exact le_min hA hB
theorem atomSub_dec {A B : Atom p₀ r (layerDomain side)} (hA : S.κ ≤ A.k) (hB : S.κ ≤ B.k) :
    S.κ ≤ (atomSub A B).k := by
  rw [atomSub_k]
  exact le_min hA hB
theorem atomAdd_nn {A B : Atom p₀ r (layerDomain side)} (hA : 0 ≤ A.k) (hB : 0 ≤ B.k) :
    0 ≤ (atomAdd A B).k := by
  rw [atomAdd_k]
  exact le_min hA hB
theorem atomSub_nn {A B : Atom p₀ r (layerDomain side)} (hA : 0 ≤ A.k) (hB : 0 ≤ B.k) :
    0 ≤ (atomSub A B).k := by
  rw [atomSub_k]
  exact le_min hA hB
theorem atomMul_nn {A B : Atom p₀ r (layerDomain side)} (hA : 0 ≤ A.k) (hB : 0 ≤ B.k) :
    0 ≤ (atomMul A B).k := by
  rw [atomMul_k]
  linarith
theorem atomMul_dec {A B : Atom p₀ r (layerDomain side)} (hA : 0 ≤ A.k) (hB : 0 ≤ B.k)
    (h : S.κ ≤ A.k ∨ S.κ ≤ B.k) : S.κ ≤ (atomMul A B).k := by
  rw [atomMul_k]
  rcases h with h | h <;> linarith
theorem hAt_k : (hAt S).k = 0 := by simp only [hAt, hAtomOf, tAtomOf, tAtom]
theorem hAt_nn : 0 ≤ (hAt S).k := by rw [hAt_k S]
theorem wAt_k : (wAt S).k = 0 := by simp only [wAt, wAtomOf, tAtomOf, tAtom]
theorem wAt_nn : 0 ≤ (wAt S).k := by rw [wAt_k S]
theorem vAt_k : (vAt S).k = 0 := by simp only [vAt, vAtomOf, tAtomOf, tAtom]
theorem vAt_nn : 0 ≤ (vAt S).k := by rw [vAt_k S]
theorem cAt_k : (cAt S).k = 0 := by simp only [cAt, cAtomOf, tAtomOf, tAtom]
theorem cAt_nn : 0 ≤ (cAt S).k := by rw [cAt_k S]
theorem rAt_k : (rAt S).k = 0 := by simp only [rAt, rAtomOf, tAtomOf, tAtom]
theorem rAt_nn : 0 ≤ (rAt S).k := by rw [rAt_k S]
theorem jAt_k : (jAt S).k = 0 := by simp only [jAt, tAtomOf, tAtom]
theorem jAt_nn : 0 ≤ (jAt S).k := by rw [jAt_k S]
theorem zAt_k : (zAt S).k = 0 := by simp only [zAt, tAtomOf, tAtom]
theorem zAt_nn : 0 ≤ (zAt S).k := by rw [zAt_k S]
theorem xiAt_k : (xiAt S).k = 0 := by simp only [xiAt, xiAtom]
theorem xiAt_nn : 0 ≤ (xiAt S).k := by rw [xiAt_k S]
theorem halfAt_k : (halfAt S).k = 0 := by simp only [halfAt, atomConst]
theorem halfAt_nn : 0 ≤ (halfAt S).k := by rw [halfAt_k S]
theorem cAu_k : (cAu S).k = 0 := by simp only [cAu, SrcPack.chartAtom]
theorem cAu_nn : 0 ≤ (cAu S).k := by rw [cAu_k S]
theorem cAx_k : (cAx S).k = 0 := by simp only [cAx, SrcPack.chartAtom]
theorem cAx_nn : 0 ≤ (cAx S).k := by rw [cAx_k S]
theorem cAe_k : (cAe S).k = 0 := by simp only [cAe, SrcPack.chartAtom]
theorem cAe_nn : 0 ≤ (cAe S).k := by rw [cAe_k S]
theorem cFu_k : (cFu S).k = 0 := by simp only [cFu, SrcPack.chartAtom]
theorem cFu_nn : 0 ≤ (cFu S).k := by rw [cFu_k S]
theorem cFx_k : (cFx S).k = 0 := by simp only [cFx, SrcPack.chartAtom]
theorem cFx_nn : 0 ≤ (cFx S).k := by rw [cFx_k S]
theorem cFe_k : (cFe S).k = 0 := by simp only [cFe, SrcPack.chartAtom]
theorem cFe_nn : 0 ≤ (cFe S).k := by rw [cFe_k S]
theorem cAuu_k : (cAuu S).k = 0 := by simp only [cAuu, SrcPack.chartAtom]
theorem cAuu_nn : 0 ≤ (cAuu S).k := by rw [cAuu_k S]
theorem cAxu_k : (cAxu S).k = 0 := by simp only [cAxu, SrcPack.chartAtom]
theorem cAxu_nn : 0 ≤ (cAxu S).k := by rw [cAxu_k S]
theorem cAeu_k : (cAeu S).k = 0 := by simp only [cAeu, SrcPack.chartAtom]
theorem cAeu_nn : 0 ≤ (cAeu S).k := by rw [cAeu_k S]
theorem cAxx_k : (cAxx S).k = 0 := by simp only [cAxx, SrcPack.chartAtom]
theorem cAxx_nn : 0 ≤ (cAxx S).k := by rw [cAxx_k S]
theorem cAex_k : (cAex S).k = 0 := by simp only [cAex, SrcPack.chartAtom]
theorem cAex_nn : 0 ≤ (cAex S).k := by rw [cAex_k S]
theorem cAee_k : (cAee S).k = 0 := by simp only [cAee, SrcPack.chartAtom]
theorem cAee_nn : 0 ≤ (cAee S).k := by rw [cAee_k S]
theorem layerPhiAt_k : (S.layerPhiAt).k = S.κ := by simp only [SrcPack.layerPhiAt]
theorem layerPhiAt_le : S.κ ≤ (S.layerPhiAt).k := by rw [layerPhiAt_k S]
theorem layerPhiAt_nn : 0 ≤ (S.layerPhiAt).k := by rw [layerPhiAt_k S]; exact S.hκpos.le
theorem layerQ1At_k : (S.layerQ1At).k = S.κ := by simp only [SrcPack.layerQ1At]
theorem layerQ1At_le : S.κ ≤ (S.layerQ1At).k := by rw [layerQ1At_k S]
theorem layerQ1At_nn : 0 ≤ (S.layerQ1At).k := by rw [layerQ1At_k S]; exact S.hκpos.le
theorem layerQ1xiAt_k : (S.layerQ1xiAt).k = S.κ := by simp only [SrcPack.layerQ1xiAt]
theorem layerQ1xiAt_le : S.κ ≤ (S.layerQ1xiAt).k := by rw [layerQ1xiAt_k S]
theorem layerQ1xiAt_nn : 0 ≤ (S.layerQ1xiAt).k := by rw [layerQ1xiAt_k S]; exact S.hκpos.le
theorem layerQ0tAt_k : (S.layerQ0tAt).k = S.κ := by simp only [SrcPack.layerQ0tAt]
theorem layerQ0tAt_le : S.κ ≤ (S.layerQ0tAt).k := by rw [layerQ0tAt_k S]
theorem layerQ0tAt_nn : 0 ≤ (S.layerQ0tAt).k := by rw [layerQ0tAt_k S]; exact S.hκpos.le
theorem layerQ0pAt_k : (S.layerQ0pAt).k = S.κ := by simp only [SrcPack.layerQ0pAt]
theorem layerQ0pAt_le : S.κ ≤ (S.layerQ0pAt).k := by rw [layerQ0pAt_k S]
theorem layerQ0pAt_nn : 0 ≤ (S.layerQ0pAt).k := by rw [layerQ0pAt_k S]; exact S.hκpos.le
theorem dA_k : ((dA S)).k = S.κ := by simp only [dA, SrcPack.diffAt]
theorem dA_le : S.κ ≤ ((dA S)).k := by rw [dA_k S]
theorem dA_nn : 0 ≤ ((dA S)).k := by rw [dA_k S]; exact S.hκpos.le
theorem dAu_k : ((dAu S)).k = S.κ := by simp only [dAu, SrcPack.diffAt]
theorem dAu_le : S.κ ≤ ((dAu S)).k := by rw [dAu_k S]
theorem dAu_nn : 0 ≤ ((dAu S)).k := by rw [dAu_k S]; exact S.hκpos.le
theorem dAx_k : ((dAx S)).k = S.κ := by simp only [dAx, SrcPack.diffAt]
theorem dAx_le : S.κ ≤ ((dAx S)).k := by rw [dAx_k S]
theorem dAx_nn : 0 ≤ ((dAx S)).k := by rw [dAx_k S]; exact S.hκpos.le
theorem dAe_k : ((dAe S)).k = S.κ := by simp only [dAe, SrcPack.diffAt]
theorem dAe_le : S.κ ≤ ((dAe S)).k := by rw [dAe_k S]
theorem dAe_nn : 0 ≤ ((dAe S)).k := by rw [dAe_k S]; exact S.hκpos.le
theorem dFu_k : ((dFu S)).k = S.κ := by simp only [dFu, SrcPack.diffAt]
theorem dFu_le : S.κ ≤ ((dFu S)).k := by rw [dFu_k S]
theorem dFu_nn : 0 ≤ ((dFu S)).k := by rw [dFu_k S]; exact S.hκpos.le
theorem dFx_k : ((dFx S)).k = S.κ := by simp only [dFx, SrcPack.diffAt]
theorem dFx_le : S.κ ≤ ((dFx S)).k := by rw [dFx_k S]
theorem dFx_nn : 0 ≤ ((dFx S)).k := by rw [dFx_k S]; exact S.hκpos.le
theorem dFe_k : ((dFe S)).k = S.κ := by simp only [dFe, SrcPack.diffAt]
theorem dFe_le : S.κ ≤ ((dFe S)).k := by rw [dFe_k S]
theorem dFe_nn : 0 ≤ ((dFe S)).k := by rw [dFe_k S]; exact S.hκpos.le
end Rates
section Assemble
variable (S : SrcPack P φm φp p₀ E D side r)
noncomputable def LfA : Atom p₀ r (layerDomain side) :=
  atomAdd (atomMul (xiAt S) (hAt S)) (wAt S)
noncomputable def BfA : Atom p₀ r (layerDomain side) := atomAdd (LfA S) S.layerQ1At
noncomputable def MfA : Atom p₀ r (layerDomain side) :=
  atomAdd (atomAdd (atomMul (atomMul (halfAt S) (atomMul (xiAt S) (xiAt S))) (jAt S))
    (atomMul (xiAt S) (zAt S))) (vAt S)
noncomputable def A1fA : Atom p₀ r (layerDomain side) :=
  atomAdd (atomAdd (atomMul (cAu S) (BfA S)) (atomMul (xiAt S) (cAx S))) (cAe S)
noncomputable def A2fA : Atom p₀ r (layerDomain side) :=
  atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd
    (atomMul (cAu S) (MfA S))
    (atomMul (atomMul (halfAt S) (atomMul (BfA S) (BfA S))) (cAuu S)))
    (atomMul (atomMul (xiAt S) (cAxu S)) (BfA S)))
    (atomMul (cAeu S) (BfA S)))
    (atomMul (atomMul (atomMul (halfAt S) (xiAt S)) (xiAt S)) (cAxx S)))
    (atomMul (xiAt S) (cAex S)))
    (atomMul (halfAt S) (cAee S))
noncomputable def T1 : Atom p₀ r (layerDomain side) :=
  atomMul (dA S) (atomAdd (atomMul (xiAt S) (jAt S)) (zAt S))
noncomputable def T2 : Atom p₀ r (layerDomain side) :=
  atomMul (hAt S) (atomAdd (atomAdd (atomMul (dAu S) (LfA S))
    (atomMul (xiAt S) (dAx S))) (dAe S))
noncomputable def T3 : Atom p₀ r (layerDomain side) := atomMul (dFu S) (LfA S)
noncomputable def T4 : Atom p₀ r (layerDomain side) := atomMul (xiAt S) (dFx S)
noncomputable def T5 : Atom p₀ r (layerDomain side) := dFe S
noncomputable def T6 : Atom p₀ r (layerDomain side) :=
  atomMul (atomAdd (atomMul (cAu S) (hAt S)) (cFu S)) S.layerQ1At
noncomputable def T7 : Atom p₀ r (layerDomain side) :=
  atomMul (atomSub (A1fA S) (cAt S)) S.layerQ1xiAt
noncomputable def T8 : Atom p₀ r (layerDomain side) := atomMul (A2fA S) S.layerPhiAt
noncomputable def T9 : Atom p₀ r (layerDomain side) := S.layerQ0tAt
noncomputable def T10 : Atom p₀ r (layerDomain side) := atomMul (rAt S) S.layerQ0pAt
noncomputable def S4A : Atom p₀ r (layerDomain side) :=
  atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd (atomAdd
    (T1 S) (T2 S)) (T3 S)) (T4 S)) (T5 S)) (T6 S)) (T7 S)) (T8 S)) (T9 S)) (T10 S)
end Assemble
section Decay
variable (S : SrcPack P φm φp p₀ E D side r)
theorem LfA_nn : 0 ≤ (LfA S).k :=
  atomAdd_nn (atomMul_nn (xiAt_nn S) (hAt_nn S)) (wAt_nn S)
theorem BfA_nn : 0 ≤ (BfA S).k := atomAdd_nn (LfA_nn S) (layerQ1At_nn S)
theorem MfA_nn : 0 ≤ (MfA S).k :=
  atomAdd_nn (atomAdd_nn (atomMul_nn (atomMul_nn (halfAt_nn S)
    (atomMul_nn (xiAt_nn S) (xiAt_nn S))) (jAt_nn S))
    (atomMul_nn (xiAt_nn S) (zAt_nn S))) (vAt_nn S)
theorem A1fA_nn : 0 ≤ (A1fA S).k :=
  atomAdd_nn (atomAdd_nn (atomMul_nn (cAu_nn S) (BfA_nn S))
    (atomMul_nn (xiAt_nn S) (cAx_nn S))) (cAe_nn S)
theorem A2fA_nn : 0 ≤ (A2fA S).k :=
  atomAdd_nn
    (atomAdd_nn
      (atomAdd_nn
        (atomAdd_nn
          (atomAdd_nn
            (atomAdd_nn
              (atomMul_nn (cAu_nn S) (MfA_nn S))
              (atomMul_nn (atomMul_nn (halfAt_nn S) (atomMul_nn (BfA_nn S) (BfA_nn S)))
                (cAuu_nn S)))
            (atomMul_nn (atomMul_nn (xiAt_nn S) (cAxu_nn S)) (BfA_nn S)))
          (atomMul_nn (cAeu_nn S) (BfA_nn S)))
        (atomMul_nn (atomMul_nn (atomMul_nn (halfAt_nn S) (xiAt_nn S)) (xiAt_nn S))
          (cAxx_nn S)))
      (atomMul_nn (xiAt_nn S) (cAex_nn S)))
    (atomMul_nn (halfAt_nn S) (cAee_nn S))
theorem T1_dec : S.κ ≤ (T1 S).k :=
  atomMul_dec S (dA_nn S)
    (atomAdd_nn (atomMul_nn (xiAt_nn S) (jAt_nn S)) (zAt_nn S)) (Or.inl (dA_le S))
theorem T2_dec : S.κ ≤ (T2 S).k :=
  atomMul_dec S (hAt_nn S)
    (atomAdd_nn (atomAdd_nn (atomMul_nn (dAu_nn S) (LfA_nn S))
      (atomMul_nn (xiAt_nn S) (dAx_nn S))) (dAe_nn S))
    (Or.inr (atomAdd_dec S
      (atomAdd_dec S
        (atomMul_dec S (dAu_nn S) (LfA_nn S) (Or.inl (dAu_le S)))
        (atomMul_dec S (xiAt_nn S) (dAx_nn S) (Or.inr (dAx_le S))))
      (dAe_le S)))
theorem T3_dec : S.κ ≤ (T3 S).k :=
  atomMul_dec S (dFu_nn S) (LfA_nn S) (Or.inl (dFu_le S))
theorem T4_dec : S.κ ≤ (T4 S).k :=
  atomMul_dec S (xiAt_nn S) (dFx_nn S) (Or.inr (dFx_le S))
theorem T5_dec : S.κ ≤ (T5 S).k := dFe_le S
theorem T6_dec : S.κ ≤ (T6 S).k :=
  atomMul_dec S (atomAdd_nn (atomMul_nn (cAu_nn S) (hAt_nn S)) (cFu_nn S))
    (layerQ1At_nn S) (Or.inr (layerQ1At_le S))
theorem T7_dec : S.κ ≤ (T7 S).k :=
  atomMul_dec S (atomSub_nn (A1fA_nn S) (cAt_nn S)) (layerQ1xiAt_nn S)
    (Or.inr (layerQ1xiAt_le S))
theorem T8_dec : S.κ ≤ (T8 S).k :=
  atomMul_dec S (A2fA_nn S) (layerPhiAt_nn S) (Or.inr (layerPhiAt_le S))
theorem T9_dec : S.κ ≤ (T9 S).k := layerQ0tAt_le S
theorem T10_dec : S.κ ≤ (T10 S).k :=
  atomMul_dec S (rAt_nn S) (layerQ0pAt_nn S) (Or.inr (layerQ0pAt_le S))
theorem S4A_dec : S.κ ≤ (S4A S).k := by
  simp only [S4A]
  refine atomAdd_dec S ?_ (T10_dec S)
  refine atomAdd_dec S ?_ (T9_dec S)
  refine atomAdd_dec S ?_ (T8_dec S)
  refine atomAdd_dec S ?_ (T7_dec S)
  refine atomAdd_dec S ?_ (T6_dec S)
  refine atomAdd_dec S ?_ (T5_dec S)
  refine atomAdd_dec S ?_ (T4_dec S)
  refine atomAdd_dec S ?_ (T3_dec S)
  exact atomAdd_dec S (T1_dec S) (T2_dec S)
end Decay
section Bridge
theorem A0f_at (S : SrcPack P φm φp p₀ E D side r) (z : ℝ × (ℝ × ℝ)) :
    A0f P φm φp D side z = full (sideA P side) (base4 P φm φp D side z) := rfl
theorem Abarf_at (S : SrcPack P φm φp p₀ E D side r) (z : ℝ × (ℝ × ℝ)) :
    Abarf P φm φp side z = full (sideA P side) (trace4 P φm φp side z.2.1) := rfl
theorem Abaruf_at (S : SrcPack P φm φp p₀ E D side r) (z : ℝ × (ℝ × ℝ)) :
    Abaruf P φm φp side E z = psiAu P E side (trace4 P φm φp side z.2.1) := rfl
theorem Abarxf_at (S : SrcPack P φm φp p₀ E D side r) (z : ℝ × (ℝ × ℝ)) :
    Abarxf P φm φp side E z = psiAx P E side (trace4 P φm φp side z.2.1) := rfl
theorem Abaref_at (S : SrcPack P φm φp p₀ E D side r) (z : ℝ × (ℝ × ℝ)) :
    Abaref P φm φp side E z = psiAe P E side (trace4 P φm φp side z.2.1) := rfl
theorem fbaruf_at (S : SrcPack P φm φp p₀ E D side r) (z : ℝ × (ℝ × ℝ)) :
    fbaruf P φm φp side E z = psiFu P E side (trace4 P φm φp side z.2.1) := rfl
theorem fbarxf_at (S : SrcPack P φm φp p₀ E D side r) (z : ℝ × (ℝ × ℝ)) :
    fbarxf P φm φp side E z = psiFx P E side (trace4 P φm φp side z.2.1) := rfl
theorem fbaref_at (S : SrcPack P φm φp p₀ E D side r) (z : ℝ × (ℝ × ℝ)) :
    fbaref P φm φp side E z = psiFe P E side (trace4 P φm φp side z.2.1) := rfl
theorem A02f_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    A02f P φm φp D side E z = psiAu P E side (base4 P φm φp D side z) :=
  dirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v := (((1 : ℝ), 0), 0)) S.i S.hQ0 hξ hp S.htube
theorem A12f_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    A12f P φm φp D side E z = psiAx P E side (base4 P φm φp D side z) :=
  dirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v := (((0 : ℝ), 1), 0)) S.i S.hQ0 hξ hp S.htube
theorem Ae2f_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    Ae2f P φm φp D side E z = psiAe P E side (base4 P φm φp D side z) :=
  dirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v := (((0 : ℝ), 0), 1)) S.i S.hQ0 hξ hp S.htube
theorem fu2f_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    fu2f P φm φp D side E z = psiFu P E side (base4 P φm φp D side z) :=
  fdirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v := (((1 : ℝ), 0), 0)) S.i S.hQ0 hξ hp S.htube
theorem fx2f_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    fx2f P φm φp D side E z = psiFx P E side (base4 P φm φp D side z) :=
  fdirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v := (((0 : ℝ), 1), 0)) S.i S.hQ0 hξ hp S.htube
theorem fe2f_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    fe2f P φm φp D side E z = psiFe P E side (base4 P φm φp D side z) :=
  fdirc_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v := (((0 : ℝ), 0), 1)) S.i S.hQ0 hξ hp S.htube
theorem A22f_uu_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    A22f P φm φp D side E (((1 : ℝ), 0), 0) (((1 : ℝ), 0), 0) z
      = psiAuu P E side (base4 P φm φp D side z) :=
  dirc2_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v1 := (((1 : ℝ), 0), 0)) (v2 := (((1 : ℝ), 0), 0))
    S.i S.hQ0 hξ hp S.htube
theorem A22f_xu_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    A22f P φm φp D side E (((0 : ℝ), 1), 0) (((1 : ℝ), 0), 0) z
      = psiAxu P E side (base4 P φm φp D side z) :=
  dirc2_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v1 := (((0 : ℝ), 1), 0)) (v2 := (((1 : ℝ), 0), 0))
    S.i S.hQ0 hξ hp S.htube
theorem A22f_eu_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    A22f P φm φp D side E (((0 : ℝ), 0), 1) (((1 : ℝ), 0), 0) z
      = psiAeu P E side (base4 P φm φp D side z) :=
  dirc2_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v1 := (((0 : ℝ), 0), 1)) (v2 := (((1 : ℝ), 0), 0))
    S.i S.hQ0 hξ hp S.htube
theorem A22f_xx_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    A22f P φm φp D side E (((0 : ℝ), 1), 0) (((0 : ℝ), 1), 0) z
      = psiAxx P E side (base4 P φm φp D side z) :=
  dirc2_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v1 := (((0 : ℝ), 1), 0)) (v2 := (((0 : ℝ), 1), 0))
    S.i S.hQ0 hξ hp S.htube
theorem A22f_ex_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    A22f P φm φp D side E (((0 : ℝ), 0), 1) (((0 : ℝ), 1), 0) z
      = psiAex P E side (base4 P φm φp D side z) :=
  dirc2_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v1 := (((0 : ℝ), 0), 1)) (v2 := (((0 : ℝ), 1), 0))
    S.i S.hQ0 hξ hp S.htube
theorem A22f_ee_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    A22f P φm φp D side E (((0 : ℝ), 0), 1) (((0 : ℝ), 0), 1) z
      = psiAee P E side (base4 P φm φp D side z) :=
  dirc2_eq_dir4 (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) (side := side)
    (D := D) (r := r) (z := z) (v1 := (((0 : ℝ), 0), 1)) (v2 := (((0 : ℝ), 0), 1))
    S.i S.hQ0 hξ hp S.htube
theorem Q0pf_at (S : SrcPack P φm φp p₀ E D side r) {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    Q0pf D side z = (S.layerQ0pAt).f z := (S.layerQ0pAt_f hξ hp).symm
end Bridge
section Ident
variable (S : SrcPack P φm φp p₀ E D side r)
theorem S4fun_eq_S4A_f {z : ℝ × (ℝ × ℝ)} (hξ : z.1 ∈ layerDomain side)
    (hp : |z.2.2 - p₀ z.2.1| < r) :
    S4fun P φm φp p₀ D side E z = (S4A S).f z := by
  simp only [S4fun, Lf, Bf, Mf, A1f, A2f]
  rw [A02f_at S hξ hp, A12f_at S hξ hp, Ae2f_at S hξ hp, fu2f_at S hξ hp, fx2f_at S hξ hp,
    fe2f_at S hξ hp, A22f_uu_at S hξ hp, A22f_xu_at S hξ hp, A22f_eu_at S hξ hp,
    A22f_xx_at S hξ hp, A22f_ex_at S hξ hp, A22f_ee_at S hξ hp,
    Abaruf_at S z, Abarxf_at S z, Abaref_at S z, fbaruf_at S z, fbarxf_at S z, fbaref_at S z,
    A0f_at S z, Abarf_at S z, Q0pf_at S hξ hp]
  simp only [S4A, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, LfA, BfA, MfA, A1fA, A2fA,
    atomMul_apply, atomAdd_apply, atomSub_apply,
    dA, dAu, dAx, dAe, dFu, dFx, dFe, cAu, cAx, cAe, cFu, cFx, cFe, cAuu, cAxu, cAeu, cAxx,
    cAex, cAee, hAt, wAt, vAt, cAt, rAt, jAt, zAt, xiAt, halfAt,
    SrcPack.chartAtom, SrcPack.diffAt, SrcPack.layerPhiAt, SrcPack.layerQ1At,
    SrcPack.layerQ1xiAt, SrcPack.layerQ0tAt, SrcPack.layerQ0pAt,
    hAtomOf, wAtomOf, vAtomOf, cAtomOf, rAtomOf, tAtomOf, tAtom, xiAtom, atomConst,
    idf, hf, wf, vf, cf, rhof, jf, zf, Phif, Q1f, Q1xif, Q0tf,
    psiAu, psiAx, psiAe, psiFu, psiFx, psiFe, psiAuu, psiAxu, psiAeu, psiAxx, psiAex, psiAee,
    familyT, familyP, familyXi]
  ring
end Ident
section Tail
variable (S : SrcPack P φm φp p₀ E D side r)
theorem exists_S4fun_tail3 (S : SrcPack P φm φp p₀ E D side r) :
    ∃ B₂ k₂ : ℝ, 0 < B₂ ∧ 0 < k₂ ∧ ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      |S4fun P φm φp p₀ D side E (ξ, (t, p))| ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
      |familyT (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p|
        ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
      |familyP (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p|
        ≤ B₂ * Real.exp (-k₂ * |ξ|) := by
  classical
  obtain ⟨Cpow, hCpow, hpow⟩ := pow_mul_exp_abs_le S.hκpos (S4A S).m
  have hCnn : (0 : ℝ) ≤ (S4A S).C := (S4A S).bf.Cnn
  have hDnn : (0 : ℝ) ≤ (S4A S).D := (S4A S).bt.Cnn
  refine ⟨((S4A S).C + (S4A S).D + 1) * Cpow, S.κ / 2, by positivity,
    by linarith [S.hκpos], ?_⟩
  intro ξ t p hξ hp
  have hz : (ξ, (t, p)) ∈ layerDomain side ×ˢ parameterDomain p₀ r := ⟨hξ, hp⟩

  have hbf := ((S4A S).bf.mono_k (S4A_dec S)).le (ξ, (t, p)) hz
  have hval : |S4fun P φm φp p₀ D side E (ξ, (t, p))|
      ≤ ((S4A S).C + (S4A S).D + 1) * Cpow * Real.exp (-(S.κ / 2) * |ξ|) := by
    rw [S4fun_eq_S4A_f S hξ hp]
    refine hbf.trans ?_
    have h1 : (S4A S).C * (1 + |ξ|) ^ (S4A S).m * Real.exp (-S.κ * |ξ|)
        ≤ (S4A S).C * (Cpow * Real.exp (-(S.κ / 2) * |ξ|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow ξ) hCnn
    have h2 : (S4A S).C * (Cpow * Real.exp (-(S.κ / 2) * |ξ|))
        ≤ ((S4A S).C + (S4A S).D + 1) * Cpow * Real.exp (-(S.κ / 2) * |ξ|) := by
      have hexp : (0 : ℝ) ≤ Real.exp (-(S.κ / 2) * |ξ|) := (Real.exp_pos _).le
      have hle : (S4A S).C ≤ (S4A S).C + (S4A S).D + 1 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hCnn hCpow.le) hexp, mul_nonneg hDnn hexp,
        mul_nonneg (le_of_lt hCpow) hexp]
    linarith

  have hevT : (fun s : ℝ => S4fun P φm φp p₀ D side E (ξ, (s, p)))
      =ᶠ[𝓝 t] fun s => (S4A S).f (ξ, (s, p)) := by
    have hcont : Continuous fun s : ℝ => |p - p₀ s| :=
      (continuous_const.sub (S.hp0c.comp continuous_id)).abs
    have hball : ∀ᶠ s : ℝ in 𝓝 t, |p - p₀ s| < r :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hp)
    filter_upwards [hball] with s hs
    exact S4fun_eq_S4A_f S hξ hs
  have hdt : familyT (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p
      = (S4A S).dt (ξ, (t, p)) := by
    have hd := ((S4A S).has_t (ξ, (t, p)) hz).deriv
    have hd' : deriv (fun s : ℝ => (S4A S).f (ξ, (s, p))) t = (S4A S).dt (ξ, (t, p)) := hd
    rw [show familyT (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p
      = deriv (fun s : ℝ => S4fun P φm φp p₀ D side E (ξ, (s, p))) t from rfl, hevT.deriv_eq, hd']
  have hbt := ((S4A S).bt.mono_k (S4A_dec S)).le (ξ, (t, p)) hz
  have hvalt : |familyT (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p|
      ≤ ((S4A S).C + (S4A S).D + 1) * Cpow * Real.exp (-(S.κ / 2) * |ξ|) := by
    rw [hdt]
    refine hbt.trans ?_
    have h1 : (S4A S).D * (1 + |ξ|) ^ (S4A S).m * Real.exp (-S.κ * |ξ|)
        ≤ (S4A S).D * (Cpow * Real.exp (-(S.κ / 2) * |ξ|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow ξ) hDnn
    have h2 : (S4A S).D * (Cpow * Real.exp (-(S.κ / 2) * |ξ|))
        ≤ ((S4A S).C + (S4A S).D + 1) * Cpow * Real.exp (-(S.κ / 2) * |ξ|) := by
      have hexp : (0 : ℝ) ≤ Real.exp (-(S.κ / 2) * |ξ|) := (Real.exp_pos _).le
      have hle : (S4A S).D ≤ (S4A S).C + (S4A S).D + 1 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hCnn hCpow.le) hexp, mul_nonneg hDnn hexp,
        mul_nonneg (le_of_lt hCpow) hexp]
    linarith

  have hevP : (fun s : ℝ => S4fun P φm φp p₀ D side E (ξ, (t, s)))
      =ᶠ[𝓝 p] fun s => (S4A S).f (ξ, (t, s)) := by
    have hcont : Continuous fun s : ℝ => |s - p₀ t| :=
      (continuous_id.sub continuous_const).abs
    have hball : ∀ᶠ s : ℝ in 𝓝 p, |s - p₀ t| < r :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hp)
    filter_upwards [hball] with s hs
    exact S4fun_eq_S4A_f S hξ hs
  have hdp : familyP (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p
      = (S4A S).dp (ξ, (t, p)) := by
    have hd := ((S4A S).has_p (ξ, (t, p)) hz).deriv
    have hd' : deriv (fun s : ℝ => (S4A S).f (ξ, (t, s))) p = (S4A S).dp (ξ, (t, p)) := hd
    rw [show familyP (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p
      = deriv (fun s : ℝ => S4fun P φm φp p₀ D side E (ξ, (t, s))) p from rfl, hevP.deriv_eq, hd']
  have hbp := ((S4A S).bp.mono_k (S4A_dec S)).le (ξ, (t, p)) hz
  have hvalp : |familyP (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p|
      ≤ ((S4A S).C + (S4A S).D + 1) * Cpow * Real.exp (-(S.κ / 2) * |ξ|) := by
    rw [hdp]
    refine hbp.trans ?_
    have h1 : (S4A S).D * (1 + |ξ|) ^ (S4A S).m * Real.exp (-S.κ * |ξ|)
        ≤ (S4A S).D * (Cpow * Real.exp (-(S.κ / 2) * |ξ|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow ξ) hDnn
    have h2 : (S4A S).D * (Cpow * Real.exp (-(S.κ / 2) * |ξ|))
        ≤ ((S4A S).C + (S4A S).D + 1) * Cpow * Real.exp (-(S.κ / 2) * |ξ|) := by
      have hexp : (0 : ℝ) ≤ Real.exp (-(S.κ / 2) * |ξ|) := (Real.exp_pos _).le
      have hle : (S4A S).D ≤ (S4A S).C + (S4A S).D + 1 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hCnn hCpow.le) hexp, mul_nonneg hDnn hexp,
        mul_nonneg (le_of_lt hCpow) hexp]
    linarith
  exact ⟨hval, hvalt, hvalp⟩
theorem exists_q2Source_tail3 (S : SrcPack P φm φp p₀ E D side r)
    (hSrc : ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      q2Source P φm φp p₀ E D side ξ t p = S4fun P φm φp p₀ D side E (ξ, (t, p))) :
    ∃ B₂ k₂ : ℝ, 0 < B₂ ∧ 0 < k₂ ∧ ∀ ξ t p : ℝ, ξ ∈ layerDomain side → |p - p₀ t| < r →
      |q2Source P φm φp p₀ E D side ξ t p| ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
      |familyT (q2Source P φm φp p₀ E D side) ξ t p| ≤ B₂ * Real.exp (-k₂ * |ξ|) ∧
      |familyP (q2Source P φm φp p₀ E D side) ξ t p| ≤ B₂ * Real.exp (-k₂ * |ξ|) := by
  obtain ⟨B₂, k₂, hB, hk, h⟩ := exists_S4fun_tail3 S
  refine ⟨B₂, k₂, hB, hk, fun ξ t p hξ hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ξ t p hξ hp
  have hevT : (fun s : ℝ => q2Source P φm φp p₀ E D side ξ s p)
      =ᶠ[𝓝 t] fun s => S4fun P φm φp p₀ D side E (ξ, (s, p)) := by
    have hcont : Continuous fun s : ℝ => |p - p₀ s| :=
      (continuous_const.sub (S.hp0c.comp continuous_id)).abs
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hp)] with s hs
    exact hSrc ξ s p hξ hs
  have hevP : (fun s : ℝ => q2Source P φm φp p₀ E D side ξ t s)
      =ᶠ[𝓝 p] fun s => S4fun P φm φp p₀ D side E (ξ, (t, s)) := by
    have hcont : Continuous fun s : ℝ => |s - p₀ t| :=
      (continuous_id.sub continuous_const).abs
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hp)] with s hs
    exact hSrc ξ t s hξ hs
  have hT : familyT (q2Source P φm φp p₀ E D side) ξ t p
      = familyT (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p := by
    simp only [familyT]
    exact hevT.deriv_eq
  have hP : familyP (q2Source P φm φp p₀ E D side) ξ t p
      = familyP (fun ξ t p => S4fun P φm φp p₀ D side E (ξ, (t, p))) ξ t p := by
    simp only [familyP]
    exact hevP.deriv_eq
  rw [hSrc ξ t p hξ hp, hT, hP]
  exact ⟨h1, h2, h3⟩
end Tail
end Rev128SecondOrderBarrier
