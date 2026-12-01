import SingularPerturbation.SecondOrder.Rev128SecP1C2Coef

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstMatch
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
theorem boxComp_contDiff (side : Side) {n : ℕ∞ω} {g : BoxPoint → ℝ} {f : ℝ → BoxPoint}
    (hg : ContDiffOn ℝ n g (boxSet P E side)) (hf : ContDiff ℝ n f)
    (hmap : ∀ t, f t ∈ boxSet P E side) :
    ContDiff ℝ n (fun s => g (f s)) := by
  have h := hg.comp (hf.contDiffOn (s := univ)) (fun s _ => hmap s)
  exact contDiffOn_univ.mp (by simpa only [Function.comp_def] using h)
theorem ptET_contDiff_three (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (fun s => ptET P φm φp side s) :=
  ((outerT_contDiff (p₀ := p₀) i side)).prodMk
    (i.toInputs.hx.prodMk contDiff_id) |>.prodMk contDiff_const
noncomputable def phiA (P : EquationData) (A : Coeff) (s t : ℝ) : ℝ :=
  A s (P.x0 t) t 0
theorem phiA_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {A : Coeff} (hA : ContDiffOn ℝ 3 (full A) (boxSet P E side)) :
    ContDiffOn ℝ 3 (Function.uncurry (phiA P A))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hx3 : ContDiff ℝ 3 P.x0 := i.toInputs.hx
  have hcurve : ContDiffOn ℝ 3 (fun z : ℝ × ℝ => ((z.1, (P.x0 z.2, z.2)), (0:ℝ)))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (contDiffOn_fst.prodMk ((hx3.contDiffOn.comp contDiffOn_snd
      (fun z _ => mem_univ _)).prodMk contDiffOn_snd)).prodMk contDiffOn_const
  have h := hA.comp hcurve (fun z hz => by
    have hxmem : (P.x0 z.2, z.2) ∈ sideDomain P side := by
      have hins := i.toInputs.h.geometry.interface_inside z.2
      cases side with
      | minus => exact ⟨by linarith [hins.1], le_rfl⟩
      | plus => exact ⟨le_rfl, hins.2.le⟩
    exact ⟨⟨hz.1, hxmem⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩)
  refine h.congr ?_
  intro z _
  rfl
theorem valAe_contDiff_three (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (fun s => full (sideA P side) (ptET P φm φp side s)) := by
  have h4 : ContDiffOn ℝ 3 (full (sideA P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  exact boxComp_contDiff (P := P) (E := E) side h4 (ptET_contDiff_three (p₀ := p₀) i side)
    (fun s => ptET_mapsTo (p₀ := p₀) i side s)
theorem valFe_contDiff_three (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (fun s => full (sideF P side) (ptET P φm φp side s)) := by
  have h3 : ContDiffOn ℝ 3 (full (sideF P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hfm3
    | plus => exact i.hfp3
  exact boxComp_contDiff (P := P) (E := E) side h3 (ptET_contDiff_three (p₀ := p₀) i side)
    (fun s => ptET_mapsTo (p₀ := p₀) i side s)
theorem slopeT_contDiff_three (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiff ℝ 3 (slopeT P φm φp side) :=
  (valFe_contDiff_three (p₀ := p₀) i side).neg.div (valAe_contDiff_three (p₀ := p₀) i side)
    (fun t => outerCoeff_ne_zero (p₀ := p₀) i side t)
noncomputable def slopeField (P : EquationData) (φm φp : Field) (side : Side) :
    ℝ → ℝ → ℝ :=
  fun _ t => slopeT P φm φp side t
theorem slopeField_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (Function.uncurry (slopeField P φm φp side))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have h2 : ContDiffOn ℝ 3 (fun z : ℝ × ℝ => slopeT P φm φp side z.2) (univ : Set (ℝ × ℝ)) :=
    (slopeT_contDiff_three (p₀ := p₀) i side).comp_contDiffOn contDiffOn_snd
  refine (h2.mono (Set.subset_univ _)).congr ?_
  intro z _
  rfl
noncomputable def Kreg (P : EquationData) (φm φp : Field) (side : Side) (s t : ℝ) : ℝ :=
  phiA P (sideF P side) s t
    - phiA P (sideA P side) s t * (-slopeField P φm φp side s t)
theorem Kreg_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 3 (Function.uncurry (Kreg P φm φp side))
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := by
  have hA3 : ContDiffOn ℝ 3 (full (sideA P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hAm4.of_le (by norm_num)
    | plus => exact i.hAp4.of_le (by norm_num)
  have hF3 : ContDiffOn ℝ 3 (full (sideF P side)) (boxSet P E side) := by
    cases side with
    | minus => exact i.hfm3
    | plus => exact i.hfp3
  have hF := phiA_contDiffOn (p₀ := p₀) i side (A := sideF P side) hF3
  have hA := phiA_contDiffOn (p₀ := p₀) i side (A := sideA P side) hA3
  have hD := slopeField_contDiffOn (p₀ := p₀) i side
  refine (hF.sub (hA.mul hD.neg)).congr ?_
  intro z _
  show phiA P (sideF P side) z.1 z.2
      - phiA P (sideA P side) z.1 z.2 * (-slopeField P φm φp side z.1 z.2)
    = Function.uncurry (phiA P (sideF P side)) z
      - Function.uncurry (phiA P (sideA P side)) z * (-Function.uncurry (slopeField P φm φp side) z)
  rfl
theorem phiA_periodic {A : Coeff} (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (hper : PeriodicData A P.stateLo P.stateHi E P.T (sideDomain P side))
    {s : ℝ} (hs : s ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    phiA P A s (t + P.T) = phiA P A s t := by
  have hx : P.x0 (t + P.T) = P.x0 t := x0_periodic i t
  have hpt : ((s, (P.x0 t, t)), (0:ℝ)) ∈ box P.stateLo P.stateHi E (sideDomain P side) := by
    have hxmem : (P.x0 t, t) ∈ sideDomain P side := by
      have hins := i.toInputs.h.geometry.interface_inside t
      cases side with
      | minus => exact ⟨by linarith [hins.1], le_rfl⟩
      | plus => exact ⟨le_rfl, hins.2.le⟩
    exact ⟨⟨hs, hxmem⟩, ⟨le_rfl, i.toInputs.hE.le⟩⟩
  simp only [phiA, hx]
  exact hper _ hpt
theorem Kreg_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {s : ℝ} (hs : s ∈ Icc P.stateLo P.stateHi) (t : ℝ) :
    Kreg P φm φp side s (t + P.T) = Kreg P φm φp side s t := by
  have hpA : PeriodicData (sideA P side) P.stateLo P.stateHi E P.T (sideDomain P side) := by
    cases side with
    | minus => exact i.toInputs.pAm
    | plus => exact i.toInputs.pAp
  have hpF : PeriodicData (sideF P side) P.stateLo P.stateHi E P.T (sideDomain P side) := by
    cases side with
    | minus => exact i.toInputs.pfm
    | plus => exact i.toInputs.pfp
  have hA := phiA_periodic (p₀ := p₀) i side hpA hs t
  have hF := phiA_periodic (p₀ := p₀) i side hpF hs t
  have hD : -slopeField P φm φp side s (t + P.T) = -slopeField P φm φp side s t := by
    simp only [slopeField, slopeT_periodic (p₀ := p₀) i side t]
  simp only [Kreg, hA, hF, hD]
noncomputable def dirK (P : EquationData) (j : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ℝ × ℝ → ℝ :=
  fun z => (fderivWithin ℝ j (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) z) v
theorem uniqueDiffOn_strip (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    UniqueDiffOn ℝ (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc (stateLo_lt_stateHi i)).prod uniqueDiffOn_univ
theorem dirK_contDiffOn_two (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {j : ℝ × ℝ → ℝ} {v : ℝ × ℝ}
    (hj : ContDiffOn ℝ 3 j (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ 2 (dirK P j v) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
  ((hj.fderivWithin (uniqueDiffOn_strip i) (by norm_num)).clm_apply contDiffOn_const)
theorem dirK_contDiffOn_one (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {j : ℝ × ℝ → ℝ} {v : ℝ × ℝ}
    (hj : ContDiffOn ℝ 2 j (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ 1 (dirK P j v) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
  ((hj.fderivWithin (uniqueDiffOn_strip i) (by norm_num)).clm_apply contDiffOn_const)
theorem dirK_continuousOn (i : SecondBarrierInputsSimple P φm φp p₀ E)
    {j : ℝ × ℝ → ℝ} {v : ℝ × ℝ}
    (hj : ContDiffOn ℝ 1 j (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ))) :
    ContinuousOn (dirK P j v) (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
  ((hj.fderivWithin (uniqueDiffOn_strip i) (m := 0) (by norm_num)).clm_apply
    contDiffOn_const).continuousOn
theorem dirK_periodic {j : ℝ × ℝ → ℝ} {v : ℝ × ℝ}
    (hj : ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, j (s, t + P.T) = j (s, t)) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      dirK P j v (s, t + P.T) = dirK P j v (s, t) := by
  intro s hs t
  set strip : Set (ℝ × ℝ) := Icc P.stateLo P.stateHi ×ˢ univ with hstrip
  have hmem : strip ∈ 𝓝 (s, t) := by
    refine Filter.mem_of_superset
      (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨hs, mem_univ t⟩) ?_
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz.1, mem_univ z.2⟩
  have hmem' : strip ∈ 𝓝 (s, t + P.T) := by
    refine Filter.mem_of_superset
      (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨hs, mem_univ _⟩) ?_
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz.1, mem_univ z.2⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_Ioo hs)
  have hev : j =ᶠ[𝓝 (s, t)] (fun z => j (z + ((0:ℝ), P.T))) := by
    filter_upwards [Metric.ball_mem_nhds (s, t) hε] with z hz
    obtain ⟨a, b⟩ := z
    have hz1 : a ∈ Ioo P.stateLo P.stateHi := by
      refine hεs ?_
      rw [Metric.mem_ball, Real.dist_eq]
      calc |a - s| = dist a s := rfl
        _ ≤ dist (a, b) (s, t) := by
            rw [Prod.dist_eq]
            exact le_max_left _ _
        _ < ε := by rwa [Metric.mem_ball] at hz
    have h := hj a hz1 b
    simpa using h.symm
  have hshift : fderiv ℝ (fun z : ℝ × ℝ => j (z + ((0:ℝ), P.T))) (s, t)
      = fderiv ℝ j (s, t + P.T) := by
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := j) (a := ((0:ℝ), P.T)) (x := (s, t))
    simpa using this
  have key : fderivWithin ℝ j strip (s, t + P.T) = fderivWithin ℝ j strip (s, t) := by
    rw [fderivWithin_of_mem_nhds hmem', fderivWithin_of_mem_nhds hmem, ← hshift,
      ← hev.fderiv_eq]
  show (fderivWithin ℝ j strip (s, t + P.T)) v = (fderivWithin ℝ j strip (s, t)) v
  rw [key]
theorem exists_strip_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) {g : ℝ × ℝ → ℝ}
    (hc : ContinuousOn g (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T))
    (hp : ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, g (s, t + P.T) = g (s, t)) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |g (s, t)| ≤ M := by
  have hT := i.toInputs.h.geometry.period_pos
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun s hs t => ?_⟩
  rw [periodic_reduce (f := fun u => g (s, u)) (fun u => hp s hs u) t]
  have hb := hM (s, t - ⌊t / P.T⌋ * P.T) ⟨Ioo_subset_Icc_self hs, periodic_offset_mem hT t⟩
  exact hb.trans (le_max_left _ _)
noncomputable def Kfun (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  Function.uncurry (Kreg P φm φp side)
noncomputable def Ku (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Kfun P φm φp side) ((1 : ℝ), (0:ℝ))
noncomputable def Kt (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Kfun P φm φp side) ((0 : ℝ), (1:ℝ))
noncomputable def Kuu (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Ku P φm φp side) ((1 : ℝ), (0:ℝ))
noncomputable def Kut (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Ku P φm φp side) ((0 : ℝ), (1:ℝ))
noncomputable def Ktu (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Kt P φm φp side) ((1 : ℝ), (0:ℝ))
noncomputable def Ktt (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Kt P φm φp side) ((0 : ℝ), (1:ℝ))
noncomputable def Kuuu (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Kuu P φm φp side) ((1 : ℝ), (0:ℝ))
noncomputable def Kuut (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Kut P φm φp side) ((1 : ℝ), (0:ℝ))
noncomputable def Kutt (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Ktt P φm φp side) ((1 : ℝ), (0:ℝ))
noncomputable def Ktuu (P : EquationData) (φm φp : Field) (side : Side) : ℝ × ℝ → ℝ :=
  dirK P (Ktu P φm φp side) ((1 : ℝ), (0:ℝ))
theorem Kfun_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, Kfun P φm φp side (s, t + P.T) = Kfun P φm φp side (s, t) :=
  fun _s hs t => Kreg_periodic (p₀ := p₀) i side (Ioo_subset_Icc_self hs) t
theorem Ku_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Ku P φm φp side (s, t + P.T) = Ku P φm φp side (s, t) :=
  dirK_periodic (Kfun_periodic (p₀ := p₀) i side)
theorem Kt_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Kt P φm φp side (s, t + P.T) = Kt P φm φp side (s, t) :=
  dirK_periodic (Kfun_periodic (p₀ := p₀) i side)
theorem Kuu_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Kuu P φm φp side (s, t + P.T) = Kuu P φm φp side (s, t) :=
  dirK_periodic (Ku_periodic (p₀ := p₀) i side)
theorem Kut_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Kut P φm φp side (s, t + P.T) = Kut P φm φp side (s, t) :=
  dirK_periodic (Ku_periodic (p₀ := p₀) i side)
theorem Ktu_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Ktu P φm φp side (s, t + P.T) = Ktu P φm φp side (s, t) :=
  dirK_periodic (Kt_periodic (p₀ := p₀) i side)
theorem Ktt_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Ktt P φm φp side (s, t + P.T) = Ktt P φm φp side (s, t) :=
  dirK_periodic (Kt_periodic (p₀ := p₀) i side)
theorem Kuuu_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Kuuu P φm φp side (s, t + P.T) = Kuuu P φm φp side (s, t) :=
  dirK_periodic (Kuu_periodic (p₀ := p₀) i side)
theorem Kuut_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Kuut P φm φp side (s, t + P.T) = Kuut P φm φp side (s, t) :=
  dirK_periodic (Kut_periodic (p₀ := p₀) i side)
theorem Kutt_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Kutt P φm φp side (s, t + P.T) = Kutt P φm φp side (s, t) :=
  dirK_periodic (Ktt_periodic (p₀ := p₀) i side)
theorem Ktuu_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t,
      Ktuu P φm φp side (s, t + P.T) = Ktuu P φm φp side (s, t) :=
  dirK_periodic (Ktu_periodic (p₀ := p₀) i side)
theorem mono_strip {g : ℝ × ℝ → ℝ} (h : ContinuousOn g (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ))) :
    ContinuousOn g (Icc P.stateLo P.stateHi ×ˢ Icc (0 : ℝ) P.T) :=
  h.mono (by intro z hz; exact ⟨hz.1, mem_univ _⟩)
theorem exists_Ku_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Ku P φm φp side (s, t)| ≤ M := by
  have h1 : ContDiffOn ℝ 1 (Kfun P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (Kreg_contDiffOn (p₀ := p₀) i side).of_le (m := 1) (by norm_num)
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i h1)) (Ku_periodic (p₀ := p₀) i side)
theorem exists_Kt_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Kt P φm φp side (s, t)| ≤ M := by
  have h1 : ContDiffOn ℝ 1 (Kfun P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (Kreg_contDiffOn (p₀ := p₀) i side).of_le (m := 1) (by norm_num)
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i h1)) (Kt_periodic (p₀ := p₀) i side)
theorem exists_Kuu_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Kuu P φm φp side (s, t)| ≤ M := by
  have h2 : ContDiffOn ℝ 2 (Ku P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_two (p₀ := p₀) i (Kreg_contDiffOn (p₀ := p₀) i side)
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i (h2.of_le (m := 1) (by norm_num))))
    (Kuu_periodic (p₀ := p₀) i side)
theorem exists_Kut_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Kut P φm φp side (s, t)| ≤ M := by
  have h2 : ContDiffOn ℝ 2 (Ku P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_two (p₀ := p₀) i (Kreg_contDiffOn (p₀ := p₀) i side)
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i (h2.of_le (m := 1) (by norm_num))))
    (Kut_periodic (p₀ := p₀) i side)
theorem exists_Ktu_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Ktu P φm φp side (s, t)| ≤ M := by
  have h2 : ContDiffOn ℝ 2 (Kt P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_two (p₀ := p₀) i (Kreg_contDiffOn (p₀ := p₀) i side)
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i (h2.of_le (m := 1) (by norm_num))))
    (Ktu_periodic (p₀ := p₀) i side)
theorem exists_Ktt_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Ktt P φm φp side (s, t)| ≤ M := by
  have h2 : ContDiffOn ℝ 2 (Kt P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_two (p₀ := p₀) i (Kreg_contDiffOn (p₀ := p₀) i side)
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i (h2.of_le (m := 1) (by norm_num))))
    (Ktt_periodic (p₀ := p₀) i side)
theorem exists_Kuuu_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Kuuu P φm φp side (s, t)| ≤ M := by
  have h2 : ContDiffOn ℝ 2 (Ku P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_two (p₀ := p₀) i (Kreg_contDiffOn (p₀ := p₀) i side)
  have h1 : ContDiffOn ℝ 1 (Kuu P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_one (p₀ := p₀) i h2
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i h1)) (Kuuu_periodic (p₀ := p₀) i side)
theorem exists_Kuut_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Kuut P φm φp side (s, t)| ≤ M := by
  have h2 : ContDiffOn ℝ 2 (Ku P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_two (p₀ := p₀) i (Kreg_contDiffOn (p₀ := p₀) i side)
  have h1 : ContDiffOn ℝ 1 (Kut P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_one (p₀ := p₀) i h2
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i h1)) (Kuut_periodic (p₀ := p₀) i side)
theorem exists_Ktuu_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Ktuu P φm φp side (s, t)| ≤ M := by
  have h2 : ContDiffOn ℝ 2 (Kt P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_two (p₀ := p₀) i (Kreg_contDiffOn (p₀ := p₀) i side)
  have h1 : ContDiffOn ℝ 1 (Ktu P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_one (p₀ := p₀) i h2
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i h1)) (Ktuu_periodic (p₀ := p₀) i side)
theorem exists_Kutt_bound (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |Kutt P φm φp side (s, t)| ≤ M := by
  have h1 : ContDiffOn ℝ 1 (Ktt P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    dirK_contDiffOn_one (p₀ := p₀) i
      (dirK_contDiffOn_two (p₀ := p₀) i (Kreg_contDiffOn (p₀ := p₀) i side))
  exact exists_strip_bound (p₀ := p₀) i (mono_strip (P := P)
    (dirK_continuousOn (p₀ := p₀) i h1))
    (Kutt_periodic (p₀ := p₀) i side)
theorem stateStrip_mem_nhds {s t : ℝ} (hs : s ∈ Ioo P.stateLo P.stateHi) :
    (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)) ∈ 𝓝 (s, t) :=
  Filter.mem_of_superset
    (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨hs, mem_univ t⟩)
    (by intro z hz; exact ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩)
theorem stateStrip_slice_mem_nhds {s : ℝ} (hs : s ∈ Ioo P.stateLo P.stateHi) :
    (Icc P.stateLo P.stateHi : Set ℝ) ∈ 𝓝 s :=
  Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hs) (fun _ hz => Ioo_subset_Icc_self hz)
theorem hasDerivAt_strip {j : ℝ × ℝ → ℝ} (hj : ContDiffOn ℝ 1 j
    (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)))
    {w : ℝ → ℝ} {w' t : ℝ} (hwt : w t ∈ Ioo P.stateLo P.stateHi)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => j (w s, s)) ((fderiv ℝ j (w t, t)) (w', 1)) t := by
  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (w t, t) :=
    stateStrip_mem_nhds (t := t) hwt
  have hd : DifferentiableAt ℝ j (w t, t) :=
    (hj.differentiableOn (by norm_num) (w t, t)
      ⟨Ioo_subset_Icc_self hwt, mem_univ t⟩).differentiableAt hmem
  have hcurve : HasDerivAt (fun s : ℝ => (w s, s)) (w', 1) t := by
    simpa only [id] using hw.prodMk (hasDerivAt_id t)
  exact hd.hasFDerivAt.comp_hasDerivAt (x := t) (f := fun s : ℝ => (w s, s)) hcurve
theorem fderiv_strip_split {j : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 z) (a b : ℝ) :
    (fderiv ℝ j z) (a, b)
      = a * dirK P j ((1 : ℝ), (0:ℝ)) z + b * dirK P j ((0 : ℝ), (1:ℝ)) z := by
  have hsplit : (a, b) = a • ((1 : ℝ), (0:ℝ)) + b • ((0 : ℝ), (1:ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  congr 2
  · rw [dirK, fderivWithin_of_mem_nhds hz]
  · rw [dirK, fderivWithin_of_mem_nhds hz]
theorem dirK_fst_eq_deriv {j : ℝ × ℝ → ℝ} (hj : ContDiffOn ℝ 1 j
    (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)))
    {s : ℝ} (hs : s ∈ Ioo P.stateLo P.stateHi) (t : ℝ) :
    dirK P j ((1 : ℝ), (0:ℝ)) (s, t) = deriv (fun s' => j (s', t)) s := by
  have hlt : P.stateLo < P.stateHi := lt_trans hs.1 hs.2
  have hU : UniqueDiffWithinAt ℝ (Icc P.stateLo P.stateHi) s :=
    (uniqueDiffOn_Icc hlt) s (Ioo_subset_Icc_self hs)
  have hd : DifferentiableWithinAt ℝ j (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) (s, t) :=
    hj.differentiableOn (by norm_num) (s, t) ⟨Ioo_subset_Icc_self hs, mem_univ t⟩
  have h1 : derivWithin (fun s' => j (s', t)) (Icc P.stateLo P.stateHi) s
      = dirK P j ((1 : ℝ), (0:ℝ)) (s, t) := by
    rw [dirK]
    exact fderivWithin_prod_apply_one_zero (S := (univ : Set ℝ))
      (Ioo_subset_Icc_self hs) (mem_univ t) hU hd
  rw [← h1, derivWithin_of_mem_nhds (stateStrip_slice_mem_nhds hs)]
theorem strip_mvt {j j1 : ℝ × ℝ → ℝ} (hj : ContDiffOn ℝ 1 j
    (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ))) {M : ℝ}
    (hderiv : ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, j1 (s, t) = deriv (fun s' => j (s', t)) s)
    (hM : ∀ s ∈ Ioo P.stateLo P.stateHi, ∀ t, |j1 (s, t)| ≤ M)
    {u e t : ℝ} (he : e ∈ Ioo P.stateLo P.stateHi) (hu : u ∈ Ioo P.stateLo P.stateHi) :
    |j (u, t) - j (e, t)| ≤ M * |u - e| := by
  have hconv : Convex ℝ (Ioo P.stateLo P.stateHi) := convex_Ioo _ _
  have hdiff : ∀ x ∈ Ioo P.stateLo P.stateHi,
      DifferentiableAt ℝ (fun s' => j (s', t)) x := by
    intro x hx
    have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (x, t) := stateStrip_mem_nhds (t := t) hx
    have hd : DifferentiableAt ℝ j (x, t) :=
      (hj.differentiableOn (by norm_num) (x, t)
        ⟨Ioo_subset_Icc_self hx, mem_univ t⟩).differentiableAt hmem
    have hcurve : HasDerivAt (fun s : ℝ => (s, t)) ((1:ℝ), (0:ℝ)) x := by
      simpa only [id] using (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hslice := hd.hasFDerivAt.comp_hasDerivAt (x := x) (f := fun s : ℝ => (s, t)) hcurve
    exact hslice.differentiableAt
  have hbound : ∀ x ∈ Ioo P.stateLo P.stateHi, ‖deriv (fun s' => j (s', t)) x‖ ≤ M := by
    intro x hx
    rw [Real.norm_eq_abs, ← hderiv x hx t]
    exact hM x hx t
  have h := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbound hu he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (j (e,t)) (j (u,t)),
    abs_sub_comm e u] at h
  exact h
theorem Kreg_outer_zero (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    Kreg P φm φp side (outerT P φm φp side t) t = 0 := by
  have hne : full (sideA P side) (ptET P φm φp side t) ≠ 0 :=
    outerCoeff_ne_zero (p₀ := p₀) i side t
  have hne' : sideA P side (outer φm φp side (P.x0 t) t) (P.x0 t) t 0 ≠ 0 := by
    simpa only [full, ptET, outerT] using hne
  have hfe : sideF P side (outerT P φm φp side t) (P.x0 t) t 0
      = full (sideF P side) (ptET P φm φp side t) := by
    simp only [full, ptET, outerT]
  have hae : sideA P side (outerT P φm φp side t) (P.x0 t) t 0
      = full (sideA P side) (ptET P φm φp side t) := by
    simp only [full, ptET, outerT]
  cases side with
  | minus =>
    rw [Kreg, phiA, phiA, slopeField, slopeT_def, hfe, hae]
    simp only [sideA] at hne
    simp only [sideA, sideF]
    field_simp
    ring
  | plus =>
    rw [Kreg, phiA, phiA, slopeField, slopeT_def, hfe, hae]
    simp only [sideA] at hne
    simp only [sideA, sideF]
    field_simp
    ring
noncomputable def Wfun (P : EquationData) (φm φp : Field) (p₀ : ℝ → ℝ) (E : ℝ) (side : Side)
    (corr : ℝ → ℝ) (x t : ℝ) : ℝ :=
  jetUBox P E side (ptAT P φm φp p₀ side x t) * (x * slopeT P φm φp side t + corr t)
    + jetXBox P E side (ptAT P φm φp p₀ side x t) * x
    + jetEBox P E side (ptAT P φm φp p₀ side x t) - speedT P t
theorem HmReg_split (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    (corr : ℝ → ℝ) (x t : ℝ) :
    HmReg P φm φp p₀ E side corr x t
      = Wfun P φm φp p₀ E side corr x t * psiT P φm φp p₀ side x t
        + (Kreg P φm φp side (uT P φm φp p₀ side x t) t
            - Kreg P φm φp side (outerT P φm φp side t) t) := by
  have hne : full (sideA P side) (ptET P φm φp side t) ≠ 0 :=
    outerCoeff_ne_zero (p₀ := p₀) i side t
  simp only [HmReg, Wfun, Kreg, phiA, uT, outerT, psiT, ptAT, ptET, slopeField, slopeT_def,
    full]
  field_simp
  ring
theorem Kreg_comp_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {w : ℝ → ℝ} {w' t : ℝ} (hwt : w t ∈ Ioo P.stateLo P.stateHi)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => Kreg P φm φp side (w s) s)
      (Ku P φm φp side (w t, t) * w' + Kt P φm φp side (w t, t)) t := by
  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (w t, t) :=
    stateStrip_mem_nhds (t := t) hwt
  have hK1 : ContDiffOn ℝ 1 (Kfun P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (Kreg_contDiffOn (p₀ := p₀) i side).of_le (m := 1) (by norm_num)
  have h1 := hasDerivAt_strip (P := P) hK1 (j := Kfun P φm φp side) (w := w) hwt hw
  rw [fderiv_strip_split (j := Kfun P φm φp side) hmem w' 1] at h1
  have hKu : dirK P (Kfun P φm φp side) ((1 : ℝ), (0:ℝ)) (w t, t)
      = Ku P φm φp side (w t, t) := rfl
  have hKt : dirK P (Kfun P φm φp side) ((0 : ℝ), (1:ℝ)) (w t, t)
      = Kt P φm φp side (w t, t) := rfl
  simp only [hKu, hKt, one_mul] at h1
  have hfun : (fun s => Kfun P φm φp side (w s, s))
      = fun s => Kreg P φm φp side (w s) s := rfl
  rw [hfun] at h1
  simpa only [mul_comm] using h1
theorem Kreg_comp_deriv (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {w : ℝ → ℝ} {t : ℝ} (hw : ContDiff ℝ 2 w) (hwt : w t ∈ Ioo P.stateLo P.stateHi) :
    deriv (fun s => Kreg P φm φp side (w s) s) t
      = Ku P φm φp side (w t, t) * deriv w t + Kt P φm φp side (w t, t) :=
  (Kreg_comp_hasDerivAt (p₀ := p₀) i side hwt
    ((hw.differentiable (by norm_num) t).hasDerivAt)).deriv
theorem Ku_comp_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {w : ℝ → ℝ} {w' t : ℝ} (hwt : w t ∈ Ioo P.stateLo P.stateHi)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => Ku P φm φp side (w s, s))
      (Kuu P φm φp side (w t, t) * w' + Kut P φm φp side (w t, t)) t := by
  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (w t, t) :=
    stateStrip_mem_nhds (t := t) hwt
  have h3 : ContDiffOn ℝ 3 (Kfun P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := Kreg_contDiffOn (p₀ := p₀) i side
  have hc : ContDiffOn ℝ 1 (Ku P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (dirK_contDiffOn_two (p₀ := p₀) i h3).of_le (m := 1) (by norm_num)
  have h1 := hasDerivAt_strip (P := P) hc (j := Ku P φm φp side) (w := w) hwt hw
  rw [fderiv_strip_split (j := Ku P φm φp side) hmem w' 1] at h1
  have h1a : dirK P (Ku P φm φp side) ((1 : ℝ), (0:ℝ)) (w t, t)
      = Kuu P φm φp side (w t, t) := rfl
  have h1b : dirK P (Ku P φm φp side) ((0 : ℝ), (1:ℝ)) (w t, t)
      = Kut P φm φp side (w t, t) := rfl

  simp only [h1a, h1b, one_mul] at h1
  simpa only [mul_comm] using h1
theorem Kt_comp_hasDerivAt (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {w : ℝ → ℝ} {w' t : ℝ} (hwt : w t ∈ Ioo P.stateLo P.stateHi)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => Kt P φm φp side (w s, s))
      (Ktu P φm φp side (w t, t) * w' + Ktt P φm φp side (w t, t)) t := by
  have hmem : (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) ∈ 𝓝 (w t, t) :=
    stateStrip_mem_nhds (t := t) hwt
  have h3 : ContDiffOn ℝ 3 (Kfun P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) := Kreg_contDiffOn (p₀ := p₀) i side
  have hc : ContDiffOn ℝ 1 (Kt P φm φp side)
      (Icc P.stateLo P.stateHi ×ˢ (univ : Set ℝ)) :=
    (dirK_contDiffOn_two (p₀ := p₀) i h3).of_le (m := 1) (by norm_num)
  have h1 := hasDerivAt_strip (P := P) hc (j := Kt P φm φp side) (w := w) hwt hw
  rw [fderiv_strip_split (j := Kt P φm φp side) hmem w' 1] at h1
  have h1a : dirK P (Kt P φm φp side) ((1 : ℝ), (0:ℝ)) (w t, t)
      = Ktu P φm φp side (w t, t) := rfl
  have h1b : dirK P (Kt P φm φp side) ((0 : ℝ), (1:ℝ)) (w t, t)
      = Ktt P φm φp side (w t, t) := rfl
  simp only [h1a, h1b, one_mul] at h1
  simpa only [mul_comm] using h1
theorem Kreg_comp_deriv2 (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side)
    {w : ℝ → ℝ} {t : ℝ} (hw : ContDiff ℝ 2 w) (hwt : w t ∈ Ioo P.stateLo P.stateHi) :
    deriv (fun s => deriv (fun v => Kreg P φm φp side (w v) v) s) t
      = Kuu P φm φp side (w t, t) * (deriv w t) ^ 2
        + Kut P φm φp side (w t, t) * deriv w t
        + Ku P φm φp side (w t, t) * iteratedDeriv 2 w t
        + Ktu P φm φp side (w t, t) * deriv w t
        + Ktt P φm φp side (w t, t) := by
  have hwcont : Continuous w := hw.continuous
  have hwin : ∀ᶠ s in 𝓝 t, w s ∈ Ioo P.stateLo P.stateHi := by
    have h1 : w ⁻¹' (Ioo P.stateLo P.stateHi) ∈ 𝓝 t :=
      hwcont.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Ioo hwt)
    exact h1
  have hev : (fun s => deriv (fun v => Kreg P φm φp side (w v) v) s)
      =ᶠ[𝓝 t] (fun s => Ku P φm φp side (w s, s) * deriv w s
        + Kt P φm φp side (w s, s)) := by
    filter_upwards [hwin] with s hs
    exact Kreg_comp_deriv (p₀ := p₀) i side hw hs
  rw [hev.deriv_eq]
  have hdw : DifferentiableAt ℝ (deriv w) t :=
    (contDiff_deriv_one hw).differentiable (by norm_num) t
  have hw' : HasDerivAt w (deriv w t) t := (hw.differentiable (by norm_num) t).hasDerivAt
  have h1 : HasDerivAt (fun s => Ku P φm φp side (w s, s) * deriv w s)
      ((Kuu P φm φp side (w t, t) * deriv w t + Kut P φm φp side (w t, t)) * deriv w t
        + Ku P φm φp side (w t, t) * deriv (deriv w) t) t :=
    (Ku_comp_hasDerivAt (p₀ := p₀) i side hwt hw').mul hdw.hasDerivAt
  have h2 : HasDerivAt (fun s => Kt P φm φp side (w s, s))
      (Ktu P φm φp side (w t, t) * deriv w t + Ktt P φm φp side (w t, t)) t :=
    Kt_comp_hasDerivAt (p₀ := p₀) i side hwt hw'
  have hsum := h1.add h2
  have hfun : (fun s => Ku P φm φp side (w s, s) * deriv w s + Kt P φm φp side (w s, s))
      = (fun s => Ku P φm φp side (w s, s) * deriv w s)
        + fun s => Kt P φm φp side (w s, s) := rfl
  rw [hfun, hsum.deriv, iteratedDeriv_two_eq]
  ring
end Rev128SecondOrderBarrier
