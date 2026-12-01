import SingularPerturbation.SecondOrder.Rev128SecQ2Atoms

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.RegularData DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.SideJets
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ} {side : Side} {r : ℝ}
variable {J : Set ℝ} {Q : Family}
theorem parameterDomain_eq_abs (p₀ : ℝ → ℝ) (r : ℝ) :
    parameterDomain p₀ r = {p : ℝ × ℝ | |p.2 - p₀ p.1| < r} := by
  ext p; rfl
theorem isOpen_parameterDomain (hp0 : Continuous p₀) (r : ℝ) :
    IsOpen (parameterDomain p₀ r) := by
  rw [parameterDomain_eq_abs]
  have hc : Continuous fun p : ℝ × ℝ => |p.2 - p₀ p.1| :=
    ((continuous_snd.sub (hp0.comp continuous_fst))).abs
  exact isOpen_Iio.preimage hc
theorem uniqueDiffOn_parDom (hp0 : Continuous p₀) (hJ : UniqueDiffOn ℝ J) (r : ℝ) :
    UniqueDiffOn ℝ (parDom J p₀ r) :=
  hJ.prod (isOpen_parameterDomain hp0 r).uniqueDiffOn
theorem uniqueDiffOn_parDom_left (hp0 : Continuous p₀) (side : Side) (r : ℝ) :
    UniqueDiffOn ℝ (parDom (layerDomain side) p₀ r) := by
  cases side with
  | minus => simpa only [layerDomain] using uniqueDiffOn_parDom hp0 (uniqueDiffOn_Iic 0) r
  | plus => simpa only [layerDomain] using uniqueDiffOn_parDom hp0 (uniqueDiffOn_Ici 0) r
theorem parDom_axis_t (hp0 : Continuous p₀) {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r) :
    ∀ᶠ s : ℝ in 𝓝 z.2.1, (z.1, (s, z.2.2)) ∈ parDom J p₀ r := by
  have hcont : Continuous fun s : ℝ => |z.2.2 - p₀ s| :=
    (continuous_const.sub (hp0.comp continuous_id)).abs
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)] with s hs
  exact ⟨hz.1, hs⟩
theorem parDom_axis_p {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r) :
    ∀ᶠ s : ℝ in 𝓝 z.2.2, (z.1, (z.2.1, s)) ∈ parDom J p₀ r := by
  have hcont : Continuous fun s : ℝ => |s - p₀ z.2.1| := (continuous_id.sub continuous_const).abs
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)] with s hs
  exact ⟨hz.1, hs⟩
theorem parDom_axis_xi {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r) :
    MapsTo (fun y : ℝ => (y, (z.2.1, z.2.2))) J (parDom J p₀ r) :=
  fun _ hy => ⟨hy, hz.2⟩
theorem axisT_eq_fderivWithin {F : ℝ × (ℝ × ℝ) → ℝ} (hp0 : Continuous p₀) {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ parDom J p₀ r) (hF : ContDiffWithinAt ℝ 1 F (parDom J p₀ r) z) :
    deriv (fun s : ℝ => F (z.1, (s, z.2.2))) z.2.1
      = fderivWithin ℝ F (parDom J p₀ r) z ((0 : ℝ), ((1 : ℝ), 0)) := by
  have hd : DifferentiableWithinAt ℝ F (parDom J p₀ r) z := hF.differentiableWithinAt one_ne_zero
  have hcurve : HasDerivAt (fun s : ℝ => (z.1, (s, z.2.2))) (((0 : ℝ), ((1 : ℝ), (0 : ℝ)))) z.2.1 :=
    (hasDerivAt_const z.2.1 z.1).prodMk ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
  exact (hd.hasFDerivWithinAt.comp_hasDerivAt z.2.1 hcurve (parDom_axis_t hp0 hz)).deriv
theorem axisP_eq_fderivWithin {F : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ parDom J p₀ r) (hF : ContDiffWithinAt ℝ 1 F (parDom J p₀ r) z) :
    deriv (fun s : ℝ => F (z.1, (z.2.1, s))) z.2.2
      = fderivWithin ℝ F (parDom J p₀ r) z ((0 : ℝ), ((0 : ℝ), 1)) := by
  have hd : DifferentiableWithinAt ℝ F (parDom J p₀ r) z := hF.differentiableWithinAt one_ne_zero
  have hcurve : HasDerivAt (fun s : ℝ => (z.1, (z.2.1, s))) (((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) z.2.2 :=
    (hasDerivAt_const z.2.2 z.1).prodMk ((hasDerivAt_const z.2.2 z.2.1).prodMk (hasDerivAt_id z.2.2))
  exact (hd.hasFDerivWithinAt.comp_hasDerivAt z.2.2 hcurve (parDom_axis_p hz)).deriv
theorem axisXi_eq_fderivWithin {F : ℝ × (ℝ × ℝ) → ℝ} {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ parDom J p₀ r) (hJ : UniqueDiffOn ℝ J) (hF : ContDiffWithinAt ℝ 1 F (parDom J p₀ r) z) :
    derivWithin (fun y : ℝ => F (y, (z.2.1, z.2.2))) J z.1
      = fderivWithin ℝ F (parDom J p₀ r) z ((1 : ℝ), ((0 : ℝ), 0)) := by
  have hd : DifferentiableWithinAt ℝ F (parDom J p₀ r) z := hF.differentiableWithinAt one_ne_zero
  have hcurve : HasDerivWithinAt (fun y : ℝ => (y, (z.2.1, z.2.2))) (((1 : ℝ), ((0 : ℝ), (0 : ℝ)))) J z.1 :=
    (hasDerivAt_id z.1).hasDerivWithinAt.prodMk
      ((hasDerivAt_const z.1 z.2.1).hasDerivWithinAt.prodMk (hasDerivAt_const z.1 z.2.2).hasDerivWithinAt)
  exact (hd.hasFDerivWithinAt.comp_hasDerivWithinAt z.1 hcurve (parDom_axis_xi hz)).derivWithin
    (hJ z.1 hz.1)
theorem familyT_eq_fderivWithin (hp0 : Continuous p₀) {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r)
    (hF : ContDiffWithinAt ℝ 1 (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z) :
    familyT Q z.1 z.2.1 z.2.2
      = fderivWithin ℝ (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z ((0 : ℝ), ((1 : ℝ), 0)) :=
  axisT_eq_fderivWithin hp0 hz hF
theorem familyP_eq_fderivWithin {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r)
    (hF : ContDiffWithinAt ℝ 1 (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z) :
    familyP Q z.1 z.2.1 z.2.2
      = fderivWithin ℝ (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z ((0 : ℝ), ((0 : ℝ), 1)) :=
  axisP_eq_fderivWithin hz hF
theorem familyXi_eq_fderivWithin {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r)
    (hJ : UniqueDiffOn ℝ J) (hF : ContDiffWithinAt ℝ 1 (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z) :
    familyXi J Q z.1 z.2.1 z.2.2
      = fderivWithin ℝ (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z ((1 : ℝ), ((0 : ℝ), 0)) :=
  axisXi_eq_fderivWithin hz hJ hF
theorem contDiffOn_jetAxis {n m : ℕ} (hm : m + 1 ≤ n) {F : ℝ × (ℝ × ℝ) → ℝ} {v : ℝ × (ℝ × ℝ)}
    (hF : ContDiffOn ℝ n F (parDom J p₀ r)) (hu : UniqueDiffOn ℝ (parDom J p₀ r)) :
    ContDiffOn ℝ m (fun z => fderivWithin ℝ F (parDom J p₀ r) z v) (parDom J p₀ r) :=
  (hF.fderivWithin hu (by exact_mod_cast hm)).clm_apply contDiffOn_const
theorem familyXi_jet_eq (z : ℝ × (ℝ × ℝ)) :
    familyJet J Q 1 0 0 z.1 z.2.1 z.2.2 = familyXi J Q z.1 z.2.1 z.2.2 := by
  simp only [familyJet, familyXi, iteratedDerivWithin_one, iteratedDeriv_zero]
theorem familyT_jet_eq (z : ℝ × (ℝ × ℝ)) :
    familyJet J Q 0 1 0 z.1 z.2.1 z.2.2 = familyT Q z.1 z.2.1 z.2.2 := by
  simp only [familyJet, familyT, iteratedDerivWithin_zero, iteratedDeriv_zero, iteratedDeriv_one]
theorem familyP_jet_eq (z : ℝ × (ℝ × ℝ)) :
    familyJet J Q 0 0 1 z.1 z.2.1 z.2.2 = familyP Q z.1 z.2.1 z.2.2 := by
  simp only [familyJet, familyP, iteratedDerivWithin_zero, iteratedDeriv_zero, iteratedDeriv_one]
theorem familyXi_jet_eq_at {ξ t p : ℝ} :
    familyJet J Q 1 0 0 ξ t p = familyXi J Q ξ t p := by
  simp only [familyJet, familyXi, iteratedDerivWithin_one, iteratedDeriv_zero]
theorem familyT_jet_eq_at {ξ t p : ℝ} :
    familyJet J Q 0 1 0 ξ t p = familyT Q ξ t p := by
  simp only [familyJet, familyT, iteratedDerivWithin_zero, iteratedDeriv_zero, iteratedDeriv_one]
theorem contDiffOn_familyXi {n : ℕ} (hn : 1 ≤ n) (hF : ContDiffOn ℝ n (fun z => Q z.1 z.2.1 z.2.2)
    (parDom J p₀ r)) (hu : UniqueDiffOn ℝ (parDom J p₀ r)) (hJ : UniqueDiffOn ℝ J) :
    ContDiffOn ℝ (n - 1) (fun z => familyXi J Q z.1 z.2.1 z.2.2) (parDom J p₀ r) := by
  have h := contDiffOn_jetAxis (J := J) (p₀ := p₀) (r := r) (n := n) (m := n - 1)
    (by omega) (F := fun z => Q z.1 z.2.1 z.2.2) (v := ((1 : ℝ), ((0 : ℝ), 0))) hF hu
  refine h.congr ?_
  intro z hz
  exact familyXi_eq_fderivWithin (J := J) (Q := Q) hz hJ
    ((hF z hz).of_le (by exact_mod_cast hn))
theorem contDiffOn_familyT {n : ℕ} (hn : 1 ≤ n) (hp0 : Continuous p₀) (hF : ContDiffOn ℝ n (fun z => Q z.1 z.2.1 z.2.2)
    (parDom J p₀ r)) (hu : UniqueDiffOn ℝ (parDom J p₀ r)) :
    ContDiffOn ℝ (n - 1) (fun z => familyT Q z.1 z.2.1 z.2.2) (parDom J p₀ r) := by
  have h := contDiffOn_jetAxis (J := J) (p₀ := p₀) (r := r) (n := n) (m := n - 1)
    (by omega) (F := fun z => Q z.1 z.2.1 z.2.2) (v := ((0 : ℝ), ((1 : ℝ), 0))) hF hu
  refine h.congr ?_
  intro z hz
  exact familyT_eq_fderivWithin (J := J) (Q := Q) (hp0 := hp0) (hz := hz)
    (hF := (hF z hz).of_le (by exact_mod_cast hn))
theorem contDiffOn_familyP {n : ℕ} (hn : 1 ≤ n) (hF : ContDiffOn ℝ n (fun z => Q z.1 z.2.1 z.2.2)
    (parDom J p₀ r)) (hu : UniqueDiffOn ℝ (parDom J p₀ r)) :
    ContDiffOn ℝ (n - 1) (fun z => familyP Q z.1 z.2.1 z.2.2) (parDom J p₀ r) := by
  have h := contDiffOn_jetAxis (J := J) (p₀ := p₀) (r := r) (n := n) (m := n - 1)
    (by omega) (F := fun z => Q z.1 z.2.1 z.2.2) (v := ((0 : ℝ), ((0 : ℝ), 1))) hF hu
  refine h.congr ?_
  intro z hz
  exact familyP_eq_fderivWithin (J := J) (Q := Q) (hz := hz)
    (hF := (hF z hz).of_le (by exact_mod_cast hn))
theorem familyJet_succ_t (z : ℝ × (ℝ × ℝ)) {a b : ℕ} :
    familyJet J Q a (b + 1) 0 z.1 z.2.1 z.2.2
      = deriv (fun s : ℝ => familyJet J Q a b 0 z.1 s z.2.2) z.2.1 := by
  have h1 : familyJet J Q a (b + 1) 0 z.1 z.2.1 z.2.2
      = iteratedDeriv (b + 1) (fun s : ℝ => iteratedDerivWithin a (fun y => Q y s z.2.2) J z.1) z.2.1 := by
    simp only [familyJet, iteratedDeriv_zero]
  rw [h1, iteratedDeriv_succ]
  rfl
theorem familyJet_succ_p (z : ℝ × (ℝ × ℝ)) {a b c : ℕ} :
    familyJet J Q a b (c + 1) z.1 z.2.1 z.2.2
      = deriv (fun q : ℝ => familyJet J Q a b c z.1 z.2.1 q) z.2.2 := by
  simp only [familyJet, iteratedDeriv_succ]
theorem hasDerivAt_tcurve (z : ℝ × (ℝ × ℝ)) :
    HasDerivAt (fun s : ℝ => (z.1, (s, z.2.2))) (((0 : ℝ), ((1 : ℝ), (0 : ℝ)))) z.2.1 :=
  (hasDerivAt_const z.2.1 z.1).prodMk ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
theorem hasDerivAt_pcurve (z : ℝ × (ℝ × ℝ)) :
    HasDerivAt (fun s : ℝ => (z.1, (z.2.1, s))) (((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) z.2.2 :=
  (hasDerivAt_const z.2.2 z.1).prodMk ((hasDerivAt_const z.2.2 z.2.1).prodMk (hasDerivAt_id z.2.2))
theorem alongT {F : ℝ × (ℝ × ℝ) → ℝ} {val : ℝ} (hp0 : Continuous p₀) {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ parDom J p₀ r) (hF : ContDiffWithinAt ℝ 1 F (parDom J p₀ r) z)
    (hval : (fderivWithin ℝ F (parDom J p₀ r) z) ((0 : ℝ), ((1 : ℝ), 0)) = val) :
    HasDerivAt (fun s : ℝ => F (z.1, (s, z.2.2))) val z.2.1 := by
  have hd : DifferentiableWithinAt ℝ F (parDom J p₀ r) z := hF.differentiableWithinAt one_ne_zero
  have hcomp := hd.hasFDerivWithinAt.comp_hasDerivAt z.2.1 (hasDerivAt_tcurve z) (parDom_axis_t hp0 hz)
  have hfun : (F ∘ (fun s : ℝ => (z.1, (s, z.2.2)))) = fun s : ℝ => F (z.1, (s, z.2.2)) := rfl
  rw [hfun, hval] at hcomp
  exact hcomp
theorem alongP {F : ℝ × (ℝ × ℝ) → ℝ} {val : ℝ} {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ parDom J p₀ r) (hF : ContDiffWithinAt ℝ 1 F (parDom J p₀ r) z)
    (hval : (fderivWithin ℝ F (parDom J p₀ r) z) ((0 : ℝ), ((0 : ℝ), 1)) = val) :
    HasDerivAt (fun s : ℝ => F (z.1, (z.2.1, s))) val z.2.2 := by
  have hd : DifferentiableWithinAt ℝ F (parDom J p₀ r) z := hF.differentiableWithinAt one_ne_zero
  have hcomp := hd.hasFDerivWithinAt.comp_hasDerivAt z.2.2 (hasDerivAt_pcurve z) (parDom_axis_p hz)
  have hfun : (F ∘ (fun s : ℝ => (z.1, (z.2.1, s)))) = fun s : ℝ => F (z.1, (z.2.1, s)) := rfl
  rw [hfun, hval] at hcomp
  exact hcomp
theorem familyT_hasDerivAt_t {n : ℕ} (hn : 2 ≤ n) (hp0 : Continuous p₀)
    (hF : ContDiffOn ℝ n (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r))
    (hu : UniqueDiffOn ℝ (parDom J p₀ r)) {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r) :
    HasDerivAt (fun s : ℝ => familyT Q z.1 s z.2.2)
      (familyJet J Q 0 2 0 z.1 z.2.1 z.2.2) z.2.1 := by
  have hCT : ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞ω) (fun z => familyT Q z.1 z.2.1 z.2.2) (parDom J p₀ r) :=
    contDiffOn_familyT (J := J) (Q := Q) (r := r) (n := n) (by omega) hp0 hF hu
  have hct : ContDiffWithinAt ℝ 1 (fun z => familyT Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z :=
    (hCT z hz).of_le (by exact_mod_cast (by omega : 1 ≤ n - 1))
  refine alongT (J := J) (p₀ := p₀) (r := r) (F := fun z => familyT Q z.1 z.2.1 z.2.2) hp0 hz hct ?_
  rw [← axisT_eq_fderivWithin (F := fun z => familyT Q z.1 z.2.1 z.2.2) hp0 hz hct, familyJet_succ_t]
  congr 1
  funext s
  exact (familyT_jet_eq_at (Q := Q) (J := J)).symm
theorem familyT_hasDerivAt_p {n : ℕ} (hn : 2 ≤ n) (hp0 : Continuous p₀)
    (hF : ContDiffOn ℝ n (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r))
    (hu : UniqueDiffOn ℝ (parDom J p₀ r)) {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r) :
    HasDerivAt (fun q : ℝ => familyT Q z.1 z.2.1 q)
      (familyJet J Q 0 1 1 z.1 z.2.1 z.2.2) z.2.2 := by
  have hCT : ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞ω) (fun z => familyT Q z.1 z.2.1 z.2.2) (parDom J p₀ r) :=
    contDiffOn_familyT (J := J) (Q := Q) (r := r) (n := n) (by omega) hp0 hF hu
  have hct : ContDiffWithinAt ℝ 1 (fun z => familyT Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z :=
    (hCT z hz).of_le (by exact_mod_cast (by omega : 1 ≤ n - 1))
  refine alongP (J := J) (p₀ := p₀) (r := r) (F := fun z => familyT Q z.1 z.2.1 z.2.2) hz hct ?_
  rw [← axisP_eq_fderivWithin (F := fun z => familyT Q z.1 z.2.1 z.2.2) hz hct, familyJet_succ_p]
  congr 1
  funext q
  exact (familyT_jet_eq_at (Q := Q) (J := J)).symm
theorem familyXi_hasDerivAt_t {n : ℕ} (hn : 2 ≤ n) (hp0 : Continuous p₀)
    (hF : ContDiffOn ℝ n (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r))
    (hu : UniqueDiffOn ℝ (parDom J p₀ r)) (hJ : UniqueDiffOn ℝ J)
    {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r) :
    HasDerivAt (fun s : ℝ => familyXi J Q z.1 s z.2.2)
      (familyJet J Q 1 1 0 z.1 z.2.1 z.2.2) z.2.1 := by
  have hCT : ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞ω) (fun z => familyXi J Q z.1 z.2.1 z.2.2) (parDom J p₀ r) :=
    contDiffOn_familyXi (J := J) (Q := Q) (r := r) (n := n) (by omega) hF hu hJ
  have hct : ContDiffWithinAt ℝ 1 (fun z => familyXi J Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z :=
    (hCT z hz).of_le (by exact_mod_cast (by omega : 1 ≤ n - 1))
  refine alongT (J := J) (p₀ := p₀) (r := r) (F := fun z => familyXi J Q z.1 z.2.1 z.2.2) hp0 hz hct ?_
  rw [← axisT_eq_fderivWithin (F := fun z => familyXi J Q z.1 z.2.1 z.2.2) hp0 hz hct, familyJet_succ_t]
  congr 1
  funext s
  exact (familyXi_jet_eq_at (Q := Q) (J := J)).symm
theorem familyXi_hasDerivAt_p {n : ℕ} (hn : 2 ≤ n)
    (hF : ContDiffOn ℝ n (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r))
    (hu : UniqueDiffOn ℝ (parDom J p₀ r)) (hJ : UniqueDiffOn ℝ J)
    {z : ℝ × (ℝ × ℝ)} (hz : z ∈ parDom J p₀ r) :
    HasDerivAt (fun q : ℝ => familyXi J Q z.1 z.2.1 q)
      (familyJet J Q 1 0 1 z.1 z.2.1 z.2.2) z.2.2 := by
  have hCT : ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞ω) (fun z => familyXi J Q z.1 z.2.1 z.2.2) (parDom J p₀ r) :=
    contDiffOn_familyXi (J := J) (Q := Q) (r := r) (n := n) (by omega) hF hu hJ
  have hct : ContDiffWithinAt ℝ 1 (fun z => familyXi J Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z :=
    (hCT z hz).of_le (by exact_mod_cast (by omega : 1 ≤ n - 1))
  refine alongP (J := J) (p₀ := p₀) (r := r) (F := fun z => familyXi J Q z.1 z.2.1 z.2.2) hz hct ?_
  rw [← axisP_eq_fderivWithin (F := fun z => familyXi J Q z.1 z.2.1 z.2.2) hz hct, familyJet_succ_p]
  congr 1
  funext q
  exact (familyXi_jet_eq_at (Q := Q) (J := J)).symm
theorem family_c_hasDerivAt_t (hp0 : Continuous p₀) {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ parDom J p₀ r) (hF : ContDiffWithinAt ℝ 1 (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z) :
    HasDerivAt (fun s : ℝ => Q z.1 s z.2.2) (familyT Q z.1 z.2.1 z.2.2) z.2.1 := by
  have hval : (fderivWithin ℝ (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z)
      ((0 : ℝ), ((1 : ℝ), 0)) = familyT Q z.1 z.2.1 z.2.2 :=
    (familyT_eq_fderivWithin (J := J) (Q := Q) hp0 hz hF).symm
  exact alongT (J := J) (p₀ := p₀) (r := r) (F := fun z => Q z.1 z.2.1 z.2.2) hp0 hz hF hval
theorem family_c_hasDerivAt_p {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ parDom J p₀ r) (hF : ContDiffWithinAt ℝ 1 (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z) :
    HasDerivAt (fun s : ℝ => Q z.1 z.2.1 s) (familyP Q z.1 z.2.1 z.2.2) z.2.2 := by
  have hval : (fderivWithin ℝ (fun z => Q z.1 z.2.1 z.2.2) (parDom J p₀ r) z)
      ((0 : ℝ), ((0 : ℝ), 1)) = familyP Q z.1 z.2.1 z.2.2 :=
    (familyP_eq_fderivWithin (J := J) (Q := Q) hz hF).symm
  exact alongP (J := J) (p₀ := p₀) (r := r) (F := fun z => Q z.1 z.2.1 z.2.2) hz hF hval
end Rev128SecondOrderBarrier
