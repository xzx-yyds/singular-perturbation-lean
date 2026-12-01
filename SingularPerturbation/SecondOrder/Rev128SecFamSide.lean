import SingularPerturbation.SecondOrder.Rev128SecFamQ0

set_option autoImplicit false
open Set Filter
open MeasureTheory
open scoped Topology ContDiff intervalIntegral
open DiplomPhysical
open DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable {Qm Qp : Field}
noncomputable def clampState (P : EquationData) (u : ℝ) : ℝ :=
  max P.stateLo (min P.stateHi u)
theorem clampState_continuous (P : EquationData) : Continuous (clampState P) := by
  unfold clampState
  fun_prop
theorem clampState_mem (P : EquationData) (hle : P.stateLo ≤ P.stateHi) (u : ℝ) :
    clampState P u ∈ Icc P.stateLo P.stateHi := by
  unfold clampState
  exact ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
theorem clampState_eq (P : EquationData) {u : ℝ} (hu : u ∈ Icc P.stateLo P.stateHi) :
    clampState P u = u := by
  unfold clampState
  rw [min_eq_right hu.2, max_eq_right hu.1]
noncomputable def sideSlice (P : EquationData) (side : Side) (t : ℝ) : ℝ → ℝ :=
  match side with
  | .minus => fun u => P.Am u (P.x0 t) t 0
  | .plus => fun u => P.Ap u (P.x0 t) t 0
noncomputable def sideCoeff (P : EquationData) (side : Side) (t : ℝ) : ℝ → ℝ :=
  fun u => sideSlice P side t (clampState P u)
noncomputable def reflCoeff (A : ℝ → ℝ) : ℝ → ℝ := fun v => -A (-v)
theorem reflCoeff_continuous {A : ℝ → ℝ} (hA : Continuous A) :
    Continuous (reflCoeff A) := by
  unfold reflCoeff
  exact hA.comp continuous_neg |>.neg
theorem interface_mem_left (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    (P.x0 t, t) ∈ leftClosed P.x0 :=
  ⟨(i.h.geometry.interface_inside t).1.le, le_rfl⟩
theorem interface_mem_right (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    (P.x0 t, t) ∈ rightClosed P.x0 :=
  ⟨le_rfl, (i.h.geometry.interface_inside t).2.le⟩
theorem rangeM (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    φm (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
  i.h.range_m (P.x0 t, t) (interface_mem_left i t)
theorem rangeP (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    φp (P.x0 t) t ∈ Icc P.stateLo P.stateHi :=
  i.h.range_p (P.x0 t, t) (interface_mem_right i t)
theorem signM (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    0 < P.Am (φm (P.x0 t) t) (P.x0 t) t 0 :=
  i.h.sign_m (P.x0 t, t) (interface_mem_left i t)
theorem signP (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    P.Ap (φp (P.x0 t) t) (P.x0 t) t 0 < 0 :=
  i.h.sign_p (P.x0 t, t) (interface_mem_right i t)
theorem sideSlice_contDiffOn (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) :
    ContDiffOn ℝ 3 (sideSlice P side t) (Icc P.stateLo P.stateHi) := by
  have hleft : ∀ u ∈ Icc P.stateLo P.stateHi,
      (⟨(u, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) ∈ Kminus P E := by
    intro u hu
    exact ⟨⟨hu, interface_mem_left i t⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hright : ∀ u ∈ Icc P.stateLo P.stateHi,
      (⟨(u, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) ∈ Kplus P E := by
    intro u hu
    exact ⟨⟨hu, interface_mem_right i t⟩, ⟨le_rfl, i.hE.le⟩⟩
  have hmap : ContDiffOn ℝ 3 (fun u : ℝ => (⟨(u, P.x0 t, t), (0:ℝ)⟩ : BoxPoint))
      (Icc P.stateLo P.stateHi) := by fun_prop
  cases side
  · have h3 : ContDiffOn ℝ 3 (full P.Am) (Kminus P E) := i.hAm4.of_le (by norm_num)
    have hcomp := h3.comp hmap hleft
    simpa [sideSlice, full, Function.comp_def] using hcomp
  · have h3 : ContDiffOn ℝ 3 (full P.Ap) (Kplus P E) := i.hAp4.of_le (by norm_num)
    have hcomp := h3.comp hmap hright
    simpa [sideSlice, full, Function.comp_def] using hcomp
theorem sideCoeff_continuous (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) (t : ℝ) : Continuous (sideCoeff P side t) :=
  (sideSlice_contDiffOn i side t).continuousOn.comp_continuous
    (clampState_continuous P) (clampState_mem P i.h.geometry.state_order)
theorem FF_sideCoeff_eq (P : EquationData) (side : Side) (t : ℝ) {φ u : ℝ}
    (hφ : φ ∈ Icc P.stateLo P.stateHi) (hu : u ∈ Icc P.stateLo P.stateHi) :
    Diplom.FF (sideCoeff P side t) φ u = Diplom.FF (sideSlice P side t) φ u := by
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [sideCoeff, clampState_eq]
  rw [mem_uIcc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hφ.1.trans h1, h2.trans hu.2⟩
  · exact ⟨hu.1.trans h1, h2.trans hφ.2⟩
theorem famCoreM (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    FamCore (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) where
  cont := sideCoeff_continuous i .minus t
  lt := i.h.interface_order t
  hAφ := by
    have hφ := rangeM i t
    have hsign := signM i t
    have hgoal : sideCoeff P .minus t (φm (P.x0 t) t)
        = P.Am (φm (P.x0 t) t) (P.x0 t) t 0 := by
      simp only [sideCoeff, sideSlice, clampState_eq P hφ]
    rw [hgoal]
    exact hsign
  pos := by
    intro u hu
    have hφ := rangeM i t
    have hpm := rangeP i t
    have huI : u ∈ Icc P.stateLo P.stateHi := ⟨hφ.1.trans hu.1.le, hu.2.trans hpm.2⟩
    rw [FF_sideCoeff_eq P .minus t hφ huI, sideSlice]
    exact i.ph.1 t u hu
theorem famCoreP (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    FamCore (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) where
  cont := reflCoeff_continuous (sideCoeff_continuous i .plus t)
  lt := by linarith [i.h.interface_order t]
  hAφ := by
    have hc : clampState P (φp (P.x0 t) t) = φp (P.x0 t) t := clampState_eq P (rangeP i t)
    have hsign := signP i t
    have hgoal : reflCoeff (sideCoeff P .plus t) (-(φp (P.x0 t) t))
        = -P.Ap (φp (P.x0 t) t) (P.x0 t) t 0 := by
      simp only [reflCoeff, sideCoeff, sideSlice, neg_neg]
      rw [hc]
    rw [hgoal]
    linarith
  pos := by
    intro v hv
    have hφ := rangeP i t
    have hpm := rangeM i t
    have huI : -v ∈ Icc P.stateLo P.stateHi :=
      ⟨hpm.1.trans (by linarith [hv.2]), by linarith [hv.1, hφ.2]⟩
    have hrefl : Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) v
        = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t) (-v) :=
      (DiplomEngine.FirstOrderGeneral.Phase.FF_reflect (sideCoeff P .plus t) (φp (P.x0 t) t) v)
    rw [hrefl, FF_sideCoeff_eq P .plus t hφ huI, sideSlice]
    exact i.ph.2 t (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
noncomputable def Q0cand (P : EquationData) (φm φp : Field) : Side → Family
  | .minus => fun ξ t p => famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) ξ p
  | .plus => fun ξ t p =>
      - famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) (-ξ) (-p)
theorem Q0cand_range (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (side : Side) {ξ t p : ℝ} (hξ : ξ ∈ layerDomain side)
    (hlo : outer φm φp .minus (P.x0 t) t < p)
    (hhi : p < outer φm φp .plus (P.x0 t) t) :
    outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p ∈ Icc P.stateLo P.stateHi := by
  have hlo' : φm (P.x0 t) t < p := hlo
  have hhi' : p < φp (P.x0 t) t := hhi
  have hφ := rangeM i t
  have hφp := rangeP i t
  cases side
  · have hq := (famCoreM i t).famQ0_mem (p := p) ⟨hlo', hhi'⟩ hξ
    simp only [Q0cand, outer]
    constructor
    · linarith [hq.1, hφ.1]
    · linarith [hq.2, hφp.2]
  · have hq := (famCoreP i t).famQ0_mem (p := -p)
      (ξ := -ξ) ⟨by linarith [hhi'], by linarith [hlo']⟩ (by simpa [layerDomain] using hξ)
    simp only [Q0cand, outer]
    constructor
    · linarith [hq.2, hφ.1]
    · linarith [hq.1, hφp.2]
theorem Q0cand_boundary (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (side : Side) (t p : ℝ),
      outer φm φp .minus (P.x0 t) t < p → p < outer φm φp .plus (P.x0 t) t →
      Q0cand P φm φp side 0 t p = p - outer φm φp side (P.x0 t) t := by
  intro side t p hlo hhi
  have hlo' : φm (P.x0 t) t < p := hlo
  have hhi' : p < φp (P.x0 t) t := hhi
  cases side
  · exact (famCoreM i t).famQ0_boundary ⟨hlo', hhi'.le⟩
  · simp only [Q0cand, outer, neg_zero]
    rw [(famCoreP i t).famQ0_boundary (p := -p) ⟨by linarith [hhi'], by linarith [hlo']⟩]
    ring
theorem uniqueDiffWithinAt_Iic_zero {ξ : ℝ} (hξ : ξ ≤ 0) :
    UniqueDiffWithinAt ℝ (Iic (0:ℝ)) ξ := by
  rcases lt_or_eq_of_le hξ with hlt | heq
  · exact uniqueDiffWithinAt_of_mem_nhds (Iic_mem_nhds hlt)
  · subst heq
    exact uniqueDiffWithinAt_Iic 0
theorem derivWithin_Iic_eq_of_hasDerivAt {f : ℝ → ℝ} {ξ c : ℝ} (hξ : ξ ≤ 0)
    (hd : HasDerivAt f c ξ) : derivWithin f (Iic (0:ℝ)) ξ = c := by
  rcases lt_or_eq_of_le hξ with hlt | heq
  · rw [derivWithin_of_mem_nhds (Iic_mem_nhds hlt), hd.deriv]
  · subst heq
    exact (hd.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iic 0)
theorem hasDerivAt_neg_comp_neg {f : ℝ → ℝ} {c ξ : ℝ} (h : HasDerivAt f c (-ξ)) :
    HasDerivAt (fun z => -f (-z)) c ξ := by
  have h1 : HasDerivAt (fun z => f (-z)) (c * (-1)) ξ := h.comp ξ (hasDerivAt_neg ξ)
  have h2 : HasDerivAt (fun z => -f (-z)) (-(c * (-1))) ξ := h1.neg
  convert h2 using 1
  ring
theorem familyXiXi_of_hasDerivAt {A : ℝ → ℝ} {φ : ℝ} {f : ℝ → ℝ}
    (hcont : Continuous A)
    (hderiv : ∀ z ≤ 0, HasDerivAt f (Diplom.FF A φ (φ + f z)) z)
    {ξ : ℝ} (hξ : ξ ≤ 0) :
    derivWithin (fun z => derivWithin f (Iic 0) z) (Iic 0) ξ
      = A (φ + f ξ) * derivWithin f (Iic 0) ξ := by
  have hΦd : ∀ v, HasDerivAt (fun v => Diplom.FF A φ v) (A v) v := fun v =>
    Diplom.FF_hasDerivAt A φ v hcont
  have hXi : ∀ z ≤ 0, derivWithin f (Iic 0) z = Diplom.FF A φ (φ + f z) := by
    intro z hz
    rw [derivWithin_Iic_eq_of_hasDerivAt hz (hderiv z hz)]
  have hchain : HasDerivWithinAt (fun z => Diplom.FF A φ (φ + f z))
      (A (φ + f ξ) * Diplom.FF A φ (φ + f ξ)) (Iic 0) ξ := by
    have hinner : HasDerivWithinAt (fun z => φ + f z) (Diplom.FF A φ (φ + f ξ)) (Iic 0) ξ :=
      ((hderiv ξ hξ).const_add φ).hasDerivWithinAt
    exact (hΦd (φ + f ξ)).comp_hasDerivWithinAt ξ hinner
  have h2 : HasDerivWithinAt (fun z => derivWithin f (Iic 0) z)
      (A (φ + f ξ) * Diplom.FF A φ (φ + f ξ)) (Iic 0) ξ :=
    hchain.congr (fun z hz => hXi z hz) (hXi ξ hξ)
  rw [h2.derivWithin (uniqueDiffWithinAt_Iic_zero hξ), hXi ξ hξ]
theorem Q0cand_ode_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {ξ p : ℝ} (hξ : ξ ≤ 0) (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    familyXiXi (Iic 0) (Q0cand P φm φp .minus) ξ t p =
      P.Am (φm (P.x0 t) t + Q0cand P φm φp .minus ξ t p) (P.x0 t) t 0 *
        familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p := by
  have hcore := familyXiXi_of_hasDerivAt (A := sideCoeff P .minus t)
    (φ := φm (P.x0 t) t)
    (f := fun z => famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) z p)
    (sideCoeff_continuous i .minus t)
    (fun z hz => (famCoreM i t).famQ0_hasDerivAt (p := p) ⟨hlo, hhi⟩ hz) hξ
  have hqmem := (famCoreM i t).famQ0_mem (p := p) ⟨hlo, hhi⟩ hξ
  have hφ := rangeM i t
  have hφp := rangeP i t
  have huI : φm (P.x0 t) t
      + famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) ξ p
      ∈ Icc P.stateLo P.stateHi :=
    ⟨by linarith [hqmem.1, hφ.1], by linarith [hqmem.2, hφp.2]⟩
  have hclamp : sideCoeff P .minus t
      (φm (P.x0 t) t + famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) ξ p)
      = P.Am (φm (P.x0 t) t
        + famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) ξ p) (P.x0 t) t 0 := by
    simp only [sideCoeff, sideSlice, clampState_eq P huI]
  simpa only [familyXiXi, familyXi, Q0cand, hclamp] using hcore
theorem uniqueDiffWithinAt_Ici_zero {ξ : ℝ} (hξ : 0 ≤ ξ) :
    UniqueDiffWithinAt ℝ (Ici (0:ℝ)) ξ := by
  rcases lt_or_eq_of_le hξ with hlt | heq
  · exact uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds hlt)
  · subst heq
    exact uniqueDiffWithinAt_Ici 0
theorem derivWithin_Ici_eq_of_hasDerivAt {f : ℝ → ℝ} {ξ c : ℝ} (hξ : 0 ≤ ξ)
    (hd : HasDerivAt f c ξ) : derivWithin f (Ici (0:ℝ)) ξ = c := by
  rcases lt_or_eq_of_le hξ with hlt | heq
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hlt), hd.deriv]
  · subst heq
    exact (hd.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici 0)
theorem familyXiXi_of_hasDerivAt_right {A : ℝ → ℝ} {φ : ℝ} {f : ℝ → ℝ}
    (hcont : Continuous A)
    (hderiv : ∀ z, 0 ≤ z → HasDerivAt f (Diplom.FF A φ (φ + f z)) z)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    derivWithin (fun z => derivWithin f (Ici 0) z) (Ici 0) ξ
      = A (φ + f ξ) * derivWithin f (Ici 0) ξ := by
  have hΦd : ∀ v, HasDerivAt (fun v => Diplom.FF A φ v) (A v) v := fun v =>
    Diplom.FF_hasDerivAt A φ v hcont
  have hXi : ∀ z, 0 ≤ z → derivWithin f (Ici 0) z = Diplom.FF A φ (φ + f z) := by
    intro z hz
    rw [derivWithin_Ici_eq_of_hasDerivAt hz (hderiv z hz)]
  have hchain : HasDerivWithinAt (fun z => Diplom.FF A φ (φ + f z))
      (A (φ + f ξ) * Diplom.FF A φ (φ + f ξ)) (Ici 0) ξ := by
    have hinner : HasDerivWithinAt (fun z => φ + f z) (Diplom.FF A φ (φ + f ξ)) (Ici 0) ξ :=
      ((hderiv ξ hξ).const_add φ).hasDerivWithinAt
    exact (hΦd (φ + f ξ)).comp_hasDerivWithinAt ξ hinner
  have h2 : HasDerivWithinAt (fun z => derivWithin f (Ici 0) z)
      (A (φ + f ξ) * Diplom.FF A φ (φ + f ξ)) (Ici 0) ξ :=
    hchain.congr (fun z hz => hXi z hz) (hXi ξ hξ)
  rw [h2.derivWithin (uniqueDiffWithinAt_Ici_zero hξ), hXi ξ hξ]
theorem FF_reflCoeff (A : ℝ → ℝ) (φ w : ℝ) :
    Diplom.FF (reflCoeff A) (-φ) w = Diplom.FF A φ (-w) :=
  DiplomEngine.FirstOrderGeneral.Phase.FF_reflect A φ w
theorem Q0cand_ode_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {ξ p : ℝ} (hξ : 0 ≤ ξ) (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    familyXiXi (Ici 0) (Q0cand P φm φp .plus) ξ t p =
      P.Ap (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) (P.x0 t) t 0 *
        familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p := by
  have hcore := familyXiXi_of_hasDerivAt_right
    (A := sideCoeff P .plus t) (φ := φp (P.x0 t) t)
    (f := fun z => - famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
      (-(φm (P.x0 t) t)) (-z) (-p))
    (sideCoeff_continuous i .plus t)
    (fun z hz => ?_) hξ
  · have hqmem := (famCoreP i t).famQ0_mem (p := -p) (ξ := -ξ)
      ⟨by linarith [hhi], by linarith [hlo]⟩ (by linarith)
    have hφ := rangeM i t
    have hφp := rangeP i t
    have huI : φp (P.x0 t) t
        + -famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) (-ξ) (-p)
        ∈ Icc P.stateLo P.stateHi :=
      ⟨by linarith [hqmem.2, hφ.1], by linarith [hqmem.1, hφp.2]⟩
    have hclamp : sideCoeff P .plus t
        (φp (P.x0 t) t
          + -famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t))
            (-ξ) (-p))
        = P.Ap (φp (P.x0 t) t
          + -famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t))
            (-ξ) (-p)) (P.x0 t) t 0 := by
      simp only [sideCoeff, sideSlice, clampState_eq P huI]
    simpa only [familyXiXi, familyXi, Q0cand, hclamp] using hcore
  ·
    have hp' : (-p) ∈ Ioo (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) :=
      ⟨by linarith [hhi], by linarith [hlo]⟩
    have hd := (famCoreP i t).famQ0_hasDerivAt (p := -p) hp' (ξ := -z) (by linarith)
    have hneg := hasDerivAt_neg_comp_neg hd
    have hval : Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
        (-(φp (P.x0 t) t)
          + famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) (-z) (-p))
        = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t)
          (φp (P.x0 t) t
            + -famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) (-z) (-p)) := by
      rw [FF_reflCoeff]
      congr 1
      ring
    rw [hval] at hneg
    exact hneg
theorem Q0cand_ode (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
      outer φm φp .minus (P.x0 t) t < p → p < outer φm φp .plus (P.x0 t) t →
      familyXiXi (layerDomain side) (Q0cand P φm φp side) ξ t p =
        sideA P side (outer φm φp side (P.x0 t) t + Q0cand P φm φp side ξ t p)
            (P.x0 t) t 0 *
          familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p := by
  intro side ξ t p hξ hlo hhi
  have hlo' : φm (P.x0 t) t < p := hlo
  have hhi' : p < φp (P.x0 t) t := hhi
  cases side
  · exact Q0cand_ode_minus i t hξ hlo' hhi'
  · exact Q0cand_ode_plus i t hξ hlo' hhi'
theorem Q0cand_bridge_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {ξ p : ℝ} (hξ : ξ ≤ 0) (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    deriv (fun q => Q0cand P φm φp .minus ξ t q) p =
      familyXi (Iic 0) (Q0cand P φm φp .minus) ξ t p /
        familyXi (Iic 0) (Q0cand P φm φp .minus) 0 t p := by
  have hc := famCoreM i t
  have hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := ⟨hlo, hhi⟩
  have h1 : deriv (fun y => famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) y p) ξ
      = derivWithin (fun y => famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) y p)
        (Iic 0) ξ := by
    rw [derivWithin_Iic_eq_of_hasDerivAt hξ (hc.famQ0_hasDerivAt (p := p) hp hξ)]
    exact (hc.famQ0_hasDerivAt (p := p) hp hξ).deriv
  have h2 : deriv (fun y => famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) y p) 0
      = derivWithin (fun y => famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) y p)
        (Iic 0) 0 := by
    rw [derivWithin_Iic_eq_of_hasDerivAt (le_refl (0:ℝ))
      (hc.famQ0_hasDerivAt (p := p) hp (le_refl (0:ℝ)))]
    exact (hc.famQ0_hasDerivAt (p := p) hp (le_refl (0:ℝ))).deriv
  simp only [Q0cand, familyXi]
  rw [← h1, ← h2]
  exact hc.famQ0_parameter_bridge (p := p) hp hξ
theorem Q0cand_bridge_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {ξ p : ℝ} (hξ : 0 ≤ ξ) (hlo : φm (P.x0 t) t < p) (hhi : p < φp (P.x0 t) t) :
    deriv (fun q => Q0cand P φm φp .plus ξ t q) p =
      familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p /
        familyXi (Ici 0) (Q0cand P φm φp .plus) 0 t p := by
  have hc := famCoreP i t
  have hp' : (-p) ∈ Ioo (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) :=
    ⟨by linarith [hhi], by linarith [hlo]⟩
  have hnumAll : ∀ η : ℝ, 0 ≤ η →
      derivWithin (fun y => -famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
          (-(φm (P.x0 t) t)) (-y) (-p)) (Ici 0) η
        = deriv (fun y => famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
            (-(φm (P.x0 t) t)) y (-p)) (-η) := by
    intro η hη
    have hdη := hc.famQ0_hasDerivAt (p := -p) hp' (ξ := -η) (by linarith)
    rw [derivWithin_Ici_eq_of_hasDerivAt hη (hasDerivAt_neg_comp_neg hdη), hdη.deriv]
  have hdp : HasDerivAt (fun q => famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
        (-(φm (P.x0 t) t)) (-ξ) q)
      (Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
          (famInv (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t))
            (-ξ + famPsi (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) (-p)))
        * (Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-p))⁻¹) (-p) :=
    hc.famQ0_parameter_hasDerivAt (p := -p) hp' (ξ := -ξ) (by linarith)
  have hpar : deriv (fun q => -famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
        (-(φm (P.x0 t) t)) (-ξ) (-q)) p
      = deriv (fun q => famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
          (-(φm (P.x0 t) t)) (-ξ) q) (-p) := by
    rw [(hasDerivAt_neg_comp_neg hdp).deriv, hdp.deriv]
  have hden : derivWithin (fun y => -famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
        (-(φm (P.x0 t) t)) (-y) (-p)) (Ici 0) 0
      = deriv (fun y => famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
          (-(φm (P.x0 t) t)) y (-p)) 0 := by
    simpa only [neg_zero] using hnumAll 0 (le_refl (0:ℝ))
  simp only [Q0cand, familyXi]
  rw [hpar, hnumAll ξ hξ, hden, hc.famQ0_parameter_bridge (p := -p) hp' (ξ := -ξ) (by linarith)]
theorem Q0cand_parameter_bridge (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (side : Side) (ξ t p : ℝ), ξ ∈ layerDomain side →
      outer φm φp .minus (P.x0 t) t < p → p < outer φm φp .plus (P.x0 t) t →
      familyP (Q0cand P φm φp side) ξ t p =
        familyXi (layerDomain side) (Q0cand P φm φp side) ξ t p /
          familyXi (layerDomain side) (Q0cand P φm φp side) 0 t p := by
  intro side ξ t p hξ hlo hhi
  have hlo' : φm (P.x0 t) t < p := hlo
  have hhi' : p < φp (P.x0 t) t := hhi
  simp only [familyP]
  cases side
  · exact Q0cand_bridge_minus i t hξ hlo' hhi'
  · exact Q0cand_bridge_plus i t hξ hlo' hhi'
theorem sideCoeff_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (t : ℝ) :
    sideCoeff P side (t + P.T) = sideCoeff P side t := by
  funext u
  have hx : P.x0 (t + P.T) = P.x0 t := i.h.geometry.interface_periodic t
  cases side
  · have hz : (⟨(clampState P u, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) ∈ Kminus P E :=
      ⟨⟨clampState_mem P i.h.geometry.state_order u, interface_mem_left i t⟩, ⟨le_rfl, i.hE.le⟩⟩
    have hp := i.pAm (⟨(clampState P u, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) hz
    simp only [sideCoeff, sideSlice, hx]
    simpa only [full] using hp
  · have hz : (⟨(clampState P u, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) ∈ Kplus P E :=
      ⟨⟨clampState_mem P i.h.geometry.state_order u, interface_mem_right i t⟩, ⟨le_rfl, i.hE.le⟩⟩
    have hp := i.pAp (⟨(clampState P u, P.x0 t, t), (0:ℝ)⟩ : BoxPoint) hz
    simp only [sideCoeff, sideSlice, hx]
    simpa only [full] using hp
theorem Q0cand_periodic (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ∀ (side : Side) (ξ t p : ℝ),
      Q0cand P φm φp side ξ (t + P.T) p = Q0cand P φm φp side ξ t p := by
  intro side ξ t p
  have hφ : φm (P.x0 (t + P.T)) (t + P.T) = φm (P.x0 t) t := by
    rw [i.h.geometry.interface_periodic t]
    exact i.h.periodic_m (P.x0 t, t) (interface_mem_left i t)
  have hφp : φp (P.x0 (t + P.T)) (t + P.T) = φp (P.x0 t) t := by
    rw [i.h.geometry.interface_periodic t]
    exact i.h.periodic_p (P.x0 t, t) (interface_mem_right i t)
  have hA : sideCoeff P side (t + P.T) = sideCoeff P side t := sideCoeff_periodic i side t
  cases side
  · simp only [Q0cand, hA, hφ, hφp]
  · simp only [Q0cand, hA, hφ, hφp]
theorem Q0cand_identify (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (q : DiplomPhysical.Pullback.FirstMatch.Fixed P φm φp p₀ Qm Qp) (ξ t : ℝ) :
    (ξ ≤ 0 → Q0cand P φm φp .minus ξ t (p₀ t) = Qm ξ t) ∧
      (0 ≤ ξ → Q0cand P φm φp .plus ξ t (p₀ t) = Qp ξ t) := by
  have hp₀ : p₀ t ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := i.tr.in_interval t
  have hφ := rangeM i t
  have hφp := rangeP i t
  constructor
  · intro hξ
    have hL := q.L t
    have hUm : ∀ z ≤ 0, φm (P.x0 t) t + Qm z t ∈ Icc P.stateLo P.stateHi := by
      intro z hz
      obtain ⟨h1, h2⟩ := hL.amplitude z hz
      exact ⟨by linarith [hφ.1], by linarith [h1, h2, hp₀.2, hφp.2]⟩
    have hmain : (fun z => Qm z t) ξ
        = famQ0 (sideCoeff P .minus t) (φm (P.x0 t) t) (φp (P.x0 t) t) ξ (p₀ t) :=
      (famCoreM i t).famQ0_identify hp₀ (Q := fun z => Qm z t)
        (by linarith [hL.match_value]) (fun z hz => by
          have hfi := hL.first_integral z hz
          have hFF := (FF_sideCoeff_eq P .minus t hφ (hUm z hz)).symm
          simp only [sideSlice] at hFF
          rw [hFF] at hfi
          exact hfi)
        (fun z hz => (hL.amplitude z hz).1) (fun z hz => (hL.amplitude z hz).2) ξ hξ
    simpa only [Q0cand] using hmain.symm
  · intro hξ
    have hR := q.R t
    have hUm : ∀ w ≤ 0, φp (P.x0 t) t + Qp (-w) t ∈ Icc P.stateLo P.stateHi := by
      intro w hw
      obtain ⟨h1, h2⟩ := hR.amplitude (-w) (by linarith)
      exact ⟨by linarith [hφ.1, hp₀.1, h1], by linarith [h2, hφp.2]⟩
    have hmain : (fun w => -Qp (-w) t) (-ξ)
        = famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t))
            (-ξ) (-(p₀ t)) :=
      (famCoreP i t).famQ0_identify ⟨by linarith [hp₀.2], by linarith [hp₀.1]⟩
        (Q := fun w => -Qp (-w) t) (by simp only [neg_zero]; linarith [hR.match_value]) (fun w hw => by
          have hfi := hR.first_integral (-w) (by linarith)
          have hneg := hasDerivAt_neg_comp_neg hfi
          have hFFv : Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
              (-(φp (P.x0 t) t) + -Qp (-w) t)
              = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t) (φp (P.x0 t) t + Qp (-w) t) := by
            rw [FF_reflCoeff]
            congr 1
            ring
          have hFF2 := (FF_sideCoeff_eq P .plus t hφp (hUm w hw)).symm
          simp only [sideSlice] at hFF2
          rw [hFF2, ← hFFv] at hneg
          exact hneg)
        (fun w hw => by
          obtain ⟨h1, h2⟩ := hR.amplitude (-w) (by linarith)
          linarith)
        (fun w hw => by
          obtain ⟨h1, h2⟩ := hR.amplitude (-w) (by linarith)
          linarith) (-ξ) (by linarith)
    have hstep : famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t))
        (-ξ) (-(p₀ t)) = -Qp ξ t := by
      rw [← hmain]
      simp only [neg_neg]
    simp only [Q0cand]
    rw [hstep]
    ring
theorem Q0cand_continuousOn_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => Q0cand P φm φp .minus z.1 t z.2)
      (Iic 0 ×ˢ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) := by
  simpa only [Q0cand] using (famCoreM i t).continuousOn_famQ0
theorem Q0cand_continuousOn_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => Q0cand P φm φp .plus z.1 t z.2)
      (Ici 0 ×ˢ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) := by
  have hbase := (famCoreP i t).continuousOn_famQ0
  have hcont : ContinuousOn (fun z : ℝ × ℝ =>
      famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t))
        (-z.1) (-z.2)) (Ici 0 ×ˢ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) := by
    have hmap : Continuous (fun z : ℝ × ℝ => (-z.1, -z.2)) := by fun_prop
    refine hbase.comp hmap.continuousOn ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [mem_Ici, mem_Ioo] at ha hb
    exact ⟨mem_Iic.mpr (by linarith), ⟨by linarith [hb.2], by linarith [hb.1]⟩⟩
  refine hcont.neg.congr ?_
  intro z _
  rfl
theorem Q0cand_slope_minus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hcb : ∀ u ∈ Ioc (φm (P.x0 t) t) (φp (P.x0 t) t),
      c * (u - φm (P.x0 t) t) ≤ Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) u) :
    ∀ p ∈ Ioo (φm (P.x0 t) t + q) (φp (P.x0 t) t),
      c * q ≤ familyXi (Iic 0) (Q0cand P φm φp .minus) 0 t p := by
  intro p hp
  have hpmem : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) := ⟨by linarith [hp.1], hp.2⟩
  have hval : familyXi (Iic 0) (Q0cand P φm φp .minus) 0 t p
      = Diplom.FF (sideCoeff P .minus t) (φm (P.x0 t) t) p := by
    simp only [familyXi, Q0cand]
    rw [derivWithin_Iic_eq_of_hasDerivAt (le_refl (0:ℝ))
      ((famCoreM i t).famQ0_hasDerivAt (p := p) hpmem (le_refl (0:ℝ))),
      (famCoreM i t).famQ0_boundary (p := p) ⟨hpmem.1, hpmem.2.le⟩]
    congr 1
    ring
  rw [hval]
  exact (famCoreM i t).famQ0_slope_lower hc hq hcb p ⟨hp.1.le, hp.2.le⟩
theorem Q0cand_xi_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {ξ p : ℝ} (hξ : 0 ≤ ξ) (hp : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t)) :
    familyXi (Ici 0) (Q0cand P φm φp .plus) ξ t p
      = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t)
          (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := by
  have hp' : (-p) ∈ Ioo (-(φp (P.x0 t) t)) (-(φm (P.x0 t) t)) :=
    ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hd := (famCoreP i t).famQ0_hasDerivAt (p := -p) hp' (ξ := -ξ) (by linarith)
  have hneg := hasDerivAt_neg_comp_neg hd
  have hFFv : Diplom.FF (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
      (-(φp (P.x0 t) t) + famQ0 (reflCoeff (sideCoeff P .plus t)) (-(φp (P.x0 t) t))
        (-(φm (P.x0 t) t)) (-ξ) (-p))
      = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t)
        (φp (P.x0 t) t + Q0cand P φm φp .plus ξ t p) := by
    rw [FF_reflCoeff]
    congr 1
    simp only [Q0cand]
    ring
  simp only [familyXi, Q0cand]
  rw [derivWithin_Ici_eq_of_hasDerivAt hξ hneg, hFFv]
  simp only [Q0cand]
theorem Q0cand_slope_plus (i : SecondBarrierInputsSimple P φm φp p₀ E) (t : ℝ)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hcb : ∀ u ∈ Ico (φm (P.x0 t) t) (φp (P.x0 t) t),
      c * (φp (P.x0 t) t - u) ≤ Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t) u) :
    ∀ p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t - q),
      c * q ≤ familyXi (Ici 0) (Q0cand P φm φp .plus) 0 t p := by
  intro p hp
  have hpmem : p ∈ Ioo (φm (P.x0 t) t) (φp (P.x0 t) t) :=
    ⟨hp.1, by linarith [hp.2, hq]⟩
  have hval : familyXi (Ici 0) (Q0cand P φm φp .plus) 0 t p
      = Diplom.FF (sideCoeff P .plus t) (φp (P.x0 t) t) p := by
    rw [Q0cand_xi_plus i t (le_refl (0:ℝ)) hpmem]
    have hb := (famCoreP i t).famQ0_boundary (p := -p) ⟨by linarith [hpmem.2], by linarith [hpmem.1]⟩
    have harg : φp (P.x0 t) t + Q0cand P φm φp .plus 0 t p = p := by
      simp only [Q0cand, neg_zero]
      rw [hb]
      ring
    rw [harg]
  rw [hval]
  have hpIco : p ∈ Ico (φm (P.x0 t) t) (φp (P.x0 t) t) := ⟨hp.1.le, hpmem.2⟩
  have h1 := hcb p hpIco
  have h2 : q ≤ φp (P.x0 t) t - p := by linarith [hp.2]
  nlinarith [hc]
end Rev128SecondOrderBarrier
