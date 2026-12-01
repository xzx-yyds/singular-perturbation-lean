import SingularPerturbation.SecondOrder.Rev128SecU2Fields

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.SideJets
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
variable {T : ℝ}
theorem strip_add_period (p : ℝ × ℝ) : (p + (0, T)) ∈ strip ↔ p ∈ strip := by
  simp only [strip, spatialInterval, mem_prod, mem_Icc, mem_univ, Prod.fst_add, Prod.snd_add,
    add_zero, and_true]
theorem box_add_period {l r E : ℝ} {D : Set (ℝ × ℝ)}
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ D ↔ p ∈ D) (z : BoxPoint) :
    z + ((0, 0, T), 0) ∈ box l r E D ↔ z ∈ box l r E D := by
  have eb (z : BoxPoint) : z + ((0, 0, T), 0) = ((z.1.1, z.1.2.1, z.1.2.2 + T), z.2) := by
    ext <;> simp
  rw [eb]
  exact and_congr (and_congr_right (fun _ => hd z.1.2)) Iff.rfl
theorem direction_box_periodic {l r E : ℝ} {D : Set (ℝ × ℝ)} {F : BoxPoint → ℝ}
    (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ D ↔ p ∈ D)
    (hF : ∀ z ∈ box l r E D, F (z + ((0, 0, T), 0)) = F z) (v : BoxPoint) :
    ∀ z ∈ box l r E D,
      direction (box l r E D) F v (z + ((0, 0, T), 0)) = direction (box l r E D) F v z :=
  direction_shift (box_add_period hd) hF v
theorem coordinate_periodicT {b : ℝ} {x₀ : ℝ → ℝ} (xp : ∀ t, x₀ (t + T) = x₀ t) (s t : ℝ) :
    coordinate b x₀ s (t + T) = coordinate b x₀ s t := by
  simp only [coordinate, xp]
theorem sideDomain_shift {P : EquationData} (xp : ∀ t, P.x0 (t + T) = P.x0 t) (side : Side) :
    ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ sideDomain P side ↔ p ∈ sideDomain P side := by
  intro p
  cases side with
  | minus => simp only [sideDomain, leftClosed, mem_ofPred_eq, xp p.2]
  | plus => simp only [sideDomain, rightClosed, mem_ofPred_eq, xp p.2]
theorem outer_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ p ∈ sideDomain P side,
      outer φm φp side p.1 (p.2 + P.T) = outer φm φp side p.1 p.2 := by
  cases side with
  | minus => exact fun p hp => i.toInputs.h.periodic_m p hp
  | plus => exact fun p hp => i.toInputs.h.periodic_p p hp
theorem sideA_periodicData {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    PeriodicData (sideA P side) P.stateLo P.stateHi E P.T (sideDomain P side) := by
  cases side with
  | minus => exact i.toInputs.pAm
  | plus => exact i.toInputs.pAp
theorem sideF_periodicData {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    PeriodicData (sideF P side) P.stateLo P.stateHi E P.T (sideDomain P side) := by
  cases side with
  | minus => exact i.toInputs.pfm
  | plus => exact i.toInputs.pfp
theorem coordinate_mem_sideDomain {P : EquationData}
    (hgeo : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1) (side : Side) {s : ℝ}
    (hs : s ∈ spatialInterval) (t : ℝ) :
    (coordinate (outerEndpoint side) P.x0 s t, t) ∈ sideDomain P side := by
  cases side with
  | minus => exact coordinate_left_closed P.x0 s t (hgeo t).1 hs
  | plus => exact coordinate_right_closed P.x0 s t (hgeo t).2 hs
theorem spaceField_periodicT {l r E : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {φ : Field}
    (hE : 0 ≤ E) (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ D ↔ p ∈ D)
    (hφ : ∀ p ∈ D, φ p.1 (p.2 + T) = φ p.1 p.2)
    (hr : MapsTo (Function.uncurry φ) D (Icc l r))
    (hA : PeriodicData A l r E T D) (hf : PeriodicData f l r E T D) :
    ∀ p ∈ D, Function.uncurry (spaceField A f φ) (p.1, p.2 + T)
      = Function.uncurry (spaceField A f φ) p := by
  intro p hp
  have hwA := (data_periodic hE hd hφ hr hA hA p hp).1
  have hwf := (data_periodic hE hd hφ hr hf hf p hp).1
  show -weightA f (Function.uncurry φ) (p.1, p.2 + T) / weightA A (Function.uncurry φ) (p.1, p.2 + T)
      = -weightA f (Function.uncurry φ) p / weightA A (Function.uncurry φ) p
  rw [hwA, hwf]
theorem sourceBox_periodicT {l r E : ℝ} {D : Set (ℝ × ℝ)} {A f : Coeff} {φ : Field}
    (hE : 0 ≤ E) (hd : ∀ p : ℝ × ℝ, (p.1, p.2 + T) ∈ D ↔ p ∈ D)
    (hφ : ∀ p ∈ D, φ p.1 (p.2 + T) = φ p.1 p.2)
    (hr : MapsTo (Function.uncurry φ) D (Icc l r))
    (hA : PeriodicData A l r E T D) (hf : PeriodicData f l r E T D) :
    ∀ p ∈ D, Function.uncurry (sourceBox D (box l r E D) A f φ) (p.1, p.2 + T)
      = Function.uncurry (sourceBox D (box l r E D) A f φ) p := by
  let K := box l r E D
  let a : ℝ × ℝ := (0, T)
  let b : BoxPoint := ((0, 0, T), 0)
  have e (p : ℝ × ℝ) : p + a = (p.1, p.2 + T) := by ext <;> simp [a]
  have eb (z : BoxPoint) : z + b = ((z.1.1, z.1.2.1, z.1.2.2 + T), z.2) := by ext <;> simp [b]
  have da (p : ℝ × ℝ) : p + a ∈ D ↔ p ∈ D := e p ▸ hd p
  have db (z : BoxPoint) : z + b ∈ K ↔ z ∈ K := by
    rw [eb]; exact and_congr (and_congr_right (fun _ => hd z.1.2)) Iff.rfl
  have hφ' : ∀ p ∈ D, φ (p + a).1 (p + a).2 = φ p.1 p.2 := fun p hp => e p ▸ hφ p hp
  have pg : ∀ p ∈ D, Function.uncurry (spaceField A f φ) (p + a)
      = Function.uncurry (spaceField A f φ) p := fun p hp => e p ▸ spaceField_periodicT hE hd hφ hr hA hf p hp
  have pd (v : ℝ × ℝ) : ∀ p ∈ D,
      direction D (Function.uncurry (spaceField A f φ)) v (p + a)
        = direction D (Function.uncurry (spaceField A f φ)) v p :=
    direction_shift da pg v
  have pφ (v : ℝ × ℝ) : ∀ p ∈ D, direction D (Function.uncurry φ) v (p + a)
      = direction D (Function.uncurry φ) v p := direction_shift da hφ' v
  have pb {B : Coeff} (hb : PeriodicData B l r E T D) : ∀ z ∈ K, full B (z + b) = full B z :=
    fun z hz => eb z ▸ hb z hz
  intro p hp
  have gz : graph (Function.uncurry φ) p ∈ K := ⟨⟨hr hp, hp⟩, le_rfl, hE⟩
  have ge : graph (Function.uncurry φ) (p.1, p.2 + T)
      = graph (Function.uncurry φ) p + b := by
    have hge : Function.uncurry φ (p.1, p.2 + T) = Function.uncurry φ p := by
      show φ p.1 (p.2 + T) = φ p.1 p.2
      exact hφ p hp
    rw [eb]
    simp only [graph, hge]
  have dq {B : Coeff} (hb : PeriodicData B l r E T D) (v : BoxPoint) :
      direction (box l r E D) (full B) v (graph (Function.uncurry φ) p + b)
        = direction (box l r E D) (full B) v (graph (Function.uncurry φ) p) :=
    direction_shift db (pb hb) v _ gz
  have hp' : (p.1, p.2 + T) = p + a := (e p).symm
  show direction D (Function.uncurry (spaceField A f φ)) (1, 0) (p.1, p.2 + T)
      - direction D (Function.uncurry φ) (0, 1) (p.1, p.2 + T)
      - direction K (full A) (0, 1) (graph (Function.uncurry φ) (p.1, p.2 + T))
          * direction D (Function.uncurry φ) (1, 0) (p.1, p.2 + T)
      - direction K (full f) (0, 1) (graph (Function.uncurry φ) (p.1, p.2 + T))
    = direction D (Function.uncurry (spaceField A f φ)) (1, 0) p
      - direction D (Function.uncurry φ) (0, 1) p
      - direction K (full A) (0, 1) (graph (Function.uncurry φ) p)
          * direction D (Function.uncurry φ) (1, 0) p
      - direction K (full f) (0, 1) (graph (Function.uncurry φ) p)
  rw [ge, hp', pd (1, 0) p hp, pφ (1, 0) p hp, pφ (0, 1) p hp,
    dq hA (0, 1), dq hf (0, 1)]
theorem u1H_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (u1H P φm φp E side s) P.T := by
  have hgeo := i.toInputs.h.geometry
  have hE : 0 ≤ E := i.toInputs.hE.le
  intro s hs t
  have hsrc := sourceBox_periodicT (T := P.T) (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := sideDomain P side) (A := sideA P side) (f := sideF P side) (φ := outer φm φp side)
    hE (sideDomain_shift hgeo.interface_periodic side) (outer_periodicT i side)
    (range_of_side i side) (sideA_periodicData i side) (sideF_periodicData i side)
    (coordinate (outerEndpoint side) P.x0 s t, t)
    (coordinate_mem_sideDomain hgeo.interface_inside side hs t)
  have hcoord : coordinate (outerEndpoint side) P.x0 s (t + P.T)
      = coordinate (outerEndpoint side) P.x0 s t :=
    coordinate_periodicT (T := P.T) hgeo.interface_periodic s t
  show corrHC2 P φm φp E side s (t + P.T) = corrHC2 P φm φp E side s t
  simp only [corrHC2, chartLift, hcoord]
  exact hsrc
theorem h2cU_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (h2cU P φm φp E side s) P.T := by
  have hgeo := i.toInputs.h.geometry
  have key := solve_on_strip (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) (b := outerEndpoint side) (T := P.T) (x₀ := P.x0)
    hgeo.period_pos i.toInputs.hx.continuous hgeo.interface_periodic
    (u1A_contDiffOn_two i side).continuousOn (u1W_contDiffOn_two i side).continuousOn
    (u1H_contDiffOn_two i side).continuousOn (u1A_ne i side)
    (fun s hs => ⟨u1A_periodicT i side s hs, u1W_periodicT i side s hs, u1H_periodicT i side s hs⟩)
  exact key.2.2.1
theorem h2cUx_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (h2cUx P φm φp E side s) P.T := by
  intro s hs t
  have ha := u1A_periodicT i side s hs t
  have hW := u1W_periodicT i side s hs t
  have hh := u1H_periodicT i side s hs t
  have hu : sol (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 s (t + P.T)
      = sol (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 s t := h2cU_periodicT i side s hs t
  show rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 s (t + P.T)
    = rhsOf (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 s t
  simp only [rhsOf, ha, hW, hh, hu]
theorem h2cPhiX_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (h2cPhiX P φm φp side s) P.T := by
  have hgeo := i.toInputs.h.geometry
  have hE : 0 ≤ E := i.toInputs.hE.le
  intro s hs t
  have hsp := spaceField_periodicT (T := P.T) (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := sideDomain P side) (A := sideA P side) (f := sideF P side) (φ := outer φm φp side)
    hE (sideDomain_shift hgeo.interface_periodic side) (outer_periodicT i side)
    (range_of_side i side) (sideA_periodicData i side) (sideF_periodicData i side)
    (coordinate (outerEndpoint side) P.x0 s t, t)
    (coordinate_mem_sideDomain hgeo.interface_inside side hs t)
  have hcoord : coordinate (outerEndpoint side) P.x0 s (t + P.T)
      = coordinate (outerEndpoint side) P.x0 s t :=
    coordinate_periodicT (T := P.T) hgeo.interface_periodic s t
  show chartLift (spaceField (sideA P side) (sideF P side) (outer φm φp side))
      (outerEndpoint side) P.x0 s (t + P.T)
    = chartLift (spaceField (sideA P side) (sideF P side) (outer φm φp side))
      (outerEndpoint side) P.x0 s t
  simp only [chartLift, hcoord]
  exact hsp
theorem field_direction_strip_periodicT {F : Field}
    (hF : ∀ s ∈ spatialInterval, Function.Periodic (F s) T) (v : ℝ × ℝ) :
    ∀ s ∈ spatialInterval,
      Function.Periodic (fun t => direction strip (Function.uncurry F) v (s, t)) T := by
  intro s hs t
  have hinv : ∀ p ∈ (strip : Set (ℝ × ℝ)),
      Function.uncurry F (p + (0, T)) = Function.uncurry F p := by
    intro p hp
    obtain ⟨y, r⟩ := p
    simp only [Prod.mk_add_mk, Function.uncurry_apply_pair, add_zero, hF y hp.1 r]
  have e2 : (s, t) + (0, T) = (s, t + T) := by simp
  have h := direction_shift (D := strip) (f := Function.uncurry F) (a := (0, T))
    strip_add_period hinv v (s, t) ⟨hs, trivial⟩
  simpa only [e2] using h
theorem u1AS_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (u1AS P φm φp E side s) P.T :=
  field_direction_strip_periodicT (u1A_periodicT i side) (1, 0)
theorem u1WS_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (u1WS P φm φp E side s) P.T :=
  field_direction_strip_periodicT (u1W_periodicT i side) (1, 0)
theorem u1HS_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (u1HS P φm φp E side s) P.T :=
  field_direction_strip_periodicT (u1H_periodicT i side) (1, 0)
theorem h2cDxx_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (h2cDxx P φm φp E side s) P.T := by
  intro s hs t
  have hA := u1A_periodicT i side s hs t
  have hW := u1W_periodicT i side s hs t
  have hH := u1H_periodicT i side s hs t
  have hAS := u1AS_periodicT i side s hs t
  have hWS := u1WS_periodicT i side s hs t
  have hHS := u1HS_periodicT i side s hs t
  have hU : sol (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 s (t + P.T)
      = sol (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 s t := h2cU_periodicT i side s hs t
  have hx : P.x0 (t + P.T) = P.x0 t := i.toInputs.h.geometry.interface_periodic t
  show rhsSlopeWidth (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
      (u1HS P φm φp E side) s (t + P.T) * (P.x0 (t + P.T) - outerEndpoint side)
    = rhsSlopeWidth (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 (u1AS P φm φp E side) (u1WS P φm φp E side)
      (u1HS P φm φp E side) s t * (P.x0 t - outerEndpoint side)
  simp only [rhsSlopeWidth, rhsSlope, hA, hW, hH, hAS, hWS, hHS, hU, hx]
theorem uIcc_mem_spatialInterval {s z : ℝ} (hs : s ∈ spatialInterval)
    (hz : z ∈ uIcc (0 : ℝ) s) : z ∈ spatialInterval := by
  have h0s : (0 : ℝ) ≤ s := hs.1
  rw [uIcc_of_le h0s] at hz
  exact ⟨hz.1, hz.2.trans hs.2⟩
theorem factor_congr {α β : ℝ → ℝ} {s : ℝ} (hs : s ∈ spatialInterval)
    (h : ∀ z ∈ spatialInterval, α z = β z) : factor α s = factor β s := by
  simp only [factor]
  congr 1
  exact intervalIntegral.integral_congr (fun z hz => h z (uIcc_mem_spatialInterval hs hz))
theorem integral_periodicT {g : ℝ → ℝ → ℝ} {s t : ℝ} (hs : s ∈ spatialInterval)
    (hg : ∀ z ∈ spatialInterval, g z (t + T) = g z t) :
    (∫ z in (0 : ℝ)..s, g z (t + T)) = ∫ z in (0 : ℝ)..s, g z t :=
  intervalIntegral.integral_congr (fun z hz => hg z (uIcc_mem_spatialInterval hs hz))
theorem deriv_periodicT {x₀ : ℝ → ℝ} (hx : ∀ t, x₀ (t + T) = x₀ t) (t : ℝ) :
    deriv x₀ (t + T) = deriv x₀ t := by
  have hfun : (fun z => x₀ (z + T)) = x₀ := funext hx
  have h := deriv_comp_add_const (f := x₀) (a := T) (x := t)
  rw [hfun] at h
  exact h.symm
theorem tDeriv_periodicT {A : ℝ → ℝ → ℝ} {z t : ℝ}
    (hA : ∀ z ∈ spatialInterval, ∀ r, A z (r + T) = A z r) :
    tDeriv A z (t + T) = tDeriv A z t := by
  by_cases hz : z ∈ spatialInterval
  · have hinv : ∀ p ∈ (strip : Set (ℝ × ℝ)),
        Function.uncurry A (p + (0, T)) = Function.uncurry A p := by
      intro p hp
      obtain ⟨y, r⟩ := p
      simp only [Prod.mk_add_mk, Function.uncurry_apply_pair, add_zero, hA y hp.1 r]
    have e2 : (z, t) + (0, T) = (z, t + T) := by simp
    have h := direction_shift (D := strip) (f := Function.uncurry A) (a := (0, T))
      strip_add_period hinv ((0, 1) : ℝ × ℝ) (z, t) ⟨hz, trivial⟩
    simpa only [e2, tDeriv] using h
  · have hcl : closure (strip : Set (ℝ × ℝ)) = spatialInterval ×ˢ (univ : Set ℝ) := by
      rw [strip, spatialInterval, closure_prod_eq, closure_Icc, closure_univ]
    have hout (r : ℝ) : (z, r) ∉ closure (strip : Set (ℝ × ℝ)) := by
      rw [hcl]; exact fun h => hz h.1
    have h1 : fderivWithin ℝ (Function.uncurry A) strip (z, t + T) = 0 :=
      fderivWithin_zero_of_notMem_closure (hout (t + T))
    have h2 : fderivWithin ℝ (Function.uncurry A) strip (z, t) = 0 :=
      fderivWithin_zero_of_notMem_closure (hout t)
    simp only [tDeriv, direction, h1, h2]
theorem quotDrift_periodicT {A B : ℝ → ℝ → ℝ} {z t : ℝ} (hz : z ∈ spatialInterval)
    (hA : ∀ z ∈ spatialInterval, ∀ r, A z (r + T) = A z r)
    (hB : ∀ z ∈ spatialInterval, ∀ r, B z (r + T) = B z r) :
    quotDrift A B z (t + T) = quotDrift A B z t := by
  have h1 := tDeriv_periodicT (T := T) hB (z := z) (t := t)
  have h2 := hB z hz t
  have h3 : (∫ w in (0 : ℝ)..z, tDeriv A w (t + T)) = ∫ w in (0 : ℝ)..z, tDeriv A w t :=
    intervalIntegral.integral_congr
      (fun w hw => tDeriv_periodicT (T := T) hA (z := w) (t := t))
  simp only [quotDrift, h1, h2, h3]
theorem varDrift_periodicT {A B : ℝ → ℝ → ℝ} {s t : ℝ} (hs : s ∈ spatialInterval)
    (hA : ∀ z ∈ spatialInterval, ∀ r, A z (r + T) = A z r)
    (hB : ∀ z ∈ spatialInterval, ∀ r, B z (r + T) = B z r) :
    varDrift A B 0 s (t + T) = varDrift A B 0 s t := by
  have hfac : factor (fun z => A z (t + T)) s = factor (fun z => A z t) s :=
    factor_congr hs (fun z hz => hA z hz t)
  have hfacg : ∀ z ∈ spatialInterval, factor (fun y => A y (t + T)) z = factor (fun y => A y t) z :=
    fun z hz => factor_congr hz (fun y hy => hA y hy t)
  have hIntA : (∫ z in (0 : ℝ)..s, tDeriv A z (t + T)) = ∫ z in (0 : ℝ)..s, tDeriv A z t :=
    intervalIntegral.integral_congr
      (fun z hz => tDeriv_periodicT (T := T) hA (z := z) (t := t))
  have hquot : ∀ z ∈ spatialInterval, chartQuot A B z (t + T) = chartQuot A B z t := by
    intro z hz
    simp only [chartQuot, hB z hz t, hfacg z hz]
  have hIntQ : (∫ z in (0 : ℝ)..s, chartQuot A B z (t + T))
      = ∫ z in (0 : ℝ)..s, chartQuot A B z t :=
    intervalIntegral.integral_congr (fun z hz => hquot z (uIcc_mem_spatialInterval hs hz))
  have hqd : ∀ z ∈ spatialInterval,
      quotDrift A B z (t + T) / factor (fun y => A y (t + T)) z
        = quotDrift A B z t / factor (fun y => A y t) z := by
    intro z hz
    simp only [quotDrift_periodicT hz hA hB, hfacg z hz]
  have hIntQd : (∫ z in (0 : ℝ)..s, quotDrift A B z (t + T) / factor (fun y => A y (t + T)) z)
      = ∫ z in (0 : ℝ)..s, quotDrift A B z t / factor (fun y => A y t) z :=
    intervalIntegral.integral_congr (fun z hz => hqd z (uIcc_mem_spatialInterval hs hz))
  simp only [varDrift, hfac, hIntA, hIntQ, hIntQd]
theorem h2cDt_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (h2cDt P φm φp E side s) P.T := by
  intro s hs t
  have hxp : ∀ r, P.x0 (r + P.T) = P.x0 r := i.toInputs.h.geometry.interface_periodic
  have hA := u1A_periodicT i side s hs t
  have hW := u1W_periodicT i side s hs t
  have hH := u1H_periodicT i side s hs t
  have hU : sol (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 s (t + P.T)
      = sol (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 s t := h2cU_periodicT i side s hs t
  have hslope : solSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 s (t + P.T)
      = solSlope (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
        (outerEndpoint side) P.x0 s t := by
    simp only [solSlope, hA, hW, hH, hU, hxp]
  have hcoord : coordinate (outerEndpoint side) P.x0 s (t + P.T)
      = coordinate (outerEndpoint side) P.x0 s t := coordinate_periodicT hxp s t
  have hvel : chartVel (outerEndpoint side) P.x0
        (coordinate (outerEndpoint side) P.x0 s (t + P.T)) (t + P.T)
      = chartVel (outerEndpoint side) P.x0 (coordinate (outerEndpoint side) P.x0 s t) t := by
    simp only [chartVel, hcoord, deriv_periodicT (T := P.T) hxp t, hxp]
  have hvA : ∀ z ∈ spatialInterval, ∀ r, solA (u1A P φm φp E side) (u1W P φm φp E side)
      (outerEndpoint side) P.x0 z (r + P.T)
      = solA (u1A P φm φp E side) (u1W P φm φp E side) (outerEndpoint side) P.x0 z r := by
    intro z hz r
    simp only [solA, u1A_periodicT i side z hz r, u1W_periodicT i side z hz r, hxp]
  have hvB : ∀ z ∈ spatialInterval, ∀ r, solB (u1A P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 z (r + P.T)
      = solB (u1A P φm φp E side) (u1H P φm φp E side) (outerEndpoint side) P.x0 z r := by
    intro z hz r
    simp only [solB, u1A_periodicT i side z hz r, u1H_periodicT i side z hz r, hxp]
  have hvar : varDrift (solA (u1A P φm φp E side) (u1W P φm φp E side) (outerEndpoint side) P.x0)
      (solB (u1A P φm φp E side) (u1H P φm φp E side) (outerEndpoint side) P.x0) 0 s (t + P.T)
      = varDrift (solA (u1A P φm φp E side) (u1W P φm φp E side) (outerEndpoint side) P.x0)
        (solB (u1A P φm φp E side) (u1H P φm φp E side) (outerEndpoint side) P.x0) 0 s t :=
    varDrift_periodicT (T := P.T) (s := s) (t := t) hs hvA hvB
  show physicalTimeStrip (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 s (t + P.T)
    = physicalTimeStrip (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 s t
  simp only [physicalTimeStrip, hslope, hvel, hvar]
theorem full_periodicT {l r E : ℝ} {D : Set (ℝ × ℝ)} {A : Coeff}
    (hA : PeriodicData A l r E T D) :
    ∀ z ∈ box l r E D, full A (z + ((0, 0, T), 0)) = full A z := by
  intro z hz
  have eb : z + ((0, 0, T), 0) = ((z.1.1, z.1.2.1, z.1.2.2 + T), z.2) := by ext <;> simp
  rw [eb]
  simpa only [full] using hA z hz
theorem h2cDir_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (F : BoxPoint → ℝ)
    (hF : ∀ z ∈ u2Box P E side, F (z + ((0, 0, P.T), 0)) = F z) (v : BoxPoint) :
    ∀ s ∈ spatialInterval,
      Function.Periodic (fun t => h2cDir P φm φp E side F v s t) P.T := by
  have hgeo := i.toInputs.h.geometry
  intro s hs t
  have hd := sideDomain_shift hgeo.interface_periodic side
  have hcoord : coordinate (outerEndpoint side) P.x0 s (t + P.T)
      = coordinate (outerEndpoint side) P.x0 s t :=
    coordinate_periodicT hgeo.interface_periodic s t
  have hmem : (coordinate (outerEndpoint side) P.x0 s t, t) ∈ sideDomain P side :=
    coordinate_mem_sideDomain hgeo.interface_inside side hs t
  have hgr : Function.uncurry (outer φm φp side)
        (coordinate (outerEndpoint side) P.x0 s t, t + P.T)
      = Function.uncurry (outer φm φp side) (coordinate (outerEndpoint side) P.x0 s t, t) :=
    outer_periodicT i side _ hmem
  have hmemK : u2Graph P φm φp side (coordinate (outerEndpoint side) P.x0 s t) t ∈ u2Box P E side :=
    ⟨⟨range_of_side i side hmem, hmem⟩, le_rfl, i.toInputs.hE.le⟩
  have hdir := direction_shift (D := u2Box P E side) (f := F) (a := ((0, 0, P.T), 0))
    (box_add_period hd) hF v (u2Graph P φm φp side (coordinate (outerEndpoint side) P.x0 s t) t)
    hmemK
  have eb : ∀ z : BoxPoint, z + ((0, 0, P.T), 0) = ((z.1.1, z.1.2.1, z.1.2.2 + P.T), z.2) := by
    intro z; ext <;> simp
  have hgr' : u2Graph P φm φp side (coordinate (outerEndpoint side) P.x0 s t) (t + P.T)
      = u2Graph P φm φp side (coordinate (outerEndpoint side) P.x0 s t) t + ((0, 0, P.T), 0) := by
    rw [eb]
    simp only [u2Graph, graph, hgr]
  show direction (u2Box P E side) F v
      (u2Graph P φm φp side (coordinate (outerEndpoint side) P.x0 s (t + P.T)) (t + P.T))
    = direction (u2Box P E side) F v
      (u2Graph P φm φp side (coordinate (outerEndpoint side) P.x0 s t) t)
  rw [hcoord, hgr']
  exact hdir
theorem h2cA1_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (h2cA1 P φm φp E side s) P.T := by
  intro s hs t
  have hU := h2cU_periodicT i side s hs t
  have hF := full_periodicT (T := P.T) (sideA_periodicData i side)
  have h1 := h2cDir_periodicT i side (full (sideA P side)) hF ((1, 0, 0), 0) s hs t
  have h2 := h2cDir_periodicT i side (full (sideA P side)) hF ((0, 0), 1) s hs t
  show h2cA1 P φm φp E side s (t + P.T) = h2cA1 P φm φp E side s t
  simp only [h2cA1, hU, h1, h2]
theorem h2cSecond_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) (B : Coeff)
    (hB : PeriodicData B P.stateLo P.stateHi E P.T (sideDomain P side)) :
    ∀ s ∈ spatialInterval, Function.Periodic (h2cSecond P φm φp E side B s) P.T := by
  have hgeo := i.toInputs.h.geometry
  intro s hs t
  have hU := h2cU_periodicT i side s hs t
  have hpb := full_periodicT (T := P.T) hB
  have hbase := box_add_period (l := P.stateLo) (r := P.stateHi) (E := E)
    (D := sideDomain P side) (sideDomain_shift hgeo.interface_periodic side)
  have hd1 : ∀ z ∈ u2Box P E side,
      direction (u2Box P E side) (full B) ((1, 0, 0), 0) (z + ((0, 0, P.T), 0))
        = direction (u2Box P E side) (full B) ((1, 0, 0), 0) z :=
    direction_shift hbase hpb ((1, 0, 0), 0)
  have hd2 : ∀ z ∈ u2Box P E side,
      direction (u2Box P E side) (full B) ((0, 0), 1) (z + ((0, 0, P.T), 0))
        = direction (u2Box P E side) (full B) ((0, 0), 1) z :=
    direction_shift hbase hpb ((0, 0), 1)
  have h3 := h2cDir_periodicT i side (direction (u2Box P E side) (full B) ((1, 0, 0), 0)) hd1
    ((1, 0, 0), 0) s hs t
  have h4 := h2cDir_periodicT i side (direction (u2Box P E side) (full B) ((0, 0), 1)) hd2
    ((1, 0, 0), 0) s hs t
  have h5 := h2cDir_periodicT i side (direction (u2Box P E side) (full B) ((1, 0, 0), 0)) hd1
    ((0, 0), 1) s hs t
  have h6 := h2cDir_periodicT i side (direction (u2Box P E side) (full B) ((0, 0), 1)) hd2
    ((0, 0), 1) s hs t
  show h2cSecond P φm φp E side B s (t + P.T) = h2cSecond P φm φp E side B s t
  simp only [h2cSecond, hU, h3, h4, h5, h6]
theorem h2Chart_periodicT {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, Function.Periodic (h2Chart P φm φp E side s) P.T := by
  intro s hs t
  have h1 := h2cDxx_periodicT i side s hs t
  have h2 := h2cDt_periodicT i side s hs t
  have h3 := h2cSecond_periodicT i side (sideA P side) (sideA_periodicData i side) s hs t
  have h4 := h2cPhiX_periodicT i side s hs t
  have h5 := h2cA1_periodicT i side s hs t
  have h6 := h2cUx_periodicT i side s hs t
  have h7 := h2cSecond_periodicT i side (sideF P side) (sideF_periodicData i side) s hs t
  show h2Chart P φm φp E side s (t + P.T) = h2Chart P φm φp E side s t
  simp only [h2Chart, h1, h2, h3, h4, h5, h6, h7]
theorem outer2Frozen_periodic {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ x t, (x, t) ∈ sideDomain P side →
      outer2Frozen P φm φp E side x (t + P.T) = outer2Frozen P φm φp E side x t :=
  outer2Frozen_periodic_of_per
    (fun s hs => ⟨u1A_periodicT i side s hs, u1W_periodicT i side s hs, h2Chart_periodicT i side s hs⟩)
    i.toInputs.h.geometry.period_pos i.toInputs.hx.continuous
    i.toInputs.h.geometry.interface_periodic
    (u1A_contDiffOn_two i side).continuousOn (u1W_contDiffOn_two i side).continuousOn
    (h2Chart_contDiffOn_one i side).continuousOn (u1A_ne i side)
    (fun _ hp => chart_of_sideDomain i.toInputs.h.geometry.interface_inside hp)
theorem outer2FrozenFields {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E)
    (m : DiplomPhysical.Pullback.Rev15.StrictSideMargin P φm φp) :
    Outer2FrozenFields P φm φp p₀ E :=
  { boundary := outer2Frozen_boundary i
    equation := outer2Frozen_equation i m
    source_limit := outer2Frozen_source_limit i m
    regular := outer2Frozen_regular i
    periodic := outer2Frozen_periodic i }
end Rev128SecondOrderBarrier
