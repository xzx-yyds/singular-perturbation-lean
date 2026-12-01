import SingularPerturbation.SecondOrder.Rev128SecQ1FreeIVP

open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical DiplomPhysical.Pullback DiplomPhysical.Pullback.RegularData
namespace Rev128SecondOrderBarrier.FreeQ1
open Rev127ReviewPlanSecondOrder FullJets Nine MassBounds Tail20 HalfLineResponse
variable {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
variable (T : Tube P φm φp p₀) (i : SecondBarrierInputsSimple P φm φp p₀ E) (s : Side)
local notation "Ω" => parameterDomain p₀ T.rad
local notation "bo" => (b P φm φp s)
local notation "G" => (fluxX (F P φm φp E s))
local notation "dd" => (fun z : X => -corr P φm φp E s (Prod.fst (Prod.snd z)))
local notation "Y" => (responseX bo G (fun t => -corr P φm φp E s t))
local notation "L" => (fun z : X => bo z * Y z + G z)
def Volterra (T : Tube P φm φp p₀) (V d h : X → ℝ) := ∀ z ∈ ODom T, V z = d (0,z.2) + antiX h z
include i in
theorem anti_param {n : ℕ} {f : X → ℝ} (θ : Par) (h : Germ T (n+1) f) {z : X} (hz : z ∈ ODom T) :
    HasDerivAt (fun u => antiX f (θ.line z u)) (antiX (jpar θ f) z) (θ.val z) := by
  obtain ⟨a,b,_,hab,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (near_out T i θ hz)
  let map := fun m : ℝ × ℝ => (m.1,(θ.line z m.2).2)
  have cm : Continuous map := by cases θ <;> dsimp [map,Par.line] <;> fun_prop
  have hy {y : ℝ} (h : y ∈ uIcc 0 z.1) : 0 ≤ y := ((uIcc_of_le (show 0 ≤ z.1 from hz.1)) ▸ h : y ∈ Icc 0 z.1).1
  have Hm : MapsTo map (uIcc 0 z.1 ×ˢ Icc a b) (ODom T) := fun _ hm => ⟨hy hm.1,(sub hm.2).2⟩
  have Hc : ContinuousOn (jpar θ f ∘ map) (uIcc 0 z.1 ×ˢ Icc a b) := fun m hm => (((h.dir θ.vec _ (Hm hm)).continuousAt.comp cm.continuousAt).continuousWithinAt)
  obtain ⟨M,hM⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn Hc
  have h0 : θ.line z (θ.val z) = z := by cases θ <;> rfl
  have h1 := segment_hasDerivAt (a := 0) (b := z.1) (t := θ.val z) (f := fun u y => f (y,(θ.line z u).2)) (g := fun u y => jpar θ f (y,(θ.line z u).2)) hab
    (fun u hu => (h.slice T (sub hu).2).mono fun _ hh => hy hh)
    (by rw [h0]; exact ((h.dir θ.vec).slice T hz.2).mono fun _ hh => hy hh)
    (fun u hu y hh => hM (y,u) ⟨hh,hu⟩)
    (fun u hu y hh => by have H := h.along θ (y,(θ.line z u).2) ⟨hy hh,(sub hu).2⟩; cases θ <;> exact H)
  rw [h0] at h1; cases θ <;> exact h1
include i in
theorem Volterra.par {V d h : X → ℝ} {n : ℕ} (w : Volterra T V d h) (vcd : Germ T (n+1) V) (dcd : Germ T (n+1) d) (hcd : Germ T (n+1) h) (θ : Par) :
    Volterra T (jpar θ V) (jpar θ d) (jpar θ h) := by
  intro z hz
  have e : (fun u => V (θ.line z u)) =ᶠ[𝓝 (θ.val z)] fun u => d (0,(θ.line z u).2) + antiX h (θ.line z u) := (near_out T i θ hz).mono (fun u hu => w _ hu)
  have di := dcd.along θ (0,z.2) ⟨show (0:ℝ) ≤ 0 from le_rfl,hz.2⟩
  have hh := anti_param T i θ hcd hz
  apply (vcd.along θ z hz).deriv.symm.trans (e.deriv_eq.trans _)
  cases θ <;> exact (di.add hh).deriv
theorem Volterra.dx {V d h : X → ℝ} (w : Volterra T V d h) (hc : ∀ v ∈ Ω, ContinuousOn (fun x => h (x,v)) (Ici 0))
    {x : ℝ} {v : V2} (hx : 0 ≤ x) (hv : v ∈ Ω) : HasDerivWithinAt (fun y => V (y,v)) (h (x,v)) (Ici 0) x :=
  ((anti_deriv (hc v hv) hx).const_add (d (0,v))).congr (fun y hy => w (y,v) ⟨hy,hv⟩) (w (x,v) ⟨hx,hv⟩)
theorem Volterra.zero {V d h : X → ℝ} (w : Volterra T V d h) {v : V2} (hv : v ∈ Ω) : V (0,v) = d (0,v) := by
  simpa [antiX] using w (0,v) ⟨show (0:ℝ) ≤ 0 from le_rfl,hv⟩
include i in
theorem Y_volterra : Volterra T Y dd L := by
  rintro ⟨x,v⟩ ⟨hx,hv⟩
  change 0 ≤ x at hx
  change v ∈ Ω at hv
  have cb : Germ T 3 bo := fun _ h => b_cd T i s h.1 h.2
  have cg : Germ T 2 G := fun _ h => flux_cd T i s h.1 h.2
  have cy : Germ T 2 Y := fun _ h => Y_cd T i s h.1 h.2
  have cd (y : ℝ) (hy : 0 ≤ y) : HasDerivWithinAt (fun z => Y (z,v)) (L (y,v)) (Ici 0) y := response_deriv (cb.slice T hv) (cg.slice T hv) (-corr P φm φp E s v.1) hy
  have hc := (cb.slice T hv).mul (cy.slice T hv) |>.add (cg.slice T hv)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := x) hx ((cy.slice T hv).mono fun _ h => h.1)
    (fun y hy => (cd y hy.1.le).hasDerivAt (Ici_mem_nhds hy.1)) (hc.mono (fun y hy => (show 0 ≤ y from ((uIcc_of_le hx) ▸ hy : y ∈ Icc 0 x).1))).intervalIntegrable
  change Y (x,v) = _ + ∫ y in (0:ℝ)..x, L (y,v)
  rw [H]; have h0 : Y (0,v) = -corr P φm φp E s v.1 := response_initial _ _ _
  rw [h0]; ring
end Rev128SecondOrderBarrier.FreeQ1
