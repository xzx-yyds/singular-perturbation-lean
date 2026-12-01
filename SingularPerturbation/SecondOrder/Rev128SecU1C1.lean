import SingularPerturbation.SecondOrder.Rev128SecCorrC2

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral Interval
open DiplomPhysical
open DiplomPhysical.Pullback
open DiplomPhysical.Pullback.RegularData
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.JointVariation
open ParameterDerivativeContract
namespace Rev128SecondOrderBarrier
open Rev127ReviewPlanSecondOrder
open DiplomPhysical.Pullback.RegularSideSolver
open DiplomPhysical.FiniteInterval
open DiplomPhysical.Pullback.JointCTwo
open DiplomPhysical.Pullback.VariationTwo
theorem tDeriv_contDiffOn_one {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) strip) :
    ContDiffOn ℝ 1 (Function.uncurry (tDeriv g)) strip := by
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hg' : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry g) strip := by
    rw [show ((1 : ℕ∞ω) + 1) = 2 from by norm_num]
    exact hg
  exact (Pullback.SideJets.direction_smooth (n := 1) hu hg' (0, 1)).congr
    (fun p _ => rfl)
theorem primitive_contDiffOn_one {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) strip) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ q in (0 : ℝ)..p.1, f q p.2) strip :=
  primitive_order 1 hf
theorem solA_contDiffOn_two {a W : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 2 x₀) :
    ContDiffOn ℝ 2 (Function.uncurry (solA a W b x₀)) strip := by
  have hx : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    (hx0.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const
  have hW' : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => W p.1 p.2) strip := hW
  have hnum : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => -(x₀ p.2 - b) * W p.1 p.2) strip :=
    hx.neg.mul hW'
  have hden : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => a p.1 p.2) strip := ha
  have hnd : ∀ p ∈ strip, a p.1 p.2 ≠ 0 := fun p hp => hn p.1 hp.1 p.2
  refine (hnum.div hden hnd).congr ?_
  rintro ⟨z, r⟩ _
  rfl
theorem solB_contDiffOn_two {a h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (Function.uncurry a) strip)
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 2 x₀) :
    ContDiffOn ℝ 2 (Function.uncurry (solB a h b x₀)) strip := by
  have hx : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    (hx0.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const
  have hh' : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => h p.1 p.2) strip := hh
  have hnum : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (x₀ p.2 - b) * h p.1 p.2) strip :=
    hx.mul hh'
  have hden : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => a p.1 p.2) strip := ha
  have hnd : ∀ p ∈ strip, a p.1 p.2 ≠ 0 := fun p hp => hn p.1 hp.1 p.2
  refine (hnum.div hden hnd).congr ?_
  rintro ⟨z, r⟩ _
  rfl
theorem sol_contDiffOn_one {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀) :
    ContDiffOn ℝ 1 (Function.uncurry (sol a W h b x₀)) strip := by
  have hsol : ContinuousOn (Function.uncurry (sol a W h b x₀)) strip :=
    sol_continuousOn_strip ha.continuousOn hW.continuousOn hh.continuousOn hn hx0.continuous
  have hslope : ContinuousOn (Function.uncurry (solSlope a W h b x₀)) strip :=
    solSlope_continuousOn_strip ha.continuousOn hW.continuousOn hh.continuousOn hn hx0.continuous
      hsol
  have hA1 := solA_contDiffOn_one (b := b) ha hW hn hx0
  have hB1 := solB_contDiffOn_one (b := b) ha hh hn hx0
  have hdrift : ContinuousOn
      (fun p : ℝ × ℝ => varDrift (solA a W b x₀) (solB a h b x₀) 0 p.1 p.2) strip :=
    varDrift_continuousOn_strip (solA a W b x₀) (solB a h b x₀) hA1.continuousOn
      hB1.continuousOn (tDeriv_continuousOn hA1) (tDeriv_continuousOn hB1) 0
  have hs : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t,
      HasDerivAt (fun z => sol a W h b x₀ z t) (solSlope a W h b x₀ s t) s := by
    intro s hs t
    have h := (sol_sDeriv_within (a := a) (W := W) (h := h) (b := b) (x₀ := x₀)
      ha hW hh hn s (Ioo_subset_Icc_self hs) t).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    simpa only [solSlope] using h
  have ht : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t,
      HasDerivAt (fun z => sol a W h b x₀ s z)
        (varDrift (solA a W b x₀) (solB a h b x₀) 0 s t) t :=
    fun s hs t => sol_hasDerivAt_time ha hW hh hn hx0 hs
  have key := strip_step (n := 0) (f := sol a W h b x₀)
    (a := solSlope a W h b x₀) (b := varDrift (solA a W b x₀) (solB a h b x₀) 0)
    hsol (contDiffOn_zero.mpr hslope) (contDiffOn_zero.mpr hdrift) hs ht
  simpa only [Nat.cast_zero, zero_add] using key
theorem solSlope_contDiffOn_one {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀)
    (hsol : ContDiffOn ℝ 1 (Function.uncurry (sol a W h b x₀)) strip) :
    ContDiffOn ℝ 1 (Function.uncurry (solSlope a W h b x₀)) strip := by
  have hx : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    (hx0.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const
  have hsol' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => sol a W h b x₀ p.1 p.2) strip := hsol
  have hW' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => W p.1 p.2) strip := hW
  have hh' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => h p.1 p.2) strip := hh
  have hnum : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => (x₀ p.2 - b) * (h p.1 p.2 - W p.1 p.2 * sol a W h b x₀ p.1 p.2)) strip :=
    hx.mul (hh'.sub (hW'.mul hsol'))
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => a p.1 p.2) strip := ha
  have hnd : ∀ p ∈ strip, a p.1 p.2 ≠ 0 := fun p hp => hn p.1 hp.1 p.2
  refine (hnum.div hden hnd).congr ?_
  rintro ⟨z, r⟩ _
  rfl
theorem rhsSlope_contDiffOn_one {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀) :
    ContDiffOn ℝ 1
      (Function.uncurry (rhsSlope a W h b x₀
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry a) (1, 0) (s, t))
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry W) (1, 0) (s, t))
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry h) (1, 0) (s, t)))) strip := by
  have ha1 : ContDiffOn ℝ 1 (Function.uncurry a) strip := ha.of_le (by norm_num)
  have hW1 : ContDiffOn ℝ 1 (Function.uncurry W) strip := hW.of_le (by norm_num)
  have hh1 : ContDiffOn ℝ 1 (Function.uncurry h) strip := hh.of_le (by norm_num)
  have hsol := sol_contDiffOn_one (b := b) ha1 hW1 hh1 hn hx0
  have hu : UniqueDiffOn ℝ strip := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hdir {A : ℝ → ℝ → ℝ} (hA : ContDiffOn ℝ 2 (Function.uncurry A) strip) :
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Pullback.SideJets.direction strip
        (Function.uncurry A) (1, 0) p) strip := by
    have hA' : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry A) strip := by
      rw [show ((1 : ℕ∞ω) + 1) = 2 from by norm_num]
      exact hA
    exact Pullback.SideJets.direction_smooth (n := 1) hu hA' (1, 0)
  have haS := hdir ha
  have hWS := hdir hW
  have hhS := hdir hh

  have hx : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    (hx0.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const
  have hsol' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => sol a W h b x₀ p.1 p.2) strip := hsol
  have hW' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => W p.1 p.2) strip := hW1
  have hh' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => h p.1 p.2) strip := hh1
  have hprod : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => W p.1 p.2 * sol a W h b x₀ p.1 p.2) strip := hW'.mul hsol'
  have hnum0 : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => h p.1 p.2 - W p.1 p.2 * sol a W h b x₀ p.1 p.2) strip :=
    hh'.sub hprod
  have hode : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => ((x₀ p.2 - b) * (h p.1 p.2 - W p.1 p.2 * sol a W h b x₀ p.1 p.2))
        / a p.1 p.2) strip :=
    (hx.mul hnum0).div ha1 (fun p hp => hn p.1 hp.1 p.2)

  have hinner : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ =>
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry W) (1, 0) (s, t))
            p.1 p.2 * sol a W h b x₀ p.1 p.2
          + W p.1 p.2 * (((x₀ p.2 - b) * (h p.1 p.2 - W p.1 p.2 * sol a W h b x₀ p.1 p.2))
            / a p.1 p.2)) strip :=
    hWS.mul hsol' |>.add (hW'.mul hode)
  have hN : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ =>
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry h) (1, 0) (s, t)) p.1 p.2 -
        ((fun s t => Pullback.SideJets.direction strip (Function.uncurry W) (1, 0) (s, t))
            p.1 p.2 * sol a W h b x₀ p.1 p.2
          + W p.1 p.2 * (((x₀ p.2 - b) * (h p.1 p.2 - W p.1 p.2 * sol a W h b x₀ p.1 p.2))
            / a p.1 p.2))) strip :=
    hhS.sub hinner

  have hbig : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ =>
        ((fun s t => Pullback.SideJets.direction strip (Function.uncurry h) (1, 0) (s, t)) p.1 p.2 -
          ((fun s t => Pullback.SideJets.direction strip (Function.uncurry W) (1, 0) (s, t))
              p.1 p.2 * sol a W h b x₀ p.1 p.2
            + W p.1 p.2 * (((x₀ p.2 - b) * (h p.1 p.2 - W p.1 p.2 * sol a W h b x₀ p.1 p.2))
              / a p.1 p.2))) * a p.1 p.2
        - (h p.1 p.2 - W p.1 p.2 * sol a W h b x₀ p.1 p.2) *
          ((fun s t => Pullback.SideJets.direction strip (Function.uncurry a) (1, 0) (s, t))
            p.1 p.2)) strip :=
    hN.mul ha1 |>.sub (hnum0.mul haS)
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => a p.1 p.2 ^ 2) strip := ha1.pow 2
  have hnd : ∀ p ∈ strip, a p.1 p.2 ^ 2 ≠ 0 :=
    fun p hp => pow_ne_zero 2 (hn p.1 hp.1 p.2)
  refine (hbig.div hden hnd).congr ?_
  rintro ⟨z, r⟩ _
  simp only [rhsSlope, Function.uncurry_apply_pair, Pi.div_apply]
noncomputable def rhsSlopeWidth (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ)
    (aS WS hS : ℝ → ℝ → ℝ) : Field :=
  fun s t => rhsSlope a W h b x₀ aS WS hS s t / (x₀ t - b) ^ 2
theorem rhsSlopeWidth_contDiffOn_one {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 1 x₀) (hnb : ∀ t, x₀ t - b ≠ 0) :
    ContDiffOn ℝ 1
      (Function.uncurry (rhsSlopeWidth a W h b x₀
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry a) (1, 0) (s, t))
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry W) (1, 0) (s, t))
        (fun s t => Pullback.SideJets.direction strip (Function.uncurry h) (1, 0) (s, t)))) strip := by
  have hR := rhsSlope_contDiffOn_one (a := a) (W := W) (h := h) (b := b) (x₀ := x₀)
    ha hW hh hn hx0
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (x₀ p.2 - b) ^ 2) strip :=
    ((hx0.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const).pow 2
  have hnd : ∀ p ∈ strip, (x₀ p.2 - b) ^ 2 ≠ 0 :=
    fun p _ => pow_ne_zero 2 (hnb p.2)
  refine (hR.div hden hnd).congr ?_
  rintro ⟨z, r⟩ _
  rfl
theorem varDrift_contDiffOn_one (A B : ℝ → ℝ → ℝ) (d : ℝ)
    (hA : ContDiffOn ℝ 2 (Function.uncurry A) strip)
    (hB : ContDiffOn ℝ 2 (Function.uncurry B) strip) :
    ContDiffOn ℝ 1 (Function.uncurry (varDrift A B d)) strip := by
  have hA1 : ContDiffOn ℝ 1 (Function.uncurry A) strip := hA.of_le (by norm_num)
  have hB1 : ContDiffOn ℝ 1 (Function.uncurry B) strip := hB.of_le (by norm_num)
  have htA : ContDiffOn ℝ 1 (Function.uncurry (tDeriv A)) strip := tDeriv_contDiffOn_one hA
  have htB : ContDiffOn ℝ 1 (Function.uncurry (tDeriv B)) strip := tDeriv_contDiffOn_one hB
  have hfac : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => factor (fun y => A y p.2) p.1) strip := by
    have hprim := primitive_contDiffOn_one (f := A) hA1
    refine Real.contDiff_exp.comp_contDiffOn hprim |>.congr ?_
    rintro ⟨z, r⟩ _
    simp only [Function.comp_def, factor]
  have hnd : ∀ p ∈ strip, factor (fun y => A y p.2) p.1 ≠ 0 :=
    fun p _ => (factor_pos _ _).ne'
  have hntA : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ q in (0 : ℝ)..p.1, tDeriv A q p.2) strip :=
    primitive_contDiffOn_one (f := tDeriv A) htA
  have hntB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∫ q in (0 : ℝ)..p.1, tDeriv B q p.2) strip :=
    primitive_contDiffOn_one (f := tDeriv B) htB
  have hquot : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => B p.1 p.2 / factor (fun y => A y p.2) p.1) strip :=
    hB1.div hfac hnd
  have hntQ : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => ∫ q in (0 : ℝ)..p.1, B q p.2 / factor (fun y => A y p.2) q) strip :=
    primitive_contDiffOn_one (f := fun z r => B z r / factor (fun y => A y r) z) hquot
  have hqd : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => (tDeriv B p.1 p.2 - B p.1 p.2 * ∫ w in (0 : ℝ)..p.1, tDeriv A w p.2)
        / factor (fun y => A y p.2) p.1) strip :=
    (htB.sub (hB1.mul hntA)).div hfac hnd
  have hqd' : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => quotDrift A B p.1 p.2 / factor (fun y => A y p.2) p.1) strip := by
    refine hqd.congr ?_
    rintro ⟨z, r⟩ _
    rfl
  have hntQd : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => ∫ q in (0 : ℝ)..p.1, quotDrift A B q p.2 / factor (fun y => A y p.2) q)
      strip :=
    primitive_contDiffOn_one (f := fun z r => quotDrift A B z r / factor (fun y => A y r) z) hqd'
  have hmain : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      factor (fun y => A y p.2) p.1 * (∫ q in (0 : ℝ)..p.1, tDeriv A q p.2)
          * (d + ∫ q in (0 : ℝ)..p.1, B q p.2 / factor (fun y => A y p.2) q)
        + factor (fun y => A y p.2) p.1
          * ∫ q in (0 : ℝ)..p.1, quotDrift A B q p.2 / factor (fun y => A y p.2) q) strip :=
    (hfac.mul hntA).mul (contDiffOn_const.add hntQ) |>.add (hfac.mul hntQd)
  refine hmain.congr ?_
  rintro ⟨z, r⟩ _
  simp only [varDrift, chartQuot, Function.uncurry_apply_pair]
noncomputable def chartVelStrip (b : ℝ) (x₀ : ℝ → ℝ) : Field :=
  fun s t => -s * deriv x₀ t / (x₀ t - b)
theorem chartVelStrip_contDiffOn_one {b : ℝ} {x₀ : ℝ → ℝ}
    (hx0 : ContDiff ℝ 2 x₀) (hnb : ∀ t, x₀ t - b ≠ 0) :
    ContDiffOn ℝ 1 (Function.uncurry (chartVelStrip b x₀)) strip := by
  have hxd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => deriv x₀ p.2) strip := by
    have hx2' : ContDiff ℝ ((1 : ℕ∞ω) + 1) x₀ := by
      rw [show ((1 : ℕ∞ω) + 1) = 2 from by norm_num]
      exact hx0
    exact (ContDiff.deriv' (n := 1) hx2').comp_contDiffOn contDiffOn_snd
  have hnum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => -p.1 * deriv x₀ p.2) strip :=
    contDiffOn_fst.neg.mul hxd
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => x₀ p.2 - b) strip :=
    (hx0.of_le (by norm_num)).comp_contDiffOn contDiffOn_snd |>.sub contDiffOn_const
  have hnd : ∀ p ∈ strip, x₀ p.2 - b ≠ 0 := fun p _ => hnb p.2
  refine (hnum.div hden hnd).congr ?_
  rintro ⟨z, r⟩ _
  rfl
noncomputable def physicalTimeStrip (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) : Field :=
  fun s t => solSlope a W h b x₀ s t * chartVel b x₀ (coordinate b x₀ s t) t
    + varDrift (solA a W b x₀) (solB a h b x₀) 0 s t
theorem chartVel_comp_contDiffOn_one {b : ℝ} {x₀ : ℝ → ℝ}
    (hx0 : ContDiff ℝ 2 x₀) (hnb : ∀ t, x₀ t - b ≠ 0) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => chartVel b x₀ (coordinate b x₀ p.1 p.2) p.2) strip := by
  have hx1 : ContDiff ℝ 1 x₀ := hx0.of_le (by norm_num)
  have hxd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => deriv x₀ p.2) strip := by
    have hx2' : ContDiff ℝ ((1 : ℕ∞ω) + 1) x₀ := by
      rw [show ((1 : ℕ∞ω) + 1) = 2 from by norm_num]
      exact hx0
    exact (ContDiff.deriv' (n := 1) hx2').comp_contDiffOn contDiffOn_snd
  have hcoord : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinate b x₀ p.1 p.2) strip := by
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => b + p.1 * (x₀ p.2 - b)) strip :=
      contDiffOn_const.add
        (contDiffOn_fst.mul ((hx1.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const))
    exact h1.congr (fun p _ => by simp only [coordinate])
  have hnum : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => -(coordinate b x₀ p.1 p.2 - b) * deriv x₀ p.2) strip :=
    (hcoord.sub contDiffOn_const).neg.mul hxd
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (x₀ p.2 - b) ^ 2) strip :=
    ((hx1.comp_contDiffOn contDiffOn_snd).sub contDiffOn_const).pow 2
  have hnd : ∀ p ∈ strip, (x₀ p.2 - b) ^ 2 ≠ 0 := fun p _ => pow_ne_zero 2 (hnb p.2)
  exact (hnum.div hden hnd).congr (fun p _ => rfl)
theorem physicalTimeStrip_contDiffOn_one {a W h : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 (Function.uncurry a) strip)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) strip)
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) strip)
    (hn : ∀ s ∈ spatialInterval, ∀ t, a s t ≠ 0)
    (hx0 : ContDiff ℝ 2 x₀) (hnb : ∀ t, x₀ t - b ≠ 0) :
    ContDiffOn ℝ 1 (Function.uncurry (physicalTimeStrip a W h b x₀)) strip := by
  have ha1 : ContDiffOn ℝ 1 (Function.uncurry a) strip := ha.of_le (by norm_num)
  have hW1 : ContDiffOn ℝ 1 (Function.uncurry W) strip := hW.of_le (by norm_num)
  have hh1 : ContDiffOn ℝ 1 (Function.uncurry h) strip := hh.of_le (by norm_num)
  have hx1 : ContDiff ℝ 1 x₀ := hx0.of_le (by norm_num)
  have hsol := sol_contDiffOn_one (b := b) ha1 hW1 hh1 hn hx1
  have hslope := solSlope_contDiffOn_one ha1 hW1 hh1 hn hx1 hsol
  have hvel := chartVel_comp_contDiffOn_one (b := b) (x₀ := x₀) hx0 hnb
  have hdrift : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => varDrift (solA a W b x₀) (solB a h b x₀) 0 p.1 p.2) strip :=
    varDrift_contDiffOn_one (solA a W b x₀) (solB a h b x₀) 0
      (solA_contDiffOn_two (b := b) ha hW hn hx0)
      (solB_contDiffOn_two (b := b) ha hh hn hx0)
  exact ((hslope.mul hvel).add hdrift).congr (fun p _ => rfl)
theorem physicalTimeStrip_eq (a W h : ℝ → ℝ → ℝ) (b : ℝ) (x₀ : ℝ → ℝ) {s t : ℝ}
    (hne : x₀ t - b ≠ 0) :
    physicalTimeStrip a W h b x₀ s t = physicalTimeValue a W h b x₀ (coordinate b x₀ s t) t := by
  have hratio : (coordinate b x₀ s t - b) / (x₀ t - b) = s := by
    rw [div_eq_iff hne]
    simp only [coordinate]
    ring
  simp only [physicalTimeStrip, physicalTimeValue, hratio]
theorem corrAp_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 2 (Function.uncurry (chartLift
      (Function.curry (weightA P.Ap (Function.uncurry φp))) 1 P.x0)) strip := by
  have hgeo := i.toInputs.h.geometry
  have hA2 : ContDiffOn ℝ 2 (weightA P.Ap (Function.uncurry φp)) (rightClosed P.x0) :=
    (weightA_contDiffOn_three i.toInputs.hE (i.hAp4.of_le (by norm_num))
      (Pullback.JointCThree.right_physical_c3 i.toInputs.h i.toInputs.hx i.toInputs.sAp
        i.toInputs.sfp i.toInputs.hup) i.toInputs.h.range_p).of_le (by norm_num)
  have hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
    fun s hs t => coordinate_right_closed P.x0 s t (hgeo.interface_inside t).2 hs
  exact chartLift_contDiffOn_two i.toInputs.hx hA2 hm
theorem corrWp_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) :
    ContDiffOn ℝ 2
      (Function.uncurry (chartLift (Function.curry (weightW P.Ap P.fp
        (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
        (Function.uncurry φp))) 1 P.x0)) strip := by
  have hgeo := i.toInputs.h.geometry
  have hlr : P.stateLo < P.stateHi := Pullback.state_interval_nondegenerate i.toInputs.h
  have hW2 : ContDiffOn ℝ 2 (weightW P.Ap P.fp
      (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0)
      (Function.uncurry φp)) (rightClosed P.x0) :=
    weightW_contDiffOn_two hlr i.toInputs.hE
      (Pullback.SideJets.uniqueDiff_right hgeo (i.toInputs.hx.of_le (by norm_num)))
      (Pullback.JointCThree.right_physical_c3 i.toInputs.h i.toInputs.hx i.toInputs.sAp
        i.toInputs.sfp i.toInputs.hup) i.toInputs.h.range_p
      (i.hAp4.of_le (by norm_num)) i.hfp3
  have hm : ∀ s ∈ spatialInterval, ∀ t, (coordinate 1 P.x0 s t, t) ∈ rightClosed P.x0 :=
    fun s hs t => coordinate_right_closed P.x0 s t (hgeo.interface_inside t).2 hs
  exact chartLift_contDiffOn_two i.toInputs.hx hW2 hm
noncomputable def u1A (P : EquationData) (φm φp : Field) (E : ℝ) : Side → Field
  | .minus => corrA P φm E
  | .plus => corrAp P φp E
noncomputable def u1W (P : EquationData) (φm φp : Field) (E : ℝ) : Side → Field
  | .minus => corrW P φm E
  | .plus => corrWp P φp E
noncomputable def u1H (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  corrHC2 P φm φp E side
theorem uncurry_chartLift_curry {G : ℝ × ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ} {H : Field}
    (hH : ∀ s t, H s t = G (coordinate b x₀ s t, t)) :
    Function.uncurry H = Function.uncurry (chartLift (Function.curry G) b x₀) := by
  funext p
  obtain ⟨s, t⟩ := p
  simp only [Function.uncurry_apply_pair, chartLift, Function.curry]
  exact hH s t
theorem u1A_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (u1A P φm φp E side)) strip := by
  cases side with
  | minus =>
    have h := corrA_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    show ContDiffOn ℝ 2 (Function.uncurry (corrA P φm E)) strip
    rw [uncurry_chartLift_curry (G := weightA P.Am (Function.uncurry φm)) (b := -1)
      (x₀ := P.x0) (H := corrA P φm E) (fun s t => rfl)]
    exact h
  | plus =>
    have h := corrAp_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    show ContDiffOn ℝ 2 (Function.uncurry (corrAp P φp E)) strip
    rw [uncurry_chartLift_curry (G := weightA P.Ap (Function.uncurry φp)) (b := 1)
      (x₀ := P.x0) (H := corrAp P φp E) (fun s t => rfl)]
    exact h
theorem u1W_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (u1W P φm φp E side)) strip := by
  cases side with
  | minus =>
    have h := corrW_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    show ContDiffOn ℝ 2 (Function.uncurry (corrW P φm E)) strip
    rw [uncurry_chartLift_curry (G := weightW P.Am P.fm
      (box P.stateLo P.stateHi E (leftClosed P.x0)) (leftClosed P.x0) (Function.uncurry φm))
      (b := -1) (x₀ := P.x0) (H := corrW P φm E) (fun s t => rfl)]
    exact h
  | plus =>
    have h := corrWp_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i
    show ContDiffOn ℝ 2 (Function.uncurry (corrWp P φp E)) strip
    rw [uncurry_chartLift_curry (G := weightW P.Ap P.fp
      (box P.stateLo P.stateHi E (rightClosed P.x0)) (rightClosed P.x0) (Function.uncurry φp))
      (b := 1) (x₀ := P.x0) (H := corrWp P φp E) (fun s t => rfl)]
    exact h
theorem u1H_contDiffOn_two {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 2 (Function.uncurry (u1H P φm φp E side)) strip :=
  corrHC2_contDiffOn_two (P := P) (φm := φm) (φp := φp) (p₀ := p₀) (E := E) i side
theorem u1A_ne {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ∀ s ∈ spatialInterval, ∀ t, u1A P φm φp E side s t ≠ 0 := by
  cases side with
  | minus => exact (corr_left_contDiffOn_one i).2.2.2
  | plus => exact (corr_right_contDiffOn_one i).2.2.2
theorem u1_sol_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1
      (Function.uncurry (sol (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0)) strip :=
  sol_contDiffOn_one (b := outerEndpoint side)
    ((u1A_contDiffOn_two i side).of_le (by norm_num))
    ((u1W_contDiffOn_two i side).of_le (by norm_num))
    ((u1H_contDiffOn_two i side).of_le (by norm_num))
    (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num))
theorem u1_solSlope_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1
      (Function.uncurry (solSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0)) strip :=
  solSlope_contDiffOn_one (b := outerEndpoint side)
    ((u1A_contDiffOn_two i side).of_le (by norm_num))
    ((u1W_contDiffOn_two i side).of_le (by norm_num))
    ((u1H_contDiffOn_two i side).of_le (by norm_num))
    (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num))
    (u1_sol_contDiffOn_one i side)
noncomputable def u1AS (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t => Pullback.SideJets.direction strip
    (Function.uncurry (u1A P φm φp E side)) (1, 0) (s, t)
noncomputable def u1WS (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t => Pullback.SideJets.direction strip
    (Function.uncurry (u1W P φm φp E side)) (1, 0) (s, t)
noncomputable def u1HS (P : EquationData) (φm φp : Field) (E : ℝ) (side : Side) : Field :=
  fun s t => Pullback.SideJets.direction strip
    (Function.uncurry (u1H P φm φp E side)) (1, 0) (s, t)
theorem u1_rhsSlope_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1
      (Function.uncurry (rhsSlope (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0
        (u1AS P φm φp E side) (u1WS P φm φp E side) (u1HS P φm φp E side))) strip :=
  rhsSlope_contDiffOn_one (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
    (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (u1H_contDiffOn_two i side)
    (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num))
theorem u1_rhsSlopeWidth_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1
      (Function.uncurry (rhsSlopeWidth (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0
        (u1AS P φm φp E side) (u1WS P φm φp E side) (u1HS P φm φp E side))) strip := by
  have hne : ∀ t, P.x0 t - outerEndpoint side ≠ 0 := by
    cases side with
    | minus => exact x0_sub_neg_one_ne i.toInputs.h.geometry.interface_inside
    | plus => exact x0_sub_one_ne i.toInputs.h.geometry.interface_inside
  exact rhsSlopeWidth_contDiffOn_one (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
    (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (u1H_contDiffOn_two i side)
    (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num)) hne
theorem u1_physicalTimeStrip_contDiffOn_one {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ}
    {E : ℝ} (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) :
    ContDiffOn ℝ 1
      (Function.uncurry (physicalTimeStrip (u1A P φm φp E side) (u1W P φm φp E side)
        (u1H P φm φp E side) (outerEndpoint side) P.x0)) strip := by
  have hne : ∀ t, P.x0 t - outerEndpoint side ≠ 0 := by
    cases side with
    | minus => exact x0_sub_neg_one_ne i.toInputs.h.geometry.interface_inside
    | plus => exact x0_sub_one_ne i.toInputs.h.geometry.interface_inside
  exact physicalTimeStrip_contDiffOn_one (a := u1A P φm φp E side) (W := u1W P φm φp E side)
    (h := u1H P φm φp E side) (b := outerEndpoint side) (x₀ := P.x0)
    (u1A_contDiffOn_two i side) (u1W_contDiffOn_two i side) (u1H_contDiffOn_two i side)
    (u1A_ne i side) (i.toInputs.hx.of_le (by norm_num)) hne
theorem corrHC2_eq_corrHp {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    corrHC2 P φm φp E .plus s t = corrHp P φp E s t := by
  have hgeo := i.toInputs.h.geometry
  have hopen : (coordinate 1 P.x0 s t, t) ∈ sideOpen P .plus := by
    have h1 : 0 < 1 - s := by linarith [hs.2]
    have h2 : 0 < 1 - P.x0 t := by
      have := (hgeo.interface_inside t).2; linarith
    have hpos : 0 < (1 - s) * (1 - P.x0 t) := mul_pos h1 h2
    have h3 : 0 < s := hs.1
    have h4 : 0 < 1 + s * (P.x0 t - 1) - P.x0 t := by nlinarith
    have h5 : 1 + s * (P.x0 t - 1) < 1 := by nlinarith
    exact ⟨by simp only [coordinate] at h4 ⊢; linarith,
      by simp only [coordinate] at h5 ⊢; linarith⟩
  simp only [corrHC2, corrHp, chartLift, sideDomain, sideA, sideF, outer, outerEndpoint]
  exact sideSourceBox_eq_source i .plus hopen
theorem sol_congr_of_eqOn {a W : ℝ → ℝ → ℝ} {b : ℝ} {x₀ : ℝ → ℝ} {h₁ h₂ : ℝ → ℝ → ℝ}
    (hEq : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ t, h₁ z t = h₂ z t) :
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, sol a W h₁ b x₀ s t = sol a W h₂ b x₀ s t := by
  intro s hs t
  simp only [sol, variation]
  congr 1
  simp only [zero_add]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_mem_Ioo_of_uIoc (Ioo_subset_Icc_self hs)] with z hz hzi
  simp only [hEq z (hz hzi) t]
theorem u1_physical_eq_regular1 {P : EquationData} {φm φp : Field} {p₀ : ℝ → ℝ} {E : ℝ}
    (i : SecondBarrierInputsSimple P φm φp p₀ E) (side : Side) {x t : ℝ}
    (hx : (x, t) ∈ sideOpen P side) :
    physical (u1A P φm φp E side) (u1W P φm φp E side) (u1H P φm φp E side)
      (outerEndpoint side) P.x0 x t = regular1 P φm φp E side x t := by
  have hgeo := i.toInputs.h.geometry
  cases side with
  | minus =>
    have hs := chart_minus_open hgeo.interface_inside (x, t) hx
    have h := sol_congr_of_eqOn (a := corrA P φm E) (W := corrW P φm E) (b := -1)
      (x₀ := P.x0) (h₁ := corrHC2 P φm φp E .minus) (h₂ := corrH P φm E)
      (fun z hz t => corrHC2_eq_corrH i hz) _ hs t
    rw [regular1, regM_eq_physical]
    simpa only [u1A, u1W, u1H, physical, outerEndpoint] using h
  | plus =>
    have hs := chart_plus_open hgeo.interface_inside (x, t) hx
    have h := sol_congr_of_eqOn (a := corrAp P φp E) (W := corrWp P φp E) (b := 1)
      (x₀ := P.x0) (h₁ := corrHC2 P φm φp E .plus) (h₂ := corrHp P φp E)
      (fun z hz t => corrHC2_eq_corrHp i hz) _ hs t
    rw [regular1, regP_eq_physical]
    simpa only [u1A, u1W, u1H, physical, outerEndpoint] using h
end Rev128SecondOrderBarrier
