import SingularPerturbation.Rev127D4Cmp

set_option autoImplicit false
open Set Filter
open scoped Topology intervalIntegral ContDiff
open DiplomPhysical
open DiplomPhysical.Pullback.FirstMatch
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.RegularData

namespace Rev126ReviewPlanD4

theorem lt_of_abs_sub_lt_abs_sub {a b y : ℝ} (h : |y - a| < |a - b|) :
    (a < b → y < b) ∧ (b < a → b < y) := by
  constructor
  · intro hab
    have h1 : |a - b| = b - a := by rw [abs_of_neg (by linarith : a - b < 0)]; ring
    have h2 : y - a ≤ |y - a| := le_abs_self _
    linarith
  · intro hba
    have h1 : |a - b| = a - b := abs_of_pos (by linarith : 0 < a - b)
    have h2 : -(y - a) ≤ |y - a| := neg_le_abs _
    linarith

theorem foldP_hasDerivAt_t_of_ne {P : EquationData} {τ κ x t : ℝ}
    (hx0c : ContinuousAt P.x0 t) (hx0d : HasDerivAt P.x0 (deriv P.x0 t) t)
    (h : x ≠ P.x0 t) :
    HasDerivAt (fun s => foldP P τ κ x s) (dt (fun x t => foldP P τ κ x t) x t) t := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hev : (fun s => foldP P τ κ x s) =ᶠ[𝓝 t] (fun s => foldL P τ κ x s) := by
      filter_upwards [hx0c.preimage_mem_nhds (Ioi_mem_nhds hlt)] with s hs
      exact foldP_eq_foldL hs
    have hval : dt (fun x t => foldP P τ κ x t) x t
        = Real.exp (-(t - τ)) * ((P.x0 t - x) + κ) + theta τ t * deriv P.x0 t :=
      foldP_dt_of_gt hx0c hx0d hlt
    rw [hval]
    exact (foldL_hasDerivAt_t (P := P) (τ := τ) (κ := κ) (x := x) (t := t) hx0d).congr_of_eventuallyEq
      hev
  · have hev : (fun s => foldP P τ κ x s) =ᶠ[𝓝 t] (fun s => foldR P τ κ x s) := by
      filter_upwards [hx0c.preimage_mem_nhds (Iio_mem_nhds hgt)] with s hs
      exact foldP_eq_foldR hs
    have hval : dt (fun x t => foldP P τ κ x t) x t
        = Real.exp (-(t - τ)) * ((x - P.x0 t) + κ) + theta τ t * (-deriv P.x0 t) :=
      foldP_dt_of_lt hx0c hx0d hgt
    rw [hval]
    exact (foldR_hasDerivAt_t (P := P) (τ := τ) (κ := κ) (x := x) (t := t) hx0d).congr_of_eventuallyEq
      hev

noncomputable def thetaP (P : EquationData) (τ m δ κ : ℝ) (w : Function2) : Function2 :=
  fun x t => (w x t - m) - δ * foldP P τ κ x t

theorem foldP_hasDerivAt_x_of_ne {P : EquationData} {τ κ y t : ℝ} (h : y ≠ P.x0 t) :
    HasDerivAt (fun z => foldP P τ κ z t) (dx (fun x t => foldP P τ κ x t) y t) y := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [foldP_dx_of_gt hlt]; exact foldP_hasDerivAt_of_lt hlt
  · rw [foldP_dx_of_lt hgt]; exact foldP_hasDerivAt_of_gt hgt

theorem thetaP_dx {P : EquationData} {τ m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ P.x0 t)
    (hw : HasDerivAt (fun z => w z t) (dx w y t) y) :
    dx (thetaP P τ m δ κ w) y t
      = dx w y t - δ * dx (fun x t => foldP P τ κ x t) y t := by
  have hφ := foldP_hasDerivAt_x_of_ne (P := P) (τ := τ) (κ := κ) hne
  have hcomb : HasDerivAt (fun z => thetaP P τ m δ κ w z t)
      (dx w y t - δ * dx (fun x t => foldP P τ κ x t) y t) y :=
    (hw.sub_const m).sub (hφ.const_mul δ)
  exact hcomb.deriv

theorem thetaP_dxx {P : EquationData} {τ m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ P.x0 t)
    (hwnear : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z' => w z' t) (dx w z t) z)
    (hw2 : HasDerivAt (fun z => dx w z t) (dxx w y t) y) :
    dxx (thetaP P τ m δ κ w) y t = dxx w y t := by
  have hev : (fun z => dx (thetaP P τ m δ κ w) z t)
      =ᶠ[𝓝 y] (fun z => dx w z t - δ * dx (fun x t => foldP P τ κ x t) z t) := by
    filter_upwards [hwnear, isOpen_compl_singleton.mem_nhds (show y ∈ ({P.x0 t} : Set ℝ)ᶜ from hne)]
      with z hz hzne
    exact thetaP_dx hzne hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (fun z => dx (fun x t => foldP P τ κ x t) z t) =ᶠ[𝓝 y]
        (fun _ => -(theta τ t)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact foldP_dx_of_gt hz
    have hev2 : (fun z => dx (thetaP P τ m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * -(theta τ t)) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    have hD : HasDerivAt (fun z => dx w z t - δ * -(theta τ t)) (dxx w y t) y :=
      hw2.sub_const (δ * -(theta τ t))
    rw [show dxx (thetaP P τ m δ κ w) y t
        = deriv (fun z => dx (thetaP P τ m δ κ w) z t) y from rfl, hev2.deriv_eq, hD.deriv]
  · have hconst : (fun z => dx (fun x t => foldP P τ κ x t) z t) =ᶠ[𝓝 y]
        (fun _ => theta τ t) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact foldP_dx_of_lt hz
    have hev2 : (fun z => dx (thetaP P τ m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * theta τ t) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    have hD : HasDerivAt (fun z => dx w z t - δ * theta τ t) (dxx w y t) y :=
      hw2.sub_const (δ * theta τ t)
    rw [show dxx (thetaP P τ m δ κ w) y t
        = deriv (fun z => dx (thetaP P τ m δ κ w) z t) y from rfl, hev2.deriv_eq, hD.deriv]

theorem thetaP_hasDerivAt_dxx {P : EquationData} {τ m δ κ : ℝ} {w : Function2} {y t : ℝ}
    (hne : y ≠ P.x0 t)
    (hwnear : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z' => w z' t) (dx w z t) z)
    (hw2 : HasDerivAt (fun z => dx w z t) (dxx w y t) y) :
    HasDerivAt (fun z => dx (thetaP P τ m δ κ w) z t)
      (dxx (thetaP P τ m δ κ w) y t) y := by
  have hd : dxx (thetaP P τ m δ κ w) y t = dxx w y t := thetaP_dxx (κ := κ) hne hwnear hw2
  rw [hd]
  have hev : (fun z => dx (thetaP P τ m δ κ w) z t)
      =ᶠ[𝓝 y] (fun z => dx w z t - δ * dx (fun x t => foldP P τ κ x t) z t) := by
    filter_upwards [hwnear, isOpen_compl_singleton.mem_nhds (show y ∈ ({P.x0 t} : Set ℝ)ᶜ from hne)]
      with z hz hzne
    exact thetaP_dx hzne hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (fun z => dx (fun x t => foldP P τ κ x t) z t) =ᶠ[𝓝 y]
        (fun _ => -(theta τ t)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact foldP_dx_of_gt hz
    have hev2 : (fun z => dx (thetaP P τ m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * -(theta τ t)) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    exact (hw2.sub_const (δ * -(theta τ t))).congr_of_eventuallyEq hev2
  · have hconst : (fun z => dx (fun x t => foldP P τ κ x t) z t) =ᶠ[𝓝 y]
        (fun _ => theta τ t) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact foldP_dx_of_lt hz
    have hev2 : (fun z => dx (thetaP P τ m δ κ w) z t) =ᶠ[𝓝 y]
        (fun z => dx w z t - δ * theta τ t) := by
      filter_upwards [hev, hconst] with z h1 h2
      rw [h1, h2]
    exact (hw2.sub_const (δ * theta τ t)).congr_of_eventuallyEq hev2

theorem thetaP_dt_val {P : EquationData} {τ m δ κ : ℝ} {w : Function2} {x t : ℝ}
    (hw : HasDerivAt (fun s => w x s) (dt w x t) t)
    (hφ : HasDerivAt (fun s => foldP P τ κ x s) (dt (fun x t => foldP P τ κ x t) x t) t) :
    dt (thetaP P τ m δ κ w) x t
      = dt w x t - δ * dt (fun x t => foldP P τ κ x t) x t := by
  have hcomb : HasDerivAt (fun s => thetaP P τ m δ κ w x s)
      (dt w x t - δ * dt (fun x t => foldP P τ κ x t) x t) t :=
    (hw.sub_const m).sub (hφ.const_mul δ)
  exact hcomb.deriv

theorem linearOp_thetaP_eq {P : EquationData} {τ m δ κ ε : ℝ} {b c w : Function2} {p : ℝ × ℝ}
    (hdx : dx (thetaP P τ m δ κ w) p.1 p.2
      = dx w p.1 p.2 - δ * dx (fun x t => foldP P τ κ x t) p.1 p.2)
    (hdxx : dxx (thetaP P τ m δ κ w) p.1 p.2 = dxx w p.1 p.2)
    (hdxx0 : dxx (fun x t => foldP P τ κ x t) p.1 p.2 = 0)
    (hdt : dt (thetaP P τ m δ κ w) p.1 p.2
      = dt w p.1 p.2 - δ * dt (fun x t => foldP P τ κ x t) p.1 p.2) :
    linearOp ε b c (thetaP P τ m δ κ w) p.1 p.2
      = linearOp ε b c w p.1 p.2 + c p.1 p.2 * m
        - δ * linearOp ε b c (fun x t => foldP P τ κ x t) p.1 p.2 := by
  simp only [linearOp] at *
  rw [hdx, hdxx, hdxx0, hdt]
  have hv : thetaP P τ m δ κ w p.1 p.2
      = (w p.1 p.2 - m) - δ * foldP P τ κ p.1 p.2 := rfl
  rw [hv]
  ring

theorem linearOp_thetaP_leb {P : EquationData} {τ ε γ N M K κ δ m : ℝ}
    {b c w : Function2} {p : ℝ × ℝ}
    (hm : m < 0) (hδ : 0 < δ)
    (hcl : γ ≤ c p.1 p.2)
    (hLw : linearOp ε b c w p.1 p.2 ≤ 0)
    (hLφ : -(ε * (2 + κ + K) + M + N * (2 + κ)) ≤
      linearOp ε b c (fun x t => foldP P τ κ x t) p.1 p.2)
    (hδM : δ * (ε * (2 + κ + K) + M + N * (2 + κ)) ≤ γ * (-m))
    (hid : linearOp ε b c (thetaP P τ m δ κ w) p.1 p.2
      = linearOp ε b c w p.1 p.2 + c p.1 p.2 * m
        - δ * linearOp ε b c (fun x t => foldP P τ κ x t) p.1 p.2) :
    linearOp ε b c (thetaP P τ m δ κ w) p.1 p.2 ≤ 0 := by
  rw [hid]
  have hcm : c p.1 p.2 * m ≤ γ * m := by nlinarith
  have hδφ : -δ * linearOp ε b c (fun x t => foldP P τ κ x t) p.1 p.2
      ≤ δ * (ε * (2 + κ + K) + M + N * (2 + κ)) := by nlinarith
  nlinarith

theorem damped_min_slab {P : EquationData} {τ S ε γ N M K κ : ℝ} {b c w : Function2}
    (hε : 0 < ε) (hγ : 0 < γ) (hγN : γ ≤ N) (hM : 0 ≤ M) (hκpos : 0 < κ)
    (hτS : τ < S)
    (hx0c : Continuous P.x0) (hx0d : ∀ t, HasDerivAt P.x0 (deriv P.x0 t) t)
    (hx0K : ∀ t ∈ Icc τ S, |deriv P.x0 t| ≤ K)
    (hinside : ∀ t, P.x0 t ∈ Ioo (-1 : ℝ) 1)
    (hlb : ∀ p ∈ leftOpen P.x0 ∩ futureOpen τ, p.2 ≤ S →
      |b p.1 p.2| ≤ M ∧ γ ≤ c p.1 p.2 ∧ c p.1 p.2 ≤ N)
    (hrb : ∀ p ∈ rightOpen P.x0 ∩ futureOpen τ, p.2 ≤ S →
      |b p.1 p.2| ≤ M ∧ γ ≤ c p.1 p.2 ∧ c p.1 p.2 ≤ N)
    (hcont : ContinuousOn (Function.uncurry w) (futureClosed τ))
    (hpm : ParabolicC21On w (leftOpen P.x0 ∩ futureOpen τ))
    (hpp : ParabolicC21On w (rightOpen P.x0 ∩ futureOpen τ))
    (htr : FutureTraces P τ w)
    (hinit : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ w x τ)
    (hbdy : ∀ t, τ ≤ t → 0 ≤ w (-1) t ∧ 0 ≤ w 1 t)
    (hjump : NegativeJumpOn P w (Ioi τ))
    (hL : ∀ p ∈ leftOpen P.x0 ∩ futureOpen τ, p.2 ≤ S → w p.1 p.2 < 0 →
      linearOp ε b c w p.1 p.2 ≤ 0)
    (hR : ∀ p ∈ rightOpen P.x0 ∩ futureOpen τ, p.2 ≤ S → w p.1 p.2 < 0 →
      linearOp ε b c w p.1 p.2 ≤ 0) :
    ∀ p ∈ futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}, 0 ≤ w p.1 p.2 := by
  intro p hp
  by_contra hcon
  have hpneg : w p.1 p.2 < 0 := not_le.mp hcon
  obtain ⟨r, hrK, hminr⟩ := exists_isMinOn_slab (w := w) hcont hτS.le
  set m : ℝ := w r.1 r.2 with hmdef
  have hm_lt : m < 0 := by
    have h1 : w r.1 r.2 ≤ w p.1 p.2 := hminr hp
    rw [hmdef]; linarith
  have hκnn : 0 ≤ κ := hκpos.le
  have hKnn : 0 ≤ K := by
    have h := hx0K τ ⟨le_refl τ, hτS.le⟩
    linarith [abs_nonneg (deriv P.x0 τ)]
  set N1 : ℝ := ε * (2 + κ + K) + M + N * (2 + κ) with hN1def
  have hN1pos : 0 < N1 := by
    have h1 : 0 < ε * (2 + κ + K) := by nlinarith
    rw [hN1def]; nlinarith
  have hNnn : 0 ≤ N := le_trans hγ.le hγN
  set δ : ℝ := min ((-m) / (2 * (2 + κ))) (γ * (-m) / N1) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    apply lt_min
    · have h1 : (0:ℝ) < -m := by linarith
      have h2 : (0:ℝ) < 2 * (2 + κ) := by nlinarith
      exact div_pos h1 h2
    · have h1 : (0:ℝ) < -m := by linarith
      have h2 : 0 < γ * (-m) := mul_pos hγ h1
      exact div_pos h2 hN1pos
  have hδ1 : δ * (2 + κ) ≤ -m := by
    have hle : δ ≤ (-m) / (2 * (2 + κ)) := by rw [hδdef]; exact min_le_left _ _
    have h2 : (0:ℝ) < 2 * (2 + κ) := by nlinarith
    have hstep : δ * (2 + κ) ≤ ((-m) / (2 * (2 + κ))) * (2 + κ) :=
      mul_le_mul_of_nonneg_right hle (by nlinarith)
    have heq : ((-m) / (2 * (2 + κ))) * (2 + κ) = (-m) / 2 := by
      rw [div_mul_eq_mul_div]; field_simp
    rw [heq] at hstep; linarith
  have hδ2 : δ * N1 ≤ γ * (-m) := by
    have hle : δ ≤ γ * (-m) / N1 := by rw [hδdef]; exact min_le_right _ _
    have h := mul_le_mul_of_nonneg_right hle hN1pos.le
    rwa [div_mul_cancel₀ _ hN1pos.ne'] at h

  have hwneg_of_neg : ∀ (q : ℝ × ℝ), -1 ≤ q.1 → q.1 ≤ 1 → τ ≤ q.2 →
      thetaP P τ m δ κ w q.1 q.2 < 0 → w q.1 q.2 < 0 := by
    intro q hq1 hq2 hqτ hΘneg
    have hφ : foldP P τ κ q.1 q.2 ≤ 2 + κ :=
      (abs_le.mp (abs_foldP_le hqτ hq1 hq2 (hinside q.2).1 (hinside q.2).2 hκnn)).2
    have hv : thetaP P τ m δ κ w q.1 q.2
        = (w q.1 q.2 - m) - δ * foldP P τ κ q.1 q.2 := rfl
    have hδφ : δ * foldP P τ κ q.1 q.2 ≤ -m :=
      le_trans (mul_le_mul_of_nonneg_left hφ hδpos.le) hδ1
    rw [hv] at hΘneg
    linarith

  have data : ∀ (q : ℝ × ℝ) (η : ℝ), -1 < q.1 → q.1 < 1 → τ < q.2 → q.2 ≤ S →
      q.1 ≠ P.x0 q.2 → thetaP P τ m δ κ w q.1 q.2 < 0 → 0 < η →
      η ≤ |q.1 - P.x0 q.2| → η ≤ q.1 + 1 → η ≤ 1 - q.1 →
      (∀ y ∈ Ioo (q.1 - η) (q.1 + η),
          HasDerivAt (fun z => thetaP P τ m δ κ w z q.2)
            (dx (thetaP P τ m δ κ w) y q.2) y) ∧
      HasDerivAt (fun y => dx (thetaP P τ m δ κ w) y q.2)
        (dxx (thetaP P τ m δ κ w) q.1 q.2) q.1 ∧
      HasDerivAt (fun t => thetaP P τ m δ κ w q.1 t)
        (dt (thetaP P τ m δ κ w) q.1 q.2) q.2 ∧
      linearOp ε b c (thetaP P τ m δ κ w) q.1 q.2 ≤ 0 := by
    intro q η hq1 hq2 hqτ hqS hne hΘneg hη hηne hη1 hη2
    have hqτle : τ ≤ q.2 := hqτ.le
    have hsides : q.1 < P.x0 q.2 ∨ P.x0 q.2 < q.1 := lt_or_gt_of_ne hne
    have hwneg : w q.1 q.2 < 0 := hwneg_of_neg q hq1.le hq2.le hqτle hΘneg
    obtain ⟨hbq, hcq1, hcq2, hLw⟩ :
        |b q.1 q.2| ≤ M ∧ γ ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ N ∧
          linearOp ε b c w q.1 q.2 ≤ 0 := by
      rcases hsides with hlt | hgt
      · have hmem : q ∈ leftOpen P.x0 ∩ futureOpen τ :=
          ⟨⟨hq1, hlt⟩, ⟨⟨hq1, hq2⟩, hqτ⟩⟩
        obtain ⟨h1, h2, h3⟩ := hlb q hmem hqS
        exact ⟨h1, h2, h3, hL q hmem hqS hwneg⟩
      · have hmem : q ∈ rightOpen P.x0 ∩ futureOpen τ :=
          ⟨⟨hgt, hq2⟩, ⟨⟨hq1, hq2⟩, hqτ⟩⟩
        obtain ⟨h1, h2, h3⟩ := hrb q hmem hqS
        exact ⟨h1, h2, h3, hR q hmem hqS hwneg⟩
    have hwdx : HasDerivAt (fun z => w z q.2) (dx w q.1 q.2) q.1 := by
      rcases hsides with hlt | hgt
      · exact hpm.has_dx q ⟨⟨hq1, hlt⟩, ⟨⟨hq1, hq2⟩, hqτ⟩⟩
      · exact hpp.has_dx q ⟨⟨hgt, hq2⟩, ⟨⟨hq1, hq2⟩, hqτ⟩⟩
    have hw2 : HasDerivAt (fun z => dx w z q.2) (dxx w q.1 q.2) q.1 := by
      rcases hsides with hlt | hgt
      · exact hpm.has_dxx q ⟨⟨hq1, hlt⟩, ⟨⟨hq1, hq2⟩, hqτ⟩⟩
      · exact hpp.has_dxx q ⟨⟨hgt, hq2⟩, ⟨⟨hq1, hq2⟩, hqτ⟩⟩
    have hwdt : HasDerivAt (fun s => w q.1 s) (dt w q.1 q.2) q.2 := by
      rcases hsides with hlt | hgt
      · exact hpm.has_dt q ⟨⟨hq1, hlt⟩, ⟨⟨hq1, hq2⟩, hqτ⟩⟩
      · exact hpp.has_dt q ⟨⟨hgt, hq2⟩, ⟨⟨hq1, hq2⟩, hqτ⟩⟩
    have hwnear : ∀ᶠ z in 𝓝 q.1, HasDerivAt (fun z' => w z' q.2) (dx w z q.2) z := by
      rcases hsides with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt, Ioi_mem_nhds hq1] with z hz1 hz2
        have hz3 : z < 1 := lt_trans hz1 (hinside q.2).2
        exact hpm.has_dx (z, q.2) ⟨⟨hz2, hz1⟩, ⟨⟨hz2, hz3⟩, hqτ⟩⟩
      · filter_upwards [Ioi_mem_nhds hgt, Iio_mem_nhds hq2] with z hz1 hz2
        have hz3 : -1 < z := lt_trans (hinside q.2).1 hz1
        exact hpp.has_dx (z, q.2) ⟨⟨hz1, hz2⟩, ⟨⟨hz3, hz2⟩, hqτ⟩⟩
    have hx0cAt : ContinuousAt P.x0 q.2 := hx0c.continuousAt
    have hx0dAt : HasDerivAt P.x0 (deriv P.x0 q.2) q.2 := hx0d q.2
    have hKq : |deriv P.x0 q.2| ≤ K := hx0K q.2 ⟨hqτle, hqS⟩
    have hdxv : dx (thetaP P τ m δ κ w) q.1 q.2
        = dx w q.1 q.2 - δ * dx (fun x t => foldP P τ κ x t) q.1 q.2 :=
      thetaP_dx (P := P) (τ := τ) (m := m) (δ := δ) (κ := κ) hne hwdx
    have hdxxv : dxx (thetaP P τ m δ κ w) q.1 q.2 = dxx w q.1 q.2 :=
      thetaP_dxx (κ := κ) hne hwnear hw2
    have hφdt : HasDerivAt (fun s => foldP P τ κ q.1 s)
        (dt (fun x t => foldP P τ κ x t) q.1 q.2) q.2 :=
      foldP_hasDerivAt_t_of_ne hx0cAt hx0dAt hne
    have hdtv : dt (thetaP P τ m δ κ w) q.1 q.2
        = dt w q.1 q.2 - δ * dt (fun x t => foldP P τ κ x t) q.1 q.2 :=
      thetaP_dt_val hwdt hφdt
    have hdxx0 : dxx (fun x t => foldP P τ κ x t) q.1 q.2 = 0 := foldP_dxx_of_ne hne
    have hLφ : -(ε * (2 + κ + K) + M + N * (2 + κ)) ≤
        linearOp ε b c (fun x t => foldP P τ κ x t) q.1 q.2 :=
      linearOp_foldP_ge (P := P) (τ := τ) (κ := κ) (ε := ε) (K := K) (M := M) (N := N)
        (b := b) (c := c) (x := q.1) (t := q.2)
        hε hκnn hM hNnn hsides hx0cAt hx0dAt hbq hcq2 hKq hqτle hq1.le hq2.le
        (hinside q.2).1 (hinside q.2).2
    have hid := linearOp_thetaP_eq (ε := ε) (b := b) (c := c) (p := q) hdxv hdxxv hdxx0 hdtv
    have heq : linearOp ε b c (thetaP P τ m δ κ w) q.1 q.2 ≤ 0 :=
      linearOp_thetaP_leb (γ := γ) (N := N) (M := M) (K := K) (κ := κ) (δ := δ) (m := m)
        (ε := ε) (b := b) (c := c) (w := w) (p := q)
        hm_lt hδpos hcq1 hLw hLφ (by simpa [hN1def] using hδ2) hid
    refine ⟨?_, ?_, ?_, heq⟩
    · intro y hy
      have hylt : |y - q.1| < η := by
        rw [abs_lt]; constructor <;> [linarith [hy.1]; linarith [hy.2]]
      have hyabs : |y - q.1| < |q.1 - P.x0 q.2| := lt_of_lt_of_le hylt hηne
      have hyne : y ≠ P.x0 q.2 := by
        rcases hsides with hlt | hgt
        · have := (lt_of_abs_sub_lt_abs_sub hyabs).1 hlt; linarith
        · have := (lt_of_abs_sub_lt_abs_sub hyabs).2 hgt; linarith
      have hyin : -1 < y ∧ y < 1 := by
        constructor
        · have h1 : -(y - q.1) ≤ |y - q.1| := neg_le_abs _
          have h2 : |y - q.1| < q.1 + 1 := lt_of_lt_of_le hylt hη1
          linarith
        · have h1 : y - q.1 ≤ |y - q.1| := le_abs_self _
          have h2 : |y - q.1| < 1 - q.1 := lt_of_lt_of_le hylt hη2
          linarith
      have hwdy : HasDerivAt (fun z => w z q.2) (dx w y q.2) y := by
        rcases hsides with hlt | hgt
        · have hys : y < P.x0 q.2 := (lt_of_abs_sub_lt_abs_sub hyabs).1 hlt
          exact hpm.has_dx (y, q.2) ⟨⟨hyin.1, hys⟩, ⟨⟨hyin.1, hyin.2⟩, hqτ⟩⟩
        · have hys : P.x0 q.2 < y := (lt_of_abs_sub_lt_abs_sub hyabs).2 hgt
          exact hpp.has_dx (y, q.2) ⟨⟨hys, hyin.2⟩, ⟨⟨hyin.1, hyin.2⟩, hqτ⟩⟩
      have hφy := foldP_hasDerivAt_x_of_ne (P := P) (τ := τ) (κ := κ) hyne
      have hcomb : HasDerivAt (fun z => thetaP P τ m δ κ w z q.2)
          (dx w y q.2 - δ * dx (fun x t => foldP P τ κ x t) y q.2) y :=
        (hwdy.sub_const m).sub (hφy.const_mul δ)
      rw [thetaP_dx (P := P) (τ := τ) (m := m) (δ := δ) (κ := κ) hyne hwdy]
      exact hcomb
    · exact thetaP_hasDerivAt_dxx (κ := κ) hne hwnear hw2
    · have hcomb : HasDerivAt (fun s => thetaP P τ m δ κ w q.1 s)
          (dt w q.1 q.2 - δ * dt (fun x t => foldP P τ κ x t) q.1 q.2) q.2 :=
        (hwdt.sub_const m).sub (hφdt.const_mul δ)
      rw [hdtv]
      exact hcomb

  have hkey : ∀ q ∈ futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S},
      0 ≤ thetaP P τ m δ κ w q.1 q.2 := by
    intro q hq
    by_contra hqn
    have hqneg : thetaP P τ m δ κ w q.1 q.2 < 0 := not_le.mp hqn
    have hΘcont : ContinuousOn (fun z : ℝ × ℝ => thetaP P τ m δ κ w z.1 z.2)
        (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) := by
      have h1 : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2 - m)
          (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) :=
        (hcont.mono inter_subset_left).sub continuousOn_const
      have h2 : ContinuousOn (fun z : ℝ × ℝ => δ * foldP P τ κ z.1 z.2)
          (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) :=
        ((continuousOn_foldP hx0c).mono inter_subset_left).const_mul δ
      exact h1.sub h2
    obtain ⟨s, hsK, hminS⟩ := (isCompact_futureClosed_slab τ S).exists_isMinOn
      (nonempty_futureClosed_slab hτS.le) hΘcont
    have hsneg : thetaP P τ m δ κ w s.1 s.2 < 0 := lt_of_le_of_lt (hminS hq) hqneg
    have hminS_all : ∀ q : ℝ × ℝ, q ∈ futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S} →
        thetaP P τ m δ κ w s.1 s.2 ≤ thetaP P τ m δ κ w q.1 q.2 := by
      intro q hq'
      exact hminS hq'
    have hs1 : -1 ≤ s.1 := hsK.1.1.1
    have hs2 : s.1 ≤ 1 := hsK.1.1.2
    have hsτ : τ ≤ s.2 := hsK.1.2
    have hsS : s.2 ≤ S := hsK.2
    rcases eq_or_lt_of_le hsτ with hτ0 | hτ1
    · have hφ0 : foldP P τ κ s.1 s.2 = 0 := (foldP_zero_iff hsτ hκpos).mpr hτ0.symm
      have hws : 0 ≤ w s.1 s.2 := by
        rw [← hτ0]; exact hinit s.1 ⟨hs1, hs2⟩
      have hv : thetaP P τ m δ κ w s.1 s.2
          = (w s.1 s.2 - m) - δ * foldP P τ κ s.1 s.2 := rfl
      rw [hv, hφ0] at hsneg
      linarith
    · by_cases hxb : s.1 = -1 ∨ s.1 = 1
      · have hws : 0 ≤ w s.1 s.2 := by
          rcases hxb with h | h
          · rw [h]; exact (hbdy s.2 hsτ).1
          · rw [h]; exact (hbdy s.2 hsτ).2
        have hφle : foldP P τ κ s.1 s.2 ≤ 2 + κ :=
          (abs_le.mp (abs_foldP_le hsτ hs1 hs2 (hinside s.2).1 (hinside s.2).2 hκnn)).2
        have hv : thetaP P τ m δ κ w s.1 s.2
            = (w s.1 s.2 - m) - δ * foldP P τ κ s.1 s.2 := rfl
        have hδφ : δ * foldP P τ κ s.1 s.2 ≤ -m :=
          le_trans (mul_le_mul_of_nonneg_left hφle hδpos.le) hδ1
        rw [hv] at hsneg
        linarith
      · have hsx1 : -1 < s.1 := lt_of_le_of_ne hs1 (by
          intro h; exact hxb (Or.inl h.symm))
        have hsx2 : s.1 < 1 := lt_of_le_of_ne hs2 (by
          intro h; exact hxb (Or.inr h))
        by_cases hiface : s.1 = P.x0 s.2
        · have hminΘ : IsMinOn (Function.uncurry (thetaP P τ m δ κ w))
              (futureClosed τ ∩ {q : ℝ × ℝ | q.2 ≤ S}) (P.x0 s.2, s.2) := by
            have he : (P.x0 s.2, s.2) = s := by rw [← hiface]
            rw [he]; exact hminS
          have hwneg : w (P.x0 s.2) s.2 < 0 := by
            have h := hwneg_of_neg s hs1 hs2 hsτ hsneg
            rwa [hiface] at h
          have hjs : interfaceJump P w s.2 ≤ 0 := hjump s.2 hτ1 hwneg
          exact no_neg_min_interface (P := P) (τ := τ) (S := S) (δ := δ) (κ := κ) (m := m)
            (w := w) (t := s.2) hδpos (theta_pos hτ1) (hinside s.2) hsτ hsS hminΘ hjs
            (htr.left s.2 hτ1) (htr.right s.2 hτ1)
        ·
          have hbds : |b s.1 s.2| ≤ M ∧ γ ≤ c s.1 s.2 ∧ c s.1 s.2 ≤ N ∧
              linearOp ε b c w s.1 s.2 ≤ 0 := by
            rcases lt_or_gt_of_ne hiface with hlt | hgt
            · have hmem : s ∈ leftOpen P.x0 ∩ futureOpen τ :=
                ⟨⟨hsx1, hlt⟩, ⟨⟨hsx1, hsx2⟩, hτ1⟩⟩
              obtain ⟨h1, h2, h3⟩ := hlb s hmem hsS
              exact ⟨h1, h2, h3, hL s hmem hsS (hwneg_of_neg s hs1 hs2 hsτ hsneg)⟩
            · have hmem : s ∈ rightOpen P.x0 ∩ futureOpen τ :=
                ⟨⟨hgt, hsx2⟩, ⟨⟨hsx1, hsx2⟩, hτ1⟩⟩
              obtain ⟨h1, h2, h3⟩ := hrb s hmem hsS
              exact ⟨h1, h2, h3, hR s hmem hsS (hwneg_of_neg s hs1 hs2 hsτ hsneg)⟩
          obtain ⟨hbq, hcq1, hcq2, hLw⟩ := hbds
          by_cases htop : s.2 = S
          ·
            set X : ℝ := min (min (s.1 + 1) (1 - s.1))
              (min (s.2 - τ) |s.1 - P.x0 s.2|) with hXdef
            have hXpos : 0 < X := by
              rw [hXdef]
              apply lt_min
              · exact lt_min (by linarith) (by linarith)
              · exact lt_min (by linarith) (abs_pos.mpr (sub_ne_zero.mpr hiface))
            set η : ℝ := X / 2 with hηdef
            have hηpos : 0 < η := by rw [hηdef]; linarith
            have hηX : η ≤ X := by rw [hηdef]; linarith
            have hη1 : η ≤ s.1 + 1 := by
              have := le_trans hηX (le_trans (min_le_left _ _) (min_le_left _ _))
              linarith
            have hη2 : η ≤ 1 - s.1 := by
              have := le_trans hηX (le_trans (min_le_left _ _) (min_le_right _ _))
              linarith
            have hηne : η ≤ |s.1 - P.x0 s.2| := by
              have := le_trans hηX (le_trans (min_le_right _ _) (min_le_right _ _))
              linarith
            obtain ⟨hdxη, hdxx, hdt, heq⟩ :=
              data s η hsx1 hsx2 hτ1 hsS hiface hsneg hηpos hηne hη1 hη2
            have hminx : ∀ y, |y - s.1| < η →
                thetaP P τ m δ κ w s.1 s.2 ≤ thetaP P τ m δ κ w y s.2 := by
              intro y hy
              have hy1 : -1 ≤ y := by
                have h1 : -(y - s.1) ≤ |y - s.1| := neg_le_abs _
                have h2 : |y - s.1| < s.1 + 1 := lt_of_lt_of_le hy hη1
                linarith
              have hy2 : y ≤ 1 := by
                have h1 : y - s.1 ≤ |y - s.1| := le_abs_self _
                have h2 : |y - s.1| < 1 - s.1 := lt_of_lt_of_le hy hη2
                linarith
              exact hminS_all (y, s.2) ⟨⟨⟨hy1, hy2⟩, hsτ⟩, hsS⟩
            exact no_neg_min_top (τ := τ) (S := S) (ε := ε) (γ := γ) (b := b) (c := c)
              (Θ := thetaP P τ m δ κ w) (p := s) (η := η)
              hε hγ htop hηpos hminS hsx1 hsx2 hτ1 hsneg hcq1
              hdxη hdxx hminx hdt heq
          ·
            have hsS' : s.2 < S := lt_of_le_of_ne hsS htop
            set X : ℝ := min (min (s.1 + 1) (1 - s.1))
              (min (min (s.2 - τ) (S - s.2)) |s.1 - P.x0 s.2|) with hXdef
            have hXpos : 0 < X := by
              rw [hXdef]
              apply lt_min
              · exact lt_min (by linarith) (by linarith)
              · exact lt_min (lt_min (by linarith) (by linarith))
                  (abs_pos.mpr (sub_ne_zero.mpr hiface))
            set η : ℝ := X / 2 with hηdef
            have hηpos : 0 < η := by rw [hηdef]; linarith
            have hηX : η ≤ X := by rw [hηdef]; linarith
            have hη1 : η ≤ s.1 + 1 := by
              have := le_trans hηX (le_trans (min_le_left _ _) (min_le_left _ _))
              linarith
            have hη2 : η ≤ 1 - s.1 := by
              have := le_trans hηX (le_trans (min_le_left _ _) (min_le_right _ _))
              linarith
            have hηne : η ≤ |s.1 - P.x0 s.2| := by
              have := le_trans hηX (le_trans (min_le_right _ _) (min_le_right _ _))
              linarith
            have hηt : η ≤ min (s.2 - τ) (S - s.2) :=
              le_trans (le_trans hηX (min_le_right _ _)) (min_le_left _ _)
            obtain ⟨hdxA, hdxx, hdt, heq⟩ :=
              data s η hsx1 hsx2 hτ1 hsS hiface hsneg hηpos hηne hη1 hη2
            exact no_neg_min_interior (τ := τ) (S := S) (ε := ε) (γ := γ)
              (b := b) (c := c) (Θ := thetaP P τ m δ κ w) (p := s) (η := η)
              hε hγ hηpos (le_min hη1 hη2) hηt hminS hsneg hcq1 hdxx hdxA hdt heq

  have h1 : 0 ≤ thetaP P τ m δ κ w r.1 r.2 := hkey r hrK
  have h2 : thetaP P τ m δ κ w r.1 r.2 = -(δ * foldP P τ κ r.1 r.2) := by
    show (w r.1 r.2 - m) - δ * foldP P τ κ r.1 r.2 = _
    rw [← hmdef]; ring
  rw [h2] at h1
  have h3 : δ * foldP P τ κ r.1 r.2 ≤ 0 := by linarith
  have h4 : 0 ≤ foldP P τ κ r.1 r.2 := foldP_nonneg hrK.1.2 hκnn
  have h5 : foldP P τ κ r.1 r.2 = 0 := by nlinarith [h3, h4, hδpos]
  have h6 : r.2 = τ := (foldP_zero_iff hrK.1.2 hκpos).mp h5
  have h8 : 0 ≤ w r.1 r.2 := by
    rw [h6]; exact hinit r.1 hrK.1.1
  linarith [hm_lt]

noncomputable def mergeL (P : EquationData) (f g : Function2) : Function2 :=
  fun x t => if x < P.x0 t then f x t else g x t

theorem mergeL_left {P : EquationData} {f g : Function2} {q : ℝ × ℝ}
    (h : q ∈ leftOpen P.x0) : mergeL P f g q.1 q.2 = f q.1 q.2 := by
  unfold mergeL
  split
  · rfl
  · rename_i hlt
    exact absurd h.2 hlt

theorem mergeL_right {P : EquationData} {f g : Function2} {q : ℝ × ℝ}
    (h : q ∈ rightOpen P.x0) : mergeL P f g q.1 q.2 = g q.1 q.2 := by
  unfold mergeL
  split
  · rename_i hlt
    exact absurd hlt (not_lt.mpr h.1.le)
  · rfl

theorem ib_weak_proof : ∀ (P : EquationData) (ε τ : ℝ) (bm bp cm cp w : Function2),
    PhysicalGeometry P → ContDiff ℝ 1 P.x0 → 0 < ε →
    IBClass P τ w → FiniteHorizonBounds P τ bm bp cm cp →
    NegativeJumpOn P w (Ioi τ) →
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ w x τ) →
    (∀ t : ℝ, τ ≤ t → 0 ≤ w (-1) t ∧ 0 ≤ w 1 t) →
    (∀ p ∈ leftOpen P.x0 ∩ futureOpen τ, linearOp ε bm cm w p.1 p.2 ≤ 0) →
    (∀ p ∈ rightOpen P.x0 ∩ futureOpen τ, linearOp ε bp cp w p.1 p.2 ≤ 0) →
    ∀ p ∈ futureClosed τ, 0 ≤ w p.1 p.2 := by
  intro P ε τ bm bp cm cp w hgeom hx0 hε hcls hbnd hjump hinit hbd hm hp p hpf
  by_contra hcon
  have hpneg : w p.1 p.2 < 0 := not_le.mp hcon
  set S : ℝ := p.2 + 2 with hSdef
  have hτS : τ < S := by rw [hSdef]; linarith [hpf.2]
  obtain ⟨M, hMnn, hMl, hMr⟩ := hbnd S hτS
  obtain ⟨hx0diff, hx0derivcont⟩ := contDiff_one_iff_deriv.mp hx0
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc τ S)
    hx0derivcont.continuousOn
  have hK' : ∀ t ∈ Icc τ S, |deriv P.x0 t| ≤ K := by
    intro t ht
    have := hK t ht
    simpa [Real.norm_eq_abs] using this
  have hx0d : ∀ t, HasDerivAt P.x0 (deriv P.x0 t) t := fun t => (hx0diff t).hasDerivAt
  set lam : ℝ := (1 + M) / ε with hlamdef
  have hεlam : ε * lam = 1 + M := by
    rw [hlamdef]; field_simp
  have hopenL : IsOpen (leftOpen P.x0 ∩ futureOpen τ) :=
    (isOpen_leftOpen hgeom.interface_continuous).inter (isOpen_futureOpen τ)
  have hopenR : IsOpen (rightOpen P.x0 ∩ futureOpen τ) :=
    (isOpen_rightOpen hgeom.interface_continuous).inter (isOpen_futureOpen τ)

  have hbL : ∀ q ∈ leftOpen P.x0 ∩ futureOpen τ, q.2 ≤ S →
      |mergeL P bm bp q.1 q.2| ≤ M ∧
        (1 : ℝ) ≤ min (mergeL P cm cp q.1 q.2 + ε * lam) 1 ∧
        min (mergeL P cm cp q.1 q.2 + ε * lam) 1 ≤ 1 := by
    intro q hq hqS
    obtain ⟨h1, h2⟩ := hMl q hq hqS
    have hbq : mergeL P bm bp q.1 q.2 = bm q.1 q.2 := mergeL_left hq.1
    have hcq : mergeL P cm cp q.1 q.2 = cm q.1 q.2 := mergeL_left hq.1
    refine ⟨by rw [hbq]; exact h1, le_min (by rw [hcq, hεlam]; linarith) le_rfl,
      min_le_right _ _⟩
  have hbR : ∀ q ∈ rightOpen P.x0 ∩ futureOpen τ, q.2 ≤ S →
      |mergeL P bm bp q.1 q.2| ≤ M ∧
        (1 : ℝ) ≤ min (mergeL P cm cp q.1 q.2 + ε * lam) 1 ∧
        min (mergeL P cm cp q.1 q.2 + ε * lam) 1 ≤ 1 := by
    intro q hq hqS
    obtain ⟨h1, h2⟩ := hMr q hq hqS
    have hbq : mergeL P bm bp q.1 q.2 = bp q.1 q.2 := mergeL_right hq.1
    have hcq : mergeL P cm cp q.1 q.2 = cp q.1 q.2 := mergeL_right hq.1
    refine ⟨by rw [hbq]; exact h1, le_min (by rw [hcq, hεlam]; linarith) le_rfl,
      min_le_right _ _⟩

  have heqL : ∀ q ∈ leftOpen P.x0 ∩ futureOpen τ, q.2 ≤ S →
      scaleFun τ lam w q.1 q.2 < 0 →
      linearOp ε (mergeL P bm bp) (fun x t => min (mergeL P cm cp x t + ε * lam) 1)
        (scaleFun τ lam w) q.1 q.2 ≤ 0 := by
    intro q hq hqS hvneg
    have hfac : 0 < dampFac τ lam q.2 := dampFac_pos _ _ _
    have hwneg : w q.1 q.2 < 0 := by
      have hvq : scaleFun τ lam w q.1 q.2 = dampFac τ lam q.2 * w q.1 q.2 := rfl
      rw [hvq] at hvneg
      by_contra hle
      have hle' : 0 ≤ w q.1 q.2 := not_lt.mp hle
      nlinarith [hvneg, hfac, hle']
    have hLin : linearOp ε (mergeL P bm bp)
        (fun x t => mergeL P cm cp x t + ε * lam) (scaleFun τ lam w) q.1 q.2
        = dampFac τ lam q.2 * linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2 :=
      linearOp_scaleFun_add (ε := ε) (τ := τ) (lam := lam) (b := mergeL P bm bp)
        (c := mergeL P cm cp) (w := w) hopenL hq hcls.parabolic_m
    have hLwle : linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2 ≤ 0 := by
      have hbq : mergeL P bm bp q.1 q.2 = bm q.1 q.2 := mergeL_left hq.1
      have hcq : mergeL P cm cp q.1 q.2 = cm q.1 q.2 := mergeL_left hq.1
      have h := hm q hq
      simp only [linearOp, hbq, hcq] at h ⊢
      exact h
    have hsplit : linearOp ε (mergeL P bm bp)
        (fun x t => min (mergeL P cm cp x t + ε * lam) 1) (scaleFun τ lam w) q.1 q.2
        = linearOp ε (mergeL P bm bp) (fun x t => mergeL P cm cp x t + ε * lam)
            (scaleFun τ lam w) q.1 q.2
          + ((mergeL P cm cp q.1 q.2 + ε * lam)
              - min (mergeL P cm cp q.1 q.2 + ε * lam) 1) * scaleFun τ lam w q.1 q.2 := by
      simp only [linearOp]; ring
    rw [hsplit, hLin]
    have hd1 : dampFac τ lam q.2 * linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2
        ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfac.le hLwle
    have hd2 : ((mergeL P cm cp q.1 q.2 + ε * lam)
        - min (mergeL P cm cp q.1 q.2 + ε * lam) 1) * scaleFun τ lam w q.1 q.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [min_le_left (mergeL P cm cp q.1 q.2 + ε * lam) 1])
        hvneg.le
    linarith
  have heqR : ∀ q ∈ rightOpen P.x0 ∩ futureOpen τ, q.2 ≤ S →
      scaleFun τ lam w q.1 q.2 < 0 →
      linearOp ε (mergeL P bm bp) (fun x t => min (mergeL P cm cp x t + ε * lam) 1)
        (scaleFun τ lam w) q.1 q.2 ≤ 0 := by
    intro q hq hqS hvneg
    have hfac : 0 < dampFac τ lam q.2 := dampFac_pos _ _ _
    have hwneg : w q.1 q.2 < 0 := by
      have hvq : scaleFun τ lam w q.1 q.2 = dampFac τ lam q.2 * w q.1 q.2 := rfl
      rw [hvq] at hvneg
      by_contra hle
      have hle' : 0 ≤ w q.1 q.2 := not_lt.mp hle
      nlinarith [hvneg, hfac, hle']
    have hLin : linearOp ε (mergeL P bm bp)
        (fun x t => mergeL P cm cp x t + ε * lam) (scaleFun τ lam w) q.1 q.2
        = dampFac τ lam q.2 * linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2 :=
      linearOp_scaleFun_add (ε := ε) (τ := τ) (lam := lam) (b := mergeL P bm bp)
        (c := mergeL P cm cp) (w := w) hopenR hq hcls.parabolic_p
    have hLwle : linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2 ≤ 0 := by
      have hbq : mergeL P bm bp q.1 q.2 = bp q.1 q.2 := mergeL_right hq.1
      have hcq : mergeL P cm cp q.1 q.2 = cp q.1 q.2 := mergeL_right hq.1
      have h := hp q hq
      simp only [linearOp, hbq, hcq] at h ⊢
      exact h
    have hsplit : linearOp ε (mergeL P bm bp)
        (fun x t => min (mergeL P cm cp x t + ε * lam) 1) (scaleFun τ lam w) q.1 q.2
        = linearOp ε (mergeL P bm bp) (fun x t => mergeL P cm cp x t + ε * lam)
            (scaleFun τ lam w) q.1 q.2
          + ((mergeL P cm cp q.1 q.2 + ε * lam)
              - min (mergeL P cm cp q.1 q.2 + ε * lam) 1) * scaleFun τ lam w q.1 q.2 := by
      simp only [linearOp]; ring
    rw [hsplit, hLin]
    have hd1 : dampFac τ lam q.2 * linearOp ε (mergeL P bm bp) (mergeL P cm cp) w q.1 q.2
        ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfac.le hLwle
    have hd2 : ((mergeL P cm cp q.1 q.2 + ε * lam)
        - min (mergeL P cm cp q.1 q.2 + ε * lam) 1) * scaleFun τ lam w q.1 q.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [min_le_left (mergeL P cm cp q.1 q.2 + ε * lam) 1])
        hvneg.le
    linarith

  have hinitS : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ scaleFun τ lam w x τ := by
    intro x hx
    have h1 : scaleFun τ lam w x τ = dampFac τ lam τ * w x τ := rfl
    rw [h1, dampFac_self, one_mul]
    exact hinit x hx
  have hbdS : ∀ t : ℝ, τ ≤ t → 0 ≤ scaleFun τ lam w (-1) t ∧
      0 ≤ scaleFun τ lam w 1 t := by
    intro t ht
    have h1 : scaleFun τ lam w (-1) t = dampFac τ lam t * w (-1) t := rfl
    have h2 : scaleFun τ lam w 1 t = dampFac τ lam t * w 1 t := rfl
    obtain ⟨ha, hb⟩ := hbd t ht
    exact ⟨by rw [h1]; exact mul_nonneg (dampFac_pos _ _ _).le ha,
      by rw [h2]; exact mul_nonneg (dampFac_pos _ _ _).le hb⟩
  have hmaster := damped_min_slab (P := P) (τ := τ) (S := S) (ε := ε) (γ := 1) (N := 1)
    (M := M) (K := K) (κ := 1) (b := mergeL P bm bp)
    (c := fun x t => min (mergeL P cm cp x t + ε * lam) 1) (w := scaleFun τ lam w)
    hε one_pos le_rfl hMnn one_pos hτS hgeom.interface_continuous hx0d hK'
    hgeom.interface_inside hbL hbR (continuousOn_scaleFun hcls.continuous)
    (parabolicC21On_scaleFun hopenL hcls.parabolic_m)
    (parabolicC21On_scaleFun hopenR hcls.parabolic_p)
    (futureTraces_scaleFun hcls.traces) hinitS hbdS
    (negativeJumpOn_scaleFun hjump hcls.traces) heqL heqR
  have h1 : 0 ≤ scaleFun τ lam w p.1 p.2 := by
    refine hmaster p ⟨hpf, ?_⟩
    show p.2 ≤ S
    rw [hSdef]; linarith
  have h2 : scaleFun τ lam w p.1 p.2 = dampFac τ lam p.2 * w p.1 p.2 := rfl
  rw [h2] at h1
  have h3 : dampFac τ lam p.2 * w p.1 p.2 < 0 :=
    mul_neg_of_pos_of_neg (dampFac_pos _ _ _) hpneg
  linarith

end Rev126ReviewPlanD4
