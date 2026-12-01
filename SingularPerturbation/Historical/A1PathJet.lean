import SingularPerturbation.FirstOrder.R68Sign

open Set Filter
open Diplom
open scoped Topology
open DiplomPhysical.Pullback.FirstJet
open DiplomPhysical.Pullback.FirstLayerSource
open DiplomPhysical.Pullback.LayerSourceJet
open DiplomPhysical.Pullback.LayerSourceCurve
namespace DiplomPhysical.Pullback.A1PathJet
variable {φ : ℝ → ℝ → ℝ} {ubar : ℕ → ℝ → ℝ → ℝ} {Q : ℕ → ℝ → ℝ → ℝ}
  {x0 : ℝ → ℝ} {ξ t : ℝ}
theorem k1V1_eq_frozen_add (φ : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (Q : ℕ → ℝ → ℝ → ℝ) (x0 : ℝ → ℝ) (ξ t : ℝ) :
    k1V1 φ ubar Q x0 ξ t = k1V1reg φ ubar x0 ξ t + Q 1 ξ t := rfl
theorem frozen_path_jet (φ : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) :
    k1V1reg φ ubar x0 ξ t = ξ * k1Phix φ x0 t + ubar 1 (x0 t) t := rfl
theorem actual_jet (φ : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ)
    (hphi : ∀ x t, ubar 0 x t = φ x t)
    (hd : ∀ k y, DifferentiableAt ℝ (fun z => ubar k z t) y)
    (hdQ : ∀ k y, DifferentiableAt ℝ (fun z => Q k z t) y) :
    HasDerivAt (fun s => UintFun ubar Q 1 x0 ξ t s) (k1V1 φ ubar Q x0 ξ t) 0 :=
  HasDerivAt_UintFun_zero ubar Q 1 x0 φ ξ t le_rfl hphi hd hdQ
theorem jet_gap (φ : ℝ → ℝ → ℝ) (ubar : ℕ → ℝ → ℝ → ℝ) (Q : ℕ → ℝ → ℝ → ℝ)
    (x0 : ℝ → ℝ) (ξ t : ℝ) :
    k1V1 φ ubar Q x0 ξ t - k1V1reg φ ubar x0 ξ t = Q 1 ξ t := by
  rw [k1V1_eq_frozen_add]; ring
theorem frozen_path_hasDerivAt (g : ℝ → ℝ) {x : ℝ} {g' : ℝ} (hg : HasDerivAt g g' x)
    (q v ξ : ℝ) :
    HasDerivAt (fun z : ℝ => g (x + z * ξ) + q + z * v) (ξ * g' + v) 0 := by
  have hin : HasDerivAt (fun z : ℝ => x + z * ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ξ).const_add x
  have hshift : HasDerivAt (fun w : ℝ => g w) g' (x + 0 * ξ) := by simpa using hg
  have h1 : HasDerivAt (fun z : ℝ => g (x + z * ξ)) (g' * ξ) 0 := by
    simpa [Function.comp_def] using hshift.comp 0 hin
  have h2 : HasDerivAt (fun z : ℝ => g (x + z * ξ) + q) (g' * ξ) 0 := h1.add_const q
  have hlin : HasDerivAt (fun z : ℝ => z * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v)
  have h3 : HasDerivAt (fun z : ℝ => g (x + z * ξ) + q + z * v) (g' * ξ + v) 0 :=
    h2.add hlin
  simpa [add_comm, mul_comm] using h3
theorem splitSource_corr_diff (ξ sl c₁ c₂ speed au ax ae amp dA dF : ℝ) :
    splitSource ξ sl c₁ speed au ax ae amp dA dF
      - splitSource ξ sl c₂ speed au ax ae amp dA dF = au * (c₁ - c₂) * amp := by
  unfold splitSource; ring
theorem sideSource_v_diff (A f : Coeff) (S Y : Set ℝ) (E e x t ξ speed q Φ v v' : ℝ) :
    sideSource A f S Y E e x t ξ v speed q Φ
      - sideSource A f S Y E e x t ξ v' speed q Φ
      = derivWithin (fun z => A z x t 0) Y (e + q) * (v - v') * Φ := by
  unfold sideSource
  exact splitSource_corr_diff ξ (slope A f e x t) v v' speed _ _ _ Φ _ _
end DiplomPhysical.Pullback.A1PathJet
