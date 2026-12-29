module

public import Plaquette.FrostUniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Spatial gradient cost of one block at the microscopic boundary metric. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem probe_sq (l : Levels) (δ : ℝ) (p : Panel K m) (b : Bool) :
    |probe l δ K m b p|^2 = (Bins.slope l δ p.2/K)^2 := by
  rw [sq_abs]
  cases b <;> cases h : p.2.1 <;> simp [probe,Bins.slope,h,sign,Mol.polarity,div_pow]

theorem price_eq (S : Solid n) (hk : 0 < K) (m : ℕ) (δ g : ℝ) :
    Canopy.price (Rose.tint (probe S.l δ K m)) (Optic.metric δ S.ξ S.ζ g) =
      4*toll S.l m K δ S.ξ S.ζ g := by
  have he := pencil_cost S.l hk m δ S.ξ S.ζ g (fun _ : Unit => (1:ℝ))
  rw [Fintype.sum_prod_type] at he
  simp only [pencil,one_mul,one_pow,Fintype.sum_unique,mul_one] at he
  rw [← he,Canopy.price,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    simp only [Rose.tint,Rose.dye_norm,probe_sq,sum_const,card_univ,
      Canopy.Part,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    ring

theorem price_bound (S : Solid n) (hm : Mesh m δ) (hk : 0 < K) (hg : 0 < g) :
    Canopy.price (Rose.tint (probe S.l δ K m)) (Optic.metric δ S.ξ S.ζ g) *
      (K*Optic.unit m δ*g^2) ≤ 1/5000 := by
  rw [price_eq _ hk]
  have hn : 0 ≤ toll S.l m K δ S.ξ S.ζ g := by unfold toll; positivity
  have h := toll_price S.l hm hk hg S.complement S.off
  have hj : 66 ≤ (rates S.l).J := by linarith only [(rates S.l).scale.1]
  have ht := hm.upos
  have hq := mul_le_mul_of_nonneg_right hj
    (show 0 ≤ K*Optic.unit m δ*g^2*toll S.l m K δ S.ξ S.ζ g by positivity)
  linarith only [h,hq]

theorem block (S : Solid n) (hm : Mesh m δ) {w : ℝ}
    (h : Tide.Budget n d (Optic.unit m δ) g β R K w) (hg : 0 < g) :
    Tide.BlockPrice (Tide.attenuate (probe S.l δ K m)) (rent S.l m δ)
      (Optic.metric δ S.ξ S.ζ g) (1/100) 1 w n d :=
  h.block (price_bound S hm h.pos hg) (rent_nn ..) fun b => (budget_eq _ hm h.pos b).le

end Mol.Dimer.Fold.Frost
end Plaquette
