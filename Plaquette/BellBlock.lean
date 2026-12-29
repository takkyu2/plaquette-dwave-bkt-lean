module

public import Plaquette.SumArray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The finite width correction in a sector is precisely an ordinary convolution at every bond. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

open Filter Topology
variable {u : ℕ → ℝ} {e : ℕ → ℕ} {w : Winding}

def crop (a : ℝ) (i : ℕ) (z : ℝ) := Theta.con (Theta.size i) (Theta.lift (Theta.coeff a i z))
  (PairLimit.single ((Theta.root a z)^2))

theorem cost_sector (j b v : Current n) :
    Height.cost (realJ j - (realJ b + realJ v)) =
    ∑ e, (((j e - b e - v e : ℤ) : ℝ))^2 := by
  rw [Height.cost,edge,Fintype.sum_prod_type,sum_comm]
  simp only [dotProduct,realJ,Pi.sub_apply,Pi.add_apply,Int.cast_sub,← sq,sub_add_eq_sub_sub]

theorem sector_product (K : ℝ) (j b v : Current n) :
    sectorPrice K (realJ b + realJ v) j =
    ((∏ e, PairLimit.single K (j e - b e - v e):ℝ) : ℂ) := by
  simp only [sectorPrice,realWeight,cost_sector,← Complex.ofReal_exp,PairLimit.single,
    ← Real.exp_sum,← Finset.sum_neg_distrib,Finset.sum_div]

theorem crop_eq (j b : Current n) :
    (∏ e, crop a i z (j e - b e) : ℝ) =
    ∑ v ∈ grid (Bond n) (Theta.size i), width a i z v *
      (∏ e, PairLimit.single ((Theta.root a z)^2) (j e - b e - v e)) := by
  unfold crop Theta.con
  rw [prod_univ_sum (fun _ : Bond n => Theta.band (Theta.size i))
    (fun e t => Theta.lift (Theta.coeff a i z) t * PairLimit.single ((Theta.root a z)^2)
      (j e-b e-t))]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

theorem pile_eq (ha : Big a) (hz : z ∈ Theta.interval a) (b : Current n) (x y : Site n)
    (w : Winding) (i : ℕ) :
    pile a i z x y w (realJ b) =
    (block x y w (fun e m => crop a i z (m - b e)) : ℂ) := by
  have hs := sq_pos_of_pos (ha.pos.trans_le (Theta.Width.root_mem ha hz).1)
  rw [pile,block,Complex.ofReal_tsum]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun v _ =>
    (sector_summable hs x y w (realJ b+realJ v)).mul_left (width a i z v:ℂ))]
  refine tsum_congr fun j => ?_
  rw [crop_eq]
  simp only [sector_product,Complex.ofReal_sum,Complex.ofReal_mul]

end Circuit

end Seed
end Plaquette
