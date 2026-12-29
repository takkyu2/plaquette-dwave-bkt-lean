module

public import Plaquette.PoolCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform local bound on all distinguished Gaussian shifts, with their signed first variation kept intact. -/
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

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

open Theta.Width

def bonds (n : ℕ) (a : ℝ) (i : ℕ) : Pool n (Bond n × ℤ) where
  gate := owner _
  list := univ ×ˢ Theta.band (Theta.size i)
  label u := seats u.1
  value u := digit u.1 u.2
  degree _ := 1
  wt x u := Theta.coeff a i x u.2

theorem bonds_plain : (bonds n a i).Plain := fun _ _ => rfl

theorem bonds_smooth (ha : Big a) : (bonds n a i).Smooth (Theta.interval a) :=
  fun u _ => Complex.continuous_ofReal.comp_continuousOn (coeff_cont ha i u.2)

theorem bonds_cost (ha : Big a) (hx : z ∈ Theta.interval a) (u : Bond n) (i : ℕ) :
    ∑ m ∈ Theta.band (Theta.size i), (bonds n a i).rated a (Theta.root a z) z (u,m) ≤
       a^(-1:ℤ) := by
  have hh := ((ha.power 1720).mul ((ha.power 260).mul ha.real_exp)).mul (ha.power (-1990))
  refine le_trans ?_ (hh.le (show (1720:ℤ)+(260+1)+(-1990) ≤ -1 by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope ha hx i)
    ((ha.power 1720).mul ((ha.power 260).mul ha.real_exp)).pos)
  rw [Theta.price,mul_sum]
  refine sum_le_sum fun m _ => ?_
  simp only [rated,raisePrice,bonds,price,pow_one,full,seats_tiles,Nat.cast_one,
    Complex.norm_real,Real.norm_eq_abs,digit_weight,boost,Choices.weight]
  apply mul_le_mul_of_nonneg_left _ ((ha.power 1720).mul ((ha.power 260).mul ha.real_exp)).pos
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Theta.toll,Real.exp_le_exp,mul_comm _ |(m:ℝ)|]
  exact mul_le_mul_of_nonneg_left (Theta.Width.bill ha hx) (abs_nonneg _)

theorem bonds_safe (ha : Big a) (hx : z ∈ Theta.interval a) (n i : ℕ) :
    (bonds n a i).Safe a (Theta.root a z) z spare := by
  refine ⟨⟨fun _ _ => seats_label _,fun _ _ => digit_local ..,?_⟩,
    fun _ _ _ _ _ h => False.elim (h rfl),fun _ _ => le_rfl,?_⟩
  · intro u _ v _ h
    exact Or.inl (congrArg seats (show u.1 = v.1 from h))
  refine address ha rfl (fun x => square x 2 ×ˢ univ) bond_count ?_
    (fun u => bonds_cost ha hx u i)
  rintro o u m ⟨x,hx,ho⟩
  refine mem_product.mpr ⟨mem_square.mpr ?_,mem_univ _⟩
  rw [reverse_dist]
  exact (chain_dist o x u.1).trans (Nat.add_le_add ho (seats_close hx (head_seat u)))

end Pool

end Seed
end Plaquette
