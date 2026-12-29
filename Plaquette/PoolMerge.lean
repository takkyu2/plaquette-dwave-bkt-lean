module

public import Plaquette.PoolSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reserve most of the local budget for arbitrary real-current corrections, independent of the two truncations. -/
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

theorem modes_cost (ha : Big a) (hs : a ≤ s) (z : ℝ) (x : Site n) (i : ℕ) :
    ∑ k ∈ (Theta.band i).erase 0, (modes n i).rated a s z (x,k) ≤ a^(-1:ℤ) := by
  have hh := (((ha.power 1720).pow 2).mul ((ha.power 260).mul ha.real_exp))
  refine le_trans ?_ ((hh.mul (ha.power (-3999))).le (by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mode_sum ha hs i) hh.pos)
  rw [mul_sum]
  have ht : tiles 0 ({x} : Label n) = 1 :=
    le_antisymm ((tiles_card 0 _).trans (card_singleton _).le) (tiles_one _ (singleton_nonempty _))
  exact sum_congr rfl (fun k _ => by simp [rated,modes,price,raisePrice,full,ht,note_fee,
    boost,Choices.weight]) |>.le

theorem modes_safe (ha : Big a) (hs : a ≤ s) (z : ℝ) (n i : ℕ) :
    (modes n i).Safe a s z spare := by
  refine ⟨⟨fun _ _ => one_label ..,fun _ _ => note_local ..,?_⟩,modes_exclusive,
    fun _ _ => by exact Nat.le_succ _,?_⟩
  · intro u _ v _ h
    exact Or.inl (congrArg (fun x => ({x}:Label n)) (show u.1 = v.1 from h))
  refine address ha rfl (fun x => square x 2)
    (fun o => (square_count _).trans (by norm_num)) ?_ (fun x => modes_cost ha hs z x i)
  rintro o x k ⟨y,hy,ho⟩
  rw [show y = x from mem_singleton.mp hy,reverse_dist] at ho
  exact mem_square.mpr (ho.trans (by norm_num [spanR]))

abbrev Combo (n : ℕ) (α : Type) := (Bond n × ℤ) ⊕ (Site n × ℤ) ⊕ α

def fullSet (a : ℝ) (i j : ℕ) (F : Pool n α) : Pool n (Combo n α) :=
  (bonds n a i).join ((modes n j).join F)

theorem full_safe (ha : Big a) (hx : z ∈ Theta.interval a) (hf : F.Safe a (Theta.root a z) z spare)
    (hp : F.Plain) (i j : ℕ) : (fullSet a i j F).Safe a (Theta.root a z) z
      (spare+(spare+spare)) :=
  (bonds_safe ha hx n i).join
    ((modes_safe ha (Theta.Width.root_mem ha hx).1 z n j).join hf (.inr hp)) (.inl bonds_plain)

theorem full_smooth (ha : Big a) (hf : F.Smooth (Theta.interval a)) (i j : ℕ) :
    (fullSet a i j F).Smooth (Theta.interval a) :=
  (bonds_smooth ha).join ((modes_smooth _).join hf)

end Pool

end Seed
end Plaquette
