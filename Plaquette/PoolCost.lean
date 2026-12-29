module

public import Plaquette.PoolAdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sum the elementary frequencies at one address before counting all addresses that meet the testing square. -/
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

def spare := (1:ℝ)/10^11

theorem positive (ha : Big a) (F : Pool n α) (s z : ℝ) (i : α) :
    0 ≤ F.rated a s z i := by
  have := ha.pos
  unfold rated raisePrice boost full Choices.weight
  exact mul_nonneg (by positivity) (price_nonneg ..)

theorem address [Fintype α] (ha : Big a) {F : Pool n (α × ℤ)}
    (hU : F.list = univ ×ˢ U) (box : Site n → Finset α)
    (hB : ∀ x, ((box x).card:ℝ) ≤ 50)
    (he : ∀ o i m, Near (F.label (i,m)) (spanR 0) o → i ∈ box o)
    (hb : ∀ i, ∑ m ∈ U, F.rated a s z (i,m) ≤ a^(-1:ℤ)) :
    LocalSum 0 F.list F.label (F.rated a s z) spare := by
  refine ⟨by unfold spare;positivity,fun i _ => positive ha _ _ _ i,fun o => ?_⟩
  have hu : around F.list F.label (spanR 0) o ⊆ box o ×ˢ U := by
    rintro ⟨i,m⟩ hi
    obtain ⟨hi,hh⟩ := mem_around.mp hi
    rw [hU] at hi
    exact mem_product.mpr ⟨he o i m hh,(mem_product.mp hi).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => positive ha _ _ _ i)).trans ?_
  rw [sum_product]
  refine (sum_le_sum fun i _ => hb i).trans ?_
  rw [sum_const,nsmul_eq_mul,_root_.zpow_neg_one,← div_eq_mul_inv,div_le_iff₀ ha.pos,spare]
  linarith only [ha.base,hB o]

theorem square_count (o : Site n) : ((square o 2).card:ℝ) ≤ 25 :=
  (square_upper o 2).trans (by norm_num)

theorem bond_count (o : Site n) :
    (((square o 2 ×ˢ (univ:Finset Bool)).card):ℝ) ≤ 50 := by
  rw [card_product,Nat.cast_mul,card_univ,Fintype.card_bool]
  norm_num
  linarith [square_count o]

end Pool

end Seed
end Plaquette
