module

public import Plaquette.LoamGauge
public import Plaquette.LoamTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Cost of a pair of nearby scalar weights in one finite expansion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


structure Dual (ε : ℝ) (x y : ℂ) (M : ℝ) : Prop where
  left : ‖x‖ ≤ M
  right : ‖y‖ ≤ M
  gap : ‖x-y‖ ≤ ε*M

namespace Dual
variable {a b c d : ℂ} {α : Type}

theorem nonneg (u : Dual ε a b M) : 0 ≤ M := (norm_nonneg _).trans u.left

theorem same (he : 0 ≤ ε) (h : ‖a‖ ≤ M) : Dual ε a a M :=
  ⟨h,h,by rw [sub_self,norm_zero]; exact mul_nonneg he ((norm_nonneg _).trans h)⟩

theorem mono (u : Dual ε a b M) (he : 0 ≤ ε) (hl : M ≤ N) : Dual ε a b N :=
  ⟨u.left.trans hl,u.right.trans hl,u.gap.trans (mul_le_mul_of_nonneg_left hl he)⟩

theorem add (u : Dual ε a b M) (v : Dual ε c d N) : Dual ε (a+c) (b+d) (M+N) := by
  refine ⟨(norm_add_le ..).trans (add_le_add u.left v.left),
    (norm_add_le ..).trans (add_le_add u.right v.right),?_⟩
  rw [add_sub_add_comm,mul_add]
  exact (norm_add_le ..).trans (add_le_add u.gap v.gap)

theorem mul (u : Dual ε a b M) (v : Dual ε c d N) : Dual ε (a*c) (b*d) (2*M*N) := by
  have ha : M*N ≤ 2*M*N := by linarith only [mul_nonneg u.nonneg v.nonneg]
  constructor
  · rw [norm_mul]
    exact (mul_le_mul u.left v.left (norm_nonneg _) u.nonneg).trans ha
  · rw [norm_mul]
    exact (mul_le_mul u.right v.right (norm_nonneg _) u.nonneg).trans ha
  rw [show a*c-b*d = (a-b)*c + b*(c-d) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul u.gap v.left (norm_nonneg _)
    ((norm_nonneg _).trans u.gap)) (mul_le_mul u.right v.gap (norm_nonneg _) u.nonneg)).trans_eq ?_
  ring

theorem sum {x y : α → ℂ} {A : Finset α} (f : ∀ i ∈ A, Dual ε (x i) (y i) M) :
    Dual ε (∑ i ∈ A, x i) (∑ i ∈ A, y i) (A.card*M) := by
  classical
  induction A using Finset.induction_on with
  | empty => constructor <;> simp
  | @insert i A hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm (_*M)]
    exact (f i (mem_insert_self ..)).add (ih (fun j hj => f j (mem_insert_of_mem hj)))

theorem prod {x y : α → ℂ} {A : Finset α} (he : 0 ≤ ε)
    (f : ∀ i ∈ A, Dual ε (x i) (y i) M) :
    Dual ε (∏ i ∈ A, x i) (∏ i ∈ A, y i) ((2*M)^A.card) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,card_empty,pow_zero]; exact same he (norm_one.le)
  | @insert i A hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (f i (mem_insert_self ..)).mul (ih (fun j hj => f j (mem_insert_of_mem hj)))

end Dual

end Loam
end Coarse
end Plaquette
