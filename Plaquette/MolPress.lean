module

public import Plaquette.MolStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Control of one more insertion in the word for the two-orientation molecule. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} {κ : Type} [Fintype κ] [DecidableEq κ]
  {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}
  {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}
  {F G : Finset (Tag J)} {k : ℤ}

variable [Nonempty J]

theorem Range.trim (h : Range t q w r γ) (hx : ‖X‖ ≤ 1)
    (c : Bool) (A : Note) (d : Bool) (n : ℕ) :
    let f := measure J t q γ
    ∃ (e : Bool) (k : ℕ) (b : ℝ), k ≤ n+1 ∧ |b| ≤ 1 ∧
      A.charge + n * degree d = k * degree e ∧
      A.sample r γ*r^n = b*r^k ∧
      |f (X*key J d^n*group J c A.ink) - b*f (X*key J e^k)| ≤ 4*delay (pop J) := by
  dsimp only
  cases A with
  | unit =>
    refine ⟨d,n,1,by omega,by simp,by simp [Note.charge],rfl,?_⟩
    rw [Note.ink,group,mean_one,map_one,mul_one,one_mul,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (delay_nn J)
  | axis =>
    refine ⟨d,n,γ,by omega,h.inside.trans (by norm_num),by simp [Note.charge],rfl,?_⟩
    have hh := right_test (legal J t q γ) (X:=X*key J d^n)
      (by simpa using product_le hx (key_size J d n)) (h.axis J c)
    rw [mul_one] at hh
    exact hh.trans (by unfold delay;linarith [width_nn (pop J),one_div_pos.mpr (pop_pos J)])
  | climb a =>
    by_cases hd : d=a
    · subst d
      refine ⟨a,n+1,1,le_rfl,by simp,?_,?_,?_⟩
      · simp only [Note.charge,Nat.cast_add,Nat.cast_one];ring
      · rw [Note.sample,one_mul,pow_succ']
      rw [one_mul];exact h.next_key hx c a n
    have he : d=(!a) := by cases a <;> cases d <;> first | rfl | exact (hd rfl).elim
    subst d
    cases n with
    | zero =>
      refine ⟨a,1,1,le_rfl,by simp,by simp [Note.charge],by simp [Note.sample],?_⟩
      rw [pow_zero,one_mul]
      simpa only [pow_zero,Note.ink,Nat.zero_add] using h.next_key hx c a 0
    | succ n =>
      refine ⟨!a,n,r^2,by omega,?_,?_,?_,h.prev_key hx c a n⟩
      · rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [h.lt,h.radial]
      · simp only [Note.charge,degree_flip,Nat.cast_add,Nat.cast_one];ring
      rw [Note.sample,pow_succ];ring

end Twins
end Crown
end Plaquette
