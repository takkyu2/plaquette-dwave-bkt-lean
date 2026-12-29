module

public import Plaquette.CellJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! Sum over independent choices of local factors belonging to mutually commuting algebras. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

def interchange (i : I) : J × (I → J) ≃ J × (I → J) :=
  let F (p : J × (I → J)) := (p.2 i, Function.update p.2 i p.1)
  have h : Function.Involutive F := by
    intro p
    simp [F,Function.update_idem]
  ⟨F,F,h,h⟩

omit [Fintype κ] [DecidableEq κ] [Nonempty J] in
theorem update_total (f : (I → J) → Sq κ) (i : I) :
    (Fintype.card J:ℝ) • ∑ x, f x = ∑ x : I → J, ∑ a, f (Function.update x i a) := by
  have h := Equiv.sum_comp (interchange (J := J) i) (fun p => f p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm] at h
  dsimp only at h
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ] at h
  exact h.symm

theorem pack_choices (f : I → J → Sq κ)
    (h : ∀ ⦃i j⦄, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    ∑ x : I → J, pack univ (fun i => f i (x i)) =
      pack univ (fun i => ∑ a, f i a) := by
  let n : ℝ := Fintype.card J
  have hn : n ≠ 0 := by unfold n; positivity
  let q (D : Finset I) (x : I → J) (i : I) :=
    if i ∈ D then n⁻¹ • ∑ a, f i a else f i (x i)
  have sep (D : Finset I) (x : I → J) : Separate univ (q D x) := by
    intro i _ j _ e
    change Commute (q D x i) (q D x j)
    by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp only [q,hi,hj,ite_true,ite_false]
    · exact ((Commute.sum_left _ _ _ fun a _ =>
        Commute.sum_right _ _ _ fun b _ => h e a b).smul_left _).smul_right _
    · exact (Commute.sum_left _ _ _ fun a _ => h e a _).smul_left _
    · exact (Commute.sum_right _ _ _ fun b _ => h e _ b).smul_right _
    · exact h e _ _
  have eq (D : Finset I) : ∑ x, pack univ (q ∅ x) = ∑ x, pack univ (q D x) := by
    induction D using Finset.induction_on with
    | empty => rfl
    | @insert i D hi ih =>
      rw [ih]
      have e := update_total (fun x => pack univ (q D x)) i
      rw [← inv_smul_smul₀ hn (∑ x, pack univ (q D x)),e,Finset.smul_sum]
      apply sum_congr rfl
      intro x _
      have a (b : J) : pack univ (q D (Function.update x i b)) =
          f i b * pack (univ.erase i) (q (insert i D) x) := by
        rw [(sep ..).left (mem_univ i)]
        have he : q D (Function.update x i b) i = f i b := by simp [q,hi]
        rw [he]
        exact congrArg _ (pack_congr fun j hj => by simp [q,(mem_erase.mp hj).1])
      simp only [a,← Finset.sum_mul,(sep (insert i D) x).left (mem_univ i)]
      rw [show q (insert i D) x i = n⁻¹ • ∑ a, f i a by simp [q],Matrix.smul_mul]
  have t := eq univ
  have hs : Separate univ (fun i => ∑ a, f i a) := fun _ _ _ _ e =>
    Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => h e a b
  simp only [q,notMem_empty,ite_false,mem_univ,ite_true,pack_scale (fun _ => n⁻¹) hs,
    prod_const,card_univ,sum_const,Fintype.card_fun,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    Nat.cast_pow,inv_pow] at t
  rw [show (Fintype.card J : ℝ) = n by rfl,mul_inv_cancel₀ (pow_ne_zero _ hn),one_smul] at t
  exact t

end Stellar
end Plaquette
