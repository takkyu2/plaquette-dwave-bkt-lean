module

public import Plaquette.Signed
public import Plaquette.CAR
import Mathlib.Tactic.Ring

/-! Changing the order on the one-electron modes. The sign of an
occupation state counts inversions restricted to its occupied subset. -/
@[expose] public section
noncomputable section
open Matrix Finset

namespace Plaquette
namespace Wedge
variable {ι κ : Type}

def flip (a b : ℕ) : ℝ := if a < b then -1 else 1

theorem sign_eq (o : ι → ℕ) (i : ι) (s : Fock ι) :
    signAt o i s = ∏ j ∈ s, flip (o j) (o i) := by
  rw [signAt,← Finset.prod_const,Finset.prod_filter]
  rfl

def inversion (o p : ι → ℕ) (i j : ι) : ℝ :=
  if o i < o j ∧ p j < p i then -1 else 1

def sign (o p : ι → ℕ) (s : Fock ι) := ∏ i ∈ s, ∏ j ∈ s, inversion o p i j

theorem sq (o p : ι → ℕ) (s : Fock ι) : sign o p s * sign o p s = 1 := by
  rw [sign,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ => by unfold inversion; split <;> norm_num

theorem split {o p : ι → ℕ} (ho : Function.Injective o) (hp : Function.Injective p)
    {i j : ι} (h : i ≠ j) :
    inversion o p i j * inversion o p j i * flip (o j) (o i) = flip (p j) (p i) := by
  have h₁ := ho.ne h
  have h₂ := hp.ne h
  unfold inversion flip
  split_ifs <;> first | omega | norm_num

theorem insertion [DecidableEq ι] {o p : ι → ℕ}
    (ho : Function.Injective o) (hp : Function.Injective p)
    {s : Fock ι} {i : ι} (hi : i ∉ s) :
    sign o p (insert i s) * sign o p s * signAt o i s = signAt p i s := by
  have h : sign o p (insert i s) =
      ((∏ j ∈ s, inversion o p i j) * ∏ j ∈ s, inversion o p j i) * sign o p s := by
    rw [sign,prod_insert hi,prod_insert hi]
    have he : inversion o p i i = 1 := by simp [inversion]
    simp only [he,one_mul,prod_insert hi,prod_mul_distrib,sign,mul_assoc]
  rw [h,mul_assoc _ (sign o p s) (sign o p s),sq,mul_one,sign_eq,sign_eq,← prod_mul_distrib,
    ← prod_mul_distrib]
  exact prod_congr rfl fun j hj => split ho hp (by intro e; exact hi (e.symm ▸ hj))

def change (e : ι ≃ κ) (o : ι → ℕ) (p : κ → ℕ) : Signed (Fock ι) (Fock κ) :=
  ⟨e.finsetCongr,sign o (p ∘ e),sq _ _⟩

theorem sign_map (e : ι ≃ κ) (p : κ → ℕ) (i : ι) (s : Fock ι) :
    signAt p (e i) (e.finsetCongr s) = signAt (p ∘ e) i s := by
  rw [sign_eq,sign_eq,Equiv.finsetCongr_apply,prod_map]
  rfl

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem up (e : ι ≃ κ) {o : ι → ℕ} {p : κ → ℕ}
    (ho : Function.Injective o) (hp : Function.Injective p) (i : ι) :
    (change e o p).push (create o i) = create p (e i) := by
  apply (change e o p).ext
  intro s t
  change (change e o p).conjugate (create o i) _ _ = _
  rw [Signed.entry]
  have ei : e.finsetCongr (insert i t) = insert (e i) (e.finsetCongr t) :=
    Finset.map_insert e.toEmbedding i t
  have em : e i ∈ e.finsetCongr t ↔ i ∈ t := by
    rw [Equiv.finsetCongr_apply,mem_map]
    simp
  simp only [change,create,Matrix.of_apply,em,← ei,e.finsetCongr.injective.eq_iff]
  split
  · next h =>
    obtain ⟨hi,rfl⟩ := h
    rw [sign_map,insertion ho (hp.comp e.injective) hi]
  · exact mul_zero _

end Wedge
end Plaquette
