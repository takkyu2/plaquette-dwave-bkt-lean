module

public import Plaquette.CrownReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A prescribed charge on reserved labels extends a time-ordered history. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

variable {F G : Finset (Tag J)} {k : ℤ} {i : Tag J}

variable {f : ℕ → Tag J} {m n : ℕ} {j : ℤ}

omit [Fintype J] in
theorem stash_next (f : ℕ → Tag J) (n : ℕ) : stash f (n+1) = insert (f n) (stash f n) := by
  rw [stash,range_add_one,image_insert];rfl

theorem Run.book (h : Run K r γ l s X F k a) (hn : n ≤ p)
    (hf : Fresh f p) (hd : Disjoint F (stash f p)) (d : Bool) :
    Run K r γ (l+n) s (X*stack (fun m => inkAt f m d) n) (F ∪ stash f n)
      (k+n*degree d) (a*r^n) := by
  induction n with
  | zero => simpa [stack,stash] using h
  | succ n ih =>
    have hx : f n ∉ F ∪ stash f n := by
      intro hmem
      rcases mem_union.mp hmem with hu|hu
      · exact disjoint_left.mp hd hu (stash_mem hn)
      exact hf.absent hn hu
    have hv := (ih (by omega)).mark hx (.climb d)
    rw [stack,← Matrix.mul_assoc,stash_next,union_insert,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,← add_assoc k,pow_succ,← mul_assoc]
    exact hv

theorem Run.ribbon (h : Run K r γ l s X F k a) (hj : j ∈ strings p)
    (hf : Fresh f p) (hd : Disjoint F (stash f p)) :
    Run K r γ (l+j.natAbs) s (X*Crown.ribbon (inkAt f) j) (F ∪ stash f j.natAbs)
      (k+j) (a*r^j.natAbs) := by
  have hh := h.book ((mem_strings _).mp hj) hf hd (upwards j)
  rw [upwards_signed] at hh
  exact hh

def bouquet (p : ℕ) (W : ℕ → Bool → Sq κ) (x : ℝ) :=
  ∑ j ∈ strings p, (x⁻¹^j.natAbs) • ribbon W j

theorem trace_bouquet (p : ℕ) (W : ℕ → Bool → Sq κ) (x : ℝ) (A : Sq κ) (z : ℝ) :
    (A * bouquet p W x).trace / z =
      ∑ j ∈ strings p, x⁻¹^j.natAbs * ((A * ribbon W j).trace / z) := by
  simp only [bouquet,Finset.mul_sum,trace_sum,Finset.sum_div,Matrix.mul_smul,trace_smul,
    smul_eq_mul,mul_div_assoc]

end Crown
end Plaquette
