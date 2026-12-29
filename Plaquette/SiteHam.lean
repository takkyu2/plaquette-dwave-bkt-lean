module

public import Plaquette.EmbeddedH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Exact decomposition of the electronic Hamiltonian into a sum
of oriented one-square terms and the two kinds of weak bonds. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


def native (v : Piece n d M) :=
  (sheet v).atSite (localH 2 tuned 1)

def internal (M : ℕ) (x : Grid n d) (k : Pair M) :=
  -(paint x • ∑ i : Orb, corrHop (x,k.val.1,i) (x,k.val.2,i))

def external (M : ℕ) (a : Fin n) (x : Grid n d) (j : Fin M) :=
  -(direction a x • ∑ i : Orb, corrHop (x,j,i) (step a x,j,i))

theorem expand_native (x : Grid n d) (j : Fin M) :
    native (x,j) =
    -((∑ i, hub (x,j,slot i false) (x,j,slot i true)) +
      ∑ b : Fin 4 ⊕ Fin 2, ∑ σ, (paint x * Sum.elim (fun _ => 1) (fun _ => tuned) b) •
        corrHop (x,j,slot (ends b).1 σ) (x,j,slot (ends b).2 σ)) := by
  rw [native,sheet,square_formula,negative_eq]
  rfl

theorem amplitude_eq (g : ℝ) (j : Fin M) (b : Fin 4 ⊕ Fin 2) (σ : Bool) :
    (squares M tuned g).amplitude (.inl (j,b,σ)) =
    Sum.elim (fun _ => 1) (fun _ => tuned) b := by cases b <;> rfl

theorem home_eq (g : ℝ) (x : Grid n d) :
    -home (squares M tuned g) x = (∑ j : Fin M, native (x,j)) + g • ∑ k, internal M x k := by
  simp only [home,Fintype.sum_prod_type,Fintype.sum_sum_type,expand_native,Sum.elim_inl,Sum.elim_inr,
    squares,internal,neg_add,sum_neg_distrib,sum_add_distrib,smul_neg,smul_sum,smul_smul,
    mul_comm (paint x) g]
  abel

theorem near_eq (g : ℝ) (a : Fin n) (x : Grid n d) :
    -near (Tile M) g a x = g • ∑ j, external M a x j := by
  simp only [near,Fintype.sum_prod_type,external,sum_neg_distrib,smul_neg,smul_sum,smul_smul]
  have ht (j : Fin M) (i : Orb) : corrHop (step a x,j,i) (x,j,i) =
      corrHop (x,j,i) (step a x,j,i) := add_comm _ _
  simp only [ht]

variable (hd : 0 < d) (hn : M + 2*n ≤ 70)

theorem strut_T (e : Strut n d M) :
    (network hd hn).T e = -(mark e • ∑ i : Orb, corrHop (modesOf (start e) i) (modesOf (finish e) i)) := by
  change mark e • beam (sheet (start e)) (sheet (finish e)) (negative (start e).1) (negative (finish e).1) = _
  rw [sheet,sheet,beam_install _ _ _ _ (fun i => separate_squares (strut_ne e) i i),smul_neg]
  rfl

theorem hopping_eq :
    (network hd hn).hopping = (∑ x, ∑ k, internal M x k) + ∑ a, ∑ x, ∑ j, external M a x j := by
  rw [Net.hopping,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,strut_T]
  rfl

theorem each_eq (v : Piece n d M) :
    ((network hd hn).site v).H = native v - bottom center.X center.Y • 1 := by
  change (sheet v).atSite exactH = _
  rw [exactH,base,shifted,center_mu,add_zero,map_sub,map_smul,map_one]
  rfl

def displacement (n d M : ℕ) := -((Fintype.card (Piece n d M) : ℝ) * bottom center.X center.Y)

theorem initial_eq :
    (network hd hn).initial = (∑ x, ∑ j, native (x,j)) + displacement n d M • 1 := by
  rw [Net.initial]
  simp only [each_eq,sum_sub_distrib,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,displacement,neg_smul,sub_eq_add_neg,Fintype.sum_prod_type]

theorem network_ham (g : ℝ) :
    (network hd hn).ham g = plain (squares M tuned g) g n d + displacement n d M • 1 := by
  rw [Net.ham,initial_eq,hopping_eq,plain,neg_add,← sum_neg_distrib,← sum_neg_distrib]
  simp only [home_eq,← sum_neg_distrib,near_eq,sum_add_distrib,← smul_sum,smul_add]
  abel

end Crystal
end Plaquette
