module

public import Plaquette.GroveSign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pair labels keep their internal order. Permuting whole pairs gives an even permutation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J : Type} {o p : I → ℕ}

def both (s : Fock I) : Fock (I × Bool) := s ×ˢ univ

def rank (o : I → ℕ) (i : I × Bool) := 2*o i.1 + i.2.toNat

theorem rank_inj (ho : Function.Injective o) : Function.Injective (rank o) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [rank] at h ⊢ <;> first | omega | exact ho (by omega)

theorem card_both (s : Fock I) : (both s).card = 2*s.card := by simp [both,mul_comm]

theorem pack_prod {R : Type} [CommMonoid R] (s : Fock I) (f : I × Bool → R) :
    ∏ x ∈ both s, f x = ∏ i ∈ s, f (i,false) * f (i,true) := by
  rw [both,Finset.prod_product]
  exact prod_congr rfl fun i _ => by simp [mul_comm]

theorem both_sign (ho : Function.Injective o) (hp : Function.Injective p) (s : Fock I) :
    Wedge.sign (rank o) (rank p) (both s) = 1 := by
  simp only [Wedge.sign,pack_prod,← prod_mul_distrib]
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
  by_cases he : i = j
  · subst j
    simp [Wedge.inversion,rank]
  have hi := ho.ne he
  have hj := hp.ne he
  have hr (q : I → ℕ) (x y : I) (he : q x ≠ q y) (b c : Bool) :
      rank q (x,b) < rank q (y,c) ↔ q x < q y := by
    cases b <;> cases c <;> simp only [rank,Bool.toNat_true,Bool.toNat_false] <;> omega
  simp only [Wedge.inversion,hr o i j hi,hr p j i hj.symm]
  split <;> norm_num

def pairEmb (e : I ↪ J) : I × Bool ↪ J × Bool :=
  e.prodMap (Function.Embedding.refl Bool)

theorem both_map (e : I ↪ J) (s : Fock I) :
    (both s).map (pairEmb e) = both (s.map e) := by
  ext ⟨x,b⟩
  simp [both,pairEmb,Finset.mem_map]

end Grove
end Surface
end Plaquette
