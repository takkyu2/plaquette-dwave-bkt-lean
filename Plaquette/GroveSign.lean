module

public import Plaquette.SeamCost
public import Plaquette.Transport
public import Plaquette.SwapTags
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Injectively relabel arbitrary odd insertions, keeping the fermionic sign. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    {o : I → ℕ} {p : J → ℕ}

variable (e : I ↪ J)

omit [DecidableEq I] [DecidableEq J] in
theorem map_sign (p : J → ℕ) (s : Fock I) (i : I) :
    signAt p (e i) (s.map e) = signAt (p ∘ e) i s := by
  rw [Wedge.sign_eq,Wedge.sign_eq,prod_map]
  rfl

omit [DecidableEq J] in
theorem erase_sign (ho : Function.Injective o) (hp : Function.Injective p)
    {s : Fock I} {i : I} (hi : i ∈ s) :
    signAt p (e i) (s.map e) * Wedge.sign o (p ∘ e) (s.erase i) =
      Wedge.sign o (p ∘ e) s * signAt o i s := by
  have he := Wedge.insertion ho (hp.comp e.injective) (notMem_erase i s)
  rw [insert_erase hi] at he
  have hh (q : I → ℕ) : signAt q i s = signAt q i (s.erase i) := by
    have hx := sign_insert q i (notMem_erase i s)
    rwa [insert_erase hi,ite_eq_right (lt_irrefl _),one_mul] at hx
  rw [map_sign,hh,← he,hh o]
  rw [show ∀ a b c : ℝ, a*b*c*b = a*(b*b)*c by intros; ring,Wedge.sq,mul_one]

theorem erase_map (s : Fock I) (i : I) : (s.map e).erase (e i) = (s.erase i).map e := by
  ext y
  simp only [mem_erase,Finset.mem_map]
  constructor
  · rintro ⟨hn,x,hx,rfl⟩
    exact ⟨x,⟨by rintro rfl; contradiction,hx⟩,rfl⟩
  rintro ⟨x,⟨hn,hx⟩,rfl⟩
  exact ⟨e.injective.ne hn,x,hx,rfl⟩

end Grove
end Surface
end Plaquette
