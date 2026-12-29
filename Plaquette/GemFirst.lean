module

public import Plaquette.GemTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! All one-molecule means in the trial state and their exact factorization between different cells. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Gem
open Plaquette.Cellar (Corner pack Separate pack_commute trace_peel tracial)
open Crown
open scoped Kronecker
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [Fintype V]
    {L R : Rep κ} {l : Levels}

variable {M : V × Bool → Rep κ} {μ : Sq κ →ₗ[ℝ] ℝ}
def mean (a : Bool) (A : Sq Bool) := if a then cost 1 A else cost A 1

variable (h : Split M) (p : Prepared M l μ)
include h

omit [Fintype V] in
theorem gate_in (i : V × Bool) :
    Duo.oneP (M i) l * atCell M l i.1 = atCell M l i.1 := by
  rcases i with ⟨x,_|_⟩
  · exact left_held (inner h x) l
  exact right_held (inner h x) l

include p
omit [Fintype V] in
theorem remove_gate (i : V × Bool) (B : Sq κ) :
    μ (Duo.oneP (M i) l * B) = μ B := by
  have e := congrArg Matrix.transpose (gate_in (l := l) h i)
  have a : Projection (atCell M l i.1) := choice (inner h i.1) l
  rw [transpose_mul,a.symm.eq,((M i).proj (low_proj l)).symm.eq] at e
  rw [← p i.1 (Duo.oneP (M i) l * B),← Matrix.mul_assoc,e,p]

omit [Fintype V] in
theorem local_factor (x : V) (a : Bool) {B : Sq κ}
    (hb : Commute B (atCell M l x)) (A : Sq Bool) :
    μ ((place (M (x,a)) l).op A * B) = mean a A * μ B := by
  cases a
  · rw [mean,ite_eq_right (by decide),← factor h p x hb,
      (Duo.place_comm (inner h x) l _ _).eq,Duo.placed_one,Matrix.mul_assoc]
    exact (remove_gate h p (x,true) _).symm
  rw [mean,ite_eq_left rfl,← factor h p x hb,Duo.placed_one,Matrix.mul_assoc]
  exact (remove_gate h p (x,false) _).symm

omit [Fintype V] in
theorem inter (k : Law μ) {x y : V} (e : x ≠ y) (a b : Bool) (A B : Sq Bool) :
    μ ((place (M (x,a)) l).op A * (place (M (y,b)) l).op B) =
      mean a A * mean b B := by
  have hc : Commute ((place (M (y,b)) l).op B) (atCell M l x) :=
    beside h (Ne.symm e) b l _
  have hv := local_factor h p y b (Commute.one_left _) B
  rw [mul_one,k.one,mul_one] at hv
  rw [local_factor h p x a hc,hv]

omit [Fintype V] in
theorem no_excitation (i : V × Bool) :
    μ (1 - Duo.oneP (M i) l) = 0 := by
  have hv := remove_gate h p i 1
  rw [mul_one] at hv
  rw [map_sub,hv,sub_self]

omit [Fintype V] in
theorem no_initial (i : V × Bool) : μ (Duo.oneH (M i) l l.U l.d) = 0 := by
  rw [← remove_gate h p i,Duo.highOne _ (self_match _),map_zero]

end Gem
end Mol
end Plaquette
