module

public import Plaquette.DimerOnsite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Sum the microscopic frequency moments against any real family of constant diagonal and nearest-neighbour covariances. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

def flatten (v : Grid n d → ℝ) (i : Index n d) := v i.1 / 2

structure Isotropic {T : Type} [Fintype T] (w : T → ℝ) (f : T → Grid n d → ℝ)
    (h k : ℝ) : Prop where
  self : ∀ x, ∑ t, w t * f t x ^ 2 = h
  near : ∀ (a : Fin n) x, ∑ t, w t * (f t x * f t (Crystal.step a x)) = k

namespace ArrayData
variable (A : ArrayData κ n d)
  {T : Type} [Fintype T] {w : T → ℝ} {f : T → Grid n d → ℝ} {h k : ℝ}

theorem same_filter (p : Isotropic w f h k) (x : Grid n d) :
    ∑ t, w t * (f t x * f t x) = h := by simpa only [sq] using p.self x

theorem one_filter (p : Isotropic w f h k) {K : Sq κ} (s : Commute K A.net.tally)
    (e : Link n d) (k' : ℝ)
    (v : ∑ t, w t * (f t (src e).1 * f t (dst e).1) = k') :
    ∑ t, w t * Gibbs.avg K (A.net.cost (flatten (f t)) e) =
      A.combine (Gibbs.avg K) h k' e := by
  let B := A.net.diagonalBond (Gibbs.avg K) e
  let C := A.net.crossBond (Gibbs.avg K) e
  have he (t : T) : w t * Gibbs.avg K (A.net.cost (flatten (f t)) e) =
      w t * f t (src e).1 ^ 2 * (B/4) + w t * f t (dst e).1 ^ 2 * (B/4) +
      w t * (f t (src e).1 * f t (dst e).1) * (C/2) := by
    rw [A.net.exchange_cost _ s]
    change w t * (((f t (src e).1/2)^2+(f t (dst e).1/2)^2)*B +
      2*(f t (src e).1/2)*(f t (dst e).1/2)*C) = _
    ring
  simp only [he,sum_add_distrib,← sum_mul,p.self,v]
  change _ = h/2 * B + k'/2 * C
  ring

variable [NeZero n]
theorem full_filter (p : Isotropic w f h k) {K : Sq κ} (s : Commute K A.net.tally) :
    ∑ t, w t * ∑ e, Gibbs.avg K (A.net.cost (flatten (f t)) e) =
      A.unit * (h*A.cost0 (Gibbs.avg K) + k*A.cost1 (Gibbs.avg K)) := by
  have hi (x : Grid n d) := A.one_filter p s (.inl x) h (same_filter p x)
  have ho (a : Fin n) (x : Grid n d) (i j : Bool) :=
    A.one_filter p s (.inr (a,x,i,j)) k (p.near a x)
  simp only [mul_sum]
  rw [sum_comm,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,hi,ho]
  exact A.combine_all _ _ _


end ArrayData

end Dimer
end Mol
end Plaquette
