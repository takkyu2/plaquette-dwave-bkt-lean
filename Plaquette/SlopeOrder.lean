module

public import Plaquette.SlopeInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Recover ordinary iterated derivatives and uniform limits from the recursive bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology
set_option synthInstance.maxSize 4096
variable {X : Type} {F H : ℕ → X → ℝ → ℝ} {g h : X → ℝ → ℝ} {m : ℕ} {b : ℝ}

def part (m : ℕ) (g : X → ℝ → ℝ) := fun x => iteratedDeriv m (g x)

theorem Jet.next (hf : Jet (m+1) F g) :
    Jet m (fun n x => deriv (F n x)) (fun x => deriv (g x)) := by
  obtain ⟨_,A,a,⟨hA,ha⟩,hd⟩ := hf
  refine hd.congr ?_ (funext fun x => funext fun t => (ha x t).deriv.symm)
  filter_upwards [hA] with n hn
  exact funext fun x => funext fun t => (hn x t).deriv.symm

theorem Jet.reduce {k : ℕ} (hf : Jet (k+m) F g) :
    Jet k (fun n => part m (F n)) (part m g) := by
  induction m generalizing F g with
  | zero =>
    unfold part
    simpa only [iteratedDeriv_zero, Nat.add_zero] using hf
  | succ n ih =>
    have h := ih hf.next
    unfold part at h ⊢
    simpa only [iteratedDeriv_succ'] using h

theorem Jet.result (hf : Jet (m+1) F g) :
    (∀ x, Differentiable ℝ (part m g x)) ∧
    (∀ᶠ n in atTop, ∀ x, Differentiable ℝ (part m (F n) x)) ∧
    TendstoUniformly (fun n x => part m (F n) x 0) (fun x => part m g x 0) atTop := by
  rw [Nat.add_comm] at hf
  have hh := hf.reduce (k:=1) (m:=m)
  obtain ⟨_,_,_,⟨hA,ha⟩,_⟩ := hh
  refine ⟨fun x t => (ha x t).differentiableAt,hA.mono fun n hn x t =>
    (hn x t).differentiableAt,Metric.tendstoUniformly_iff.mpr fun ε he => ?_⟩
  filter_upwards [(hf.reduce (k:=1) (m:=m)).base.close (ε/2) (half_pos he)] with n hn x
  rw [Real.dist_eq,abs_sub_comm]
  exact (hn x 0).trans_lt (half_lt_self he)

end Slope
end Plaquette
