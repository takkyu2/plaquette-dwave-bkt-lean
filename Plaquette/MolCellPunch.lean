module

public import Plaquette.MolCellVolume
public import Plaquette.MolCellSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Append a fresh electronic pair and compress, with its exact single-molecule amplitude. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

omit [DecidableEq κ] in
theorem cut_insert {H P A B X : Sq κ} (hp : P*H=P) (hp' : H*P=P)
    (hx : Commute X H) (hb : H*A*H=B) :
    P * (X*A) * P = P * X * (B*P) := by
  rw [← hb,Matrix.mul_assoc (H*A),hp',Matrix.mul_assoc H,← Matrix.mul_assoc (P*X),
    Matrix.mul_assoc P X H,hx.eq,← Matrix.mul_assoc P H,hp]
  simp only [Matrix.mul_assoc]

omit [Fintype J] [DecidableEq J] in
theorem disjoint_gate (hb : Back M) (l : Levels) (h : i ≠ j) (A : Op Orb) :
    Commute ((M i).atSite A) ((M j).atSite (low l)) :=
  (hb h).right ((low_even l).trans (even_low l).symm) _

theorem punch (hb : Back M) (l : Levels) (i : Tag J) (b : Bool)
    (hx : Commute X ((M i).atSite (low l))) :
    let E := (board hb l).full
    E.P * (X * (M i).atSite (source b)) * E.P =
    m0 l • (E.P * X * E.P * E.op (tag i (ladder b))) := by
  have he := congrArg (M i).atSite (pair_source l b)
  rw [map_mul,map_mul,map_smul] at he
  dsimp only
  rw [cut_insert (gate_pass hb l i) (full_gate hb l i) hx he,Matrix.smul_mul,
    Matrix.mul_smul]
  change (m0 l) • (_ * ((place (M i) l).op (ladder b)*(board hb l).full.P)) = _
  have ht := (board hb l).one_tag i (ladder b)
  rw [Matrix.mul_assoc _ (board hb l).full.P,Corner.left,ht]
  rfl

variable {f : ℕ → Tag J} {n p : ℕ}

omit [Fintype J] in
theorem stack_away (hb : Back M) (l : Levels) (d : Bool) (hi : i ∉ stash f n) :
    Commute (stack (fun m => sourceAt M f m d) n) ((M i).atSite (low l)) := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih =>
    rw [stash_next] at hi
    simp only [mem_insert,not_or] at hi
    exact (ih hi.2).mul_left (disjoint_gate hb l (Ne.symm hi.1) _)

theorem stack_inside (hb : Back M) (l : Levels) (d : Bool) (hf : Fresh f p) (hn : n ≤ p) :
    let E := (board hb l).full
    E.P * stack (fun m => sourceAt M f m d) n * E.P =
      (m0 l ^ n) • E.op (stack (fun m => inkAt f m d) n) := by
  dsimp only
  induction n with
  | zero => rw [stack,stack,mul_one,(board hb l).full.proj.idem,pow_zero,one_smul];rfl
  | succ n ih =>
    rw [stack,stack,sourceAt,punch hb l _ _ (stack_away hb l d (hf.absent hn)),ih (by omega),
      Matrix.smul_mul,smul_smul,← Corner.mul,pow_succ']
    rfl

end Cellar
end Mol
end Plaquette
