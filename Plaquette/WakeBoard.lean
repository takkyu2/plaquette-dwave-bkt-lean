module

public import Plaquette.WakeEdge
public import Plaquette.WakePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single real board for both the full and compressed sums. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Square Alcove
set_option synthInstance.maxSize 4096
variable {r m q u : ℕ} {U d g lam μ β : ℝ} {l : Local.Levels}
    {c : Cell (Orb r m) (Inside r m q) (Channel m q)}

def board (c : Cell (Orb r m) (Inside r m q) (Channel m q)) (w a : LinkField n) :=
  (doubled n r m).op (H c n) + ∑ e, changeEdge c w a e

theorem board_symm (c : Cell (Orb r m) (Inside r m q) (Channel m q)) (w a : LinkField n) :
    (board c w a).IsSymm := (op_symm _ (H_symm ..)).add (change_symm ..)

theorem physical (c : Cell (Orb r m) (Inside r m q) (Channel m q)) (β : ℝ)
    (w a : LinkField n) :
    realGen (localGen c none β n) (edgeGen c none β) w a = (-β) • board c w a := by
  rw [realGen,gen_split,dbl_add,symmPart_add_symm (dbl_symm (physical_symm ..)),physical_gen,
    dbl_real,real_delta,← smul_add,board,doubled_op]

theorem compressed (c : Cell (Orb r m) (Inside r m q) (Channel m q)) (u : ℕ) (β : ℝ)
    (w a : LinkField n) :
    realGen (localGen c (some u) β n) (edgeGen c (some u) β) w a =
      cut u ((-β) • board c w a) := by
  have hh (K X : Sq (Indices n r m)) : cut u (K+X) = cut u K + cut u X := rfl
  rw [realGen,gen_split,dbl_add,symmPart_add_symm (dbl_symm (physical_symm ..)),physical_gen,
    board,smul_add,hh,doubled_op,cut_basic,cut_change]

theorem board_eq (c : Cell (Orb r m) (Inside r m q) (Channel m q))
    (w a θ : LinkField n) :
    board c w a = board c 1 θ + ∑ e, (changeEdge c w a e - changeEdge c 1 θ e) := by
  rw [board,board,sum_sub_distrib]
  abel

theorem assembled (hc : c = model r m q U d g lam μ) (w a : LinkField n) :
    board c w a = center (doubled n r m) q U d g lam μ + ∑ e,
      (Square.physical (doubled n r m) q U d g lam μ e + changeEdge c w a e) := by
  subst c
  rw [board,sum_add_distrib,← add_assoc,← physical_eq]

end Wake
end Plaquette
