module

public import Plaquette.MolSillPress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Bound the canonical normalized trace for every large box at fixed inverse temperature. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
open Mol.Track Mol.Seam Plaquette.Track
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m : ℕ}
    {l : Levels} {U d β g b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Mol.Cellar.Wire
open Square (changeEdge twoWay)
variable {P : Tuning} {c : ℝ} {x y : Site n}

open Net
open Plaquette.Alcove (cut cut_basic cut_change mixed_cost actual)
open Square (total_loss scaled_loss)
variable {u : ℕ}

theorem standard (h : Cheap P r m c) (h₀ : P.γ = 0)
    (htm : startTime r m ≤ β) (hb : β*P.g^2 ≤ hotScale r m)
    (hn : Enough (hub P r m c) β n)
    (hk : valid (Modes n r m) (some u)) (hu : Band n r m u) :
    control (hub P r m c) n (some u) β := by
  let : Nonempty (Sector (Modes n r m) (some u)) := sector_nonempty hk
  intro x s w a hw ho ha
  let G := hub P r m c
  let t (e : Bond n) := loss x s e / 32768
  have hf (e : Bond n) : Incident e (changeEdge G w a e) (t e * (P.g * (enlarged m/2))) :=
    h.modified e (amp hw ho e (a e) (ha e)) (amp hw ho e (-a e) (by rw [norm_neg]; exact ha e))
  have hm (e) : ‖actual w a e‖ ≤ 32768 :=
    mixed_cost (amp hw ho e (a e) (ha e)) (amp hw ho e (-a e) (by rw [norm_neg]; exact ha e))
  have he := pressure h h₀ htm hb hn hm hf (fun e => (scaled_loss x s e).1)
    (fun e => (scaled_loss x s e).2) hk hu
  dsimp only at he
  have hh (K X : Sq (Indices n r m)) : cut u (K+X) = cut u K + cut u X := rfl
  rw [smul_add,hh,doubled_op,cut_basic,cut_change] at he
  rw [physical_gen]
  refine he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (exp_trace_pos (dbl_symm ((block_symm _ (H_symm _ _)).smul _))).le)
  unfold t
  linarith [total_loss x s]


end Alcove
end Mol
end Plaquette
