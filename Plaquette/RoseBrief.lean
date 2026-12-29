module

public import Plaquette.RoseBudget
public import Plaquette.RoseRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Electronic input data for the spatial estimates at one fixed axis. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}

structure Brief (φ : Form (Grid n d × T)) (a : Fin n) (U : S → Pair T)
    (r : T → T) (P D Y B w : ℝ) where
  invol : Function.Involutive r
  flip : ∀ s, Flip r (U s)
  size : ∀ s, Size (tint (U s)) P D n d Y w
  test : ∀ s, Test φ (layers a d (U s)) B w
  small : length d * w ≤ B ∨ Subsingleton S
  price : 0 ≤ B
  nonneg : 0 ≤ w
  sep : Separate U

namespace Brief
variable (h : Brief φ a U r P D Y B w)
include h

omit [Fintype S] in
theorem regular (i : Cycle d) (s : S) (m e : Bool) :
    Allows (routed a (i+1) r) (hit a) φ D (toll d Y w) B
      (live a d (U s)) (pin a d (U s) m e) := by
  have ht := h.test s
  have he := allow (pin_wired a i h.invol (h.flip s) m) (h.size s) ht
    (ht.unit _) (ht.unit _) e (pin_abs a (U s) m e)
  simpa only [one_mul,mul_one] using he

omit [Fintype S] in
theorem difference (i : Cycle d) (s : S) (e : Bool) :
    Allows (routed a (i+1) r) (hit a) φ D (toll d Y w) (B*(w*w))
      (live a d (U s)) (gapPin a d (U s) e) :=
  allow (gap_wired a i h.invol (h.flip s)) (h.size s) (h.test s)
    ((h.test s).diff _ _) ((h.test s).diff _ _) e (gap_abs a (U s) e)

end Brief

end Rose
end Surface
end Plaquette
