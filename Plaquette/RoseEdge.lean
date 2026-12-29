module

public import Plaquette.RoseBrief
public import Plaquette.RoseDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The symmetric decompositions for the near current and the quadratic remainder. -/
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

def front (a : Fin n) (d : ℕ) (U : S → Pair T) := fun s => pin a d (U s) false
def ends (a : Fin n) (d : ℕ) (U : S → Pair T) := fun s => gapPin a d (U s)
def twins (a : Fin n) (d : ℕ) (U : S → Pair T) := fun s => pin a d (U s)
def active (a : Fin n) (d : ℕ) (U : S → Pair T) := fun s => live a d (U s)

namespace Brief
variable (h : Brief φ a U r P D Y B w)
include h
omit [Fintype S]

theorem frontKit (i : Cycle d) :
    Kit (routed a (i+1) r) (hit a) φ D (toll d Y w) B (active a d U)
      (plain (front a d U)) (other (front a d U)) (near (planes a d U) i) := by
  refine ⟨separated a d h.sep,fun _ => h.regular i _ _ _,fun _ => h.regular i _ _ _,?_⟩
  intro s
  have he := pin_wired a i h.invol (h.flip s) false
  simp only [plain,other,front,he.mix he,leftAt,rightAt,Bool.false_eq_true,ite_false]
  exact wedge_neg _ _

theorem endKit (i : Cycle d) :
    Kit (routed a (i+1) r) (hit a) φ D (toll d Y w) (B*(w*w)) (active a d U)
      (plain (ends a d U)) (other (ends a d U)) (fault (planes a d U) i) := by
  refine ⟨separated a d h.sep,fun _ => h.difference i _ _,fun _ => h.difference i _ _,?_⟩
  intro s
  have he := gap_wired a i h.invol (h.flip s)
  exact (he.mix he).symm

end Brief

end Rose
end Surface
end Plaquette
