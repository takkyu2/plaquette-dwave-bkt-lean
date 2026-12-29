module

public import Plaquette.RoseTwins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Electronic derivation of all spatial inputs for the half-turn determinant and multi-block sum estimates. -/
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

def overhead (Y B : ℝ) := 8*Y^2*B

theorem toll_plain (S : Type) [Fintype S] (d : ℕ) (Y B w : ℝ) :
    tol S Bool (toll d Y w) B = overhead Y B * (w*w/length d)*Fintype.card S := by
  rw [tol,toll,overhead,Fintype.card_bool,Nat.cast_ofNat]; ring

theorem toll_basic (d : ℕ) (Y w : ℝ) : toll d Y w ≤ Y^2 * (w*w) := by
  have he : 1 ≤ length d := by rw [length]; linarith only [Nat.cast_nonneg (α:=ℝ) d]
  exact mul_le_mul_of_nonneg_left (div_le_self (mul_self_nonneg _) he) (sq_nonneg _)

theorem toll_gap (S : Type) [Fintype S] (d : ℕ) (Y w : ℝ) (hb : 0 ≤ B) :
    tol S Bool (toll d Y w) (B*(w*w)) ≤ overhead Y B * (w*w)*(w*w)*Fintype.card S := by
  rw [tol,overhead,Fintype.card_bool,Nat.cast_ofNat]
  have hh := mul_le_mul_of_nonneg_right (toll_basic d Y w)
    (mul_nonneg (mul_nonneg hb (mul_self_nonneg w)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card S)))
  linarith only [hh]

def Brief.input (h : Brief (obs H l F Z) a U r P D Y B w)
    (W : ∀ b, Cut H l F r D a b) (hz : 0 < Z)
    (hp : Positive (obs H l F Z) (planes a d U)) :
    Input (obs H l F Z) (planes a d U) B (overhead Y B) w where
  tests := h.test
  psd := hp
  hb := h.price
  hc := mul_nonneg (by positivity) h.price
  hw := h.nonneg
  small := h.small
  edge_bound i := by
    let V := W (i+1)
    rw [← toll_plain]
    exact (h.frontKit i).upper V.frame V.sends V.orth hz (toll_nn ..) (symmetric _ _ _)
  fault_bound i := by
    let V := W (i+1)
    refine le_trans ?_ (toll_gap S d Y w h.price)
    exact (h.endKit i).upper V.frame V.sends V.orth hz (toll_nn ..) (symmetric _ _ _)
  cross := apart W h.invol h.flip hz

end Rose
end Surface
end Plaquette
