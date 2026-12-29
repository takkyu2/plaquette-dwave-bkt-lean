module

public import Plaquette.LocalFlip
public import Plaquette.TotalBit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The board is constructed from the physical doubled operator at an arbitrary real pair angle. Every hop flips both endpoint parities. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}

theorem center_keeps (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (i j : Labels n r m)
    (h : Flux.home c n i j ≠ 0) : pbit i = pbit j := by
  let S := ∑ x : Site n, onsite c x
  have he : S i.1.val j.1.val ≠ 0 := by
    intro hh
    apply h
    change dbl (liftR (block none S)) i j = 0
    simp [dbl,block,hh]
  funext x
  have ht : Shift (charge (field (fun y => if y = x then 1 else 0))) S 0 :=
    Shift.sum fun a _ => onsite_shift c _ a
  have hb := sub_eq_zero.mp (ht _ _ he)
  rw [← count_real,← count_real] at hb
  exact congrArg oddBit (Nat.cast_injective (R:=ℝ) hb)

theorem toggle {a b : ℕ} (h : (a:ℝ) - b = 1 ∨ (a:ℝ) - b = -1) :
    oddBit a = !oddBit b := by
  have he : a = b + 1 ∨ b = a + 1 := by
    rcases h with h|h
    · exact .inl (by exact_mod_cast (show (a:ℝ) = b + 1 by linarith))
    exact .inr (by exact_mod_cast (show (b:ℝ) = a + 1 by linarith))
  apply Bool.eq_iff_iff.mpr; simp [oddBit]; omega

variable (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q))

theorem transfer_moves (e : Bond n) (i j : Labels n r m)
    (h : transfer c e i.1.val j.1.val ≠ 0) : Moves pbit e i j := by
  intro x
  have hu := transfer_shift c (fun y => if y = x then 1 else 0) e _ _ h
  rw [← count_real,← count_real] at hu
  simp only [pbit,star_iff]
  by_cases ha : e.1 = x
  · have hb : tip e ≠ x := fun h => tip_ne e (h.trans ha.symm)
    simp [ha,hb] at hu ⊢
    exact toggle (.inr hu)
  by_cases hb : tip e = x
  · simp [ha,hb] at hu ⊢
    exact toggle (.inl hu)
  simp [ha,hb,sub_eq_zero] at hu
  simp [ha,hb,hu]

theorem term_moves (a : Bool) (t : ℝ) (e : Bond n) (i j : Labels n r m)
    (h : Flux.turn (block none (transfer c e)) (Flux.weight a e) t i j ≠ 0) :
    Moves pbit e i j := by
  refine transfer_moves c e i j ?_
  intro hh
  apply h
  simp [Flux.turn,Flux.oriented,dbl,block,hh]

def painted (n : ℕ) (a : Bool) (t : ℝ) : Board (Labels n r m) n where
  p := pbit
  h := Flux.home c n
  v := Flux.axis c a t
  home := Flux.symm_home c n
  edge := fun _ => Flux.rotor_symmetric _ _ _
  rest := center_keeps c
  hop := by
    intro e i j h
    by_cases ht : Flux.turn (block none (transfer c e)) (Flux.weight a e) t i j ≠ 0
    · exact term_moves c a t e i j ht
    exact same_steps (term_moves c a t e j i (by
      intro hh; apply h; simp [Flux.axis,Flux.rotor,not_ne_iff.mp ht,hh]))

end Odd
end Plaquette
