module

public import Plaquette.SlateRim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Quantitative comparison in a sector including its lateral, inner, and outer edges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


open Diagonal

theorem edge {a b : ℤ} (ha : 16 ≤ a) (hm : a ≤ (side n:ℤ)/2) (hb : |b| ≤ a)
    (h : a = 16 ∨ a = (side n:ℤ)/2 ∨ |b| = a) :
    |offset n a b| ≤ wall (side n) a b := by
  have h' : 2*a ≤ side n := by omega
  have hl : 2*(a:ℝ) ≤ side n := by exact_mod_cast h'
  have hp : 16 ≤ (a:ℝ) := by exact_mod_cast ha
  have hc : 0 < (a:ℝ) := by linarith
  have ht := Lpos n
  apply le_trans _ (wall_cost hp (y:=b) (by exact_mod_cast hb) hl).1
  rcases h with h|h|h
  · refine (rough ha h' hb).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [h]
    norm_num
  · have hs : (side n:ℝ) ≤ 3*a := by exact_mod_cast (show (side n:ℤ) ≤ 3*a by omega)
    refine (rough ha h' hb).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [le_div_iff₀ ht]
    linarith
  have he : offset n a b = offset n a a := by
    have hf := unsigned n a b
    rw [abs_of_pos (show 0 < a by omega),h] at hf
    have hg : |(b:ℝ)| = a := by exact_mod_cast h
    rw [offset,offset,hf]
    simp only [ell,d,← hg,sq_abs]
  rw [he]
  exact (along ha h').trans (add_le_add (div_le_div_of_nonneg_right (by norm_num) hc.le)
    (div_le_div_of_nonneg_right (by linarith) ht.le))

theorem limit {a b : ℤ} (ha : 16 ≤ a) (hm : 2*a ≤ side n) (hb : |b| ≤ a) :
    |offset n a b| ≤ 4096/(a:ℝ) + 8192*(a:ℝ)/side n := by
  let f (i j : ℤ) := |offset n i j| - wall (side n) i j
  have hd (i j : ℤ) (hi : 16 < i) (hr : i < (side n:ℤ)/2) (_ : |j| < i) :
      lap4 f i j < 0 := by
    have he := (lap_abs (offset n) i j).trans_lt (lap_offset (by omega) (by omega) j)
    simp only [lap4,f] at he ⊢
    linarith only [he]
  have hs := sector (f:=f) (m:=(side n:ℤ)/2)
    (fun _ _ h₁ h₂ h₃ h₄ => sub_nonpos.mpr (edge h₁ h₂ h₃ h₄)) hd ha (by omega) hb
  exact (sub_nonpos.mp hs).trans (wall_cost (x:=a) (y:=b) (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by exact_mod_cast hm)).2

end Slate
end Height
end Plaquette
