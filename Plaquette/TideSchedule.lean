module

public import Plaquette.TideWidth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The common choice of block parameters for both crystals. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
namespace Tide
open Crystal Crystal.Canopy
open Crystal.Flow (length length_pos)
set_option synthInstance.maxSize 4096
variable {g β u w b V : ℝ} {n d R m : ℕ}

theorem schedule (hn : 2 ≤ n) (hd : 10^25 ≤ d) (hb : 0 < β) (hc : 10^28 ≤ β*g^2)
    (hu : 0 < u) (ht : u*g^2 ≤ 1) : ∃ R m w, Budget n d u g β R m w := by
  have hd' : (10:ℝ)^25 ≤ d := by exact_mod_cast hd
  have he : (10:ℝ)^25 ≤ length d := by unfold length;linarith only [hd']
  have hv : 10^50 ≤ volume n d := by
    rw [Layer.volume_count]
    exact (show (10:ℝ)^50 = (10^25)^2 by norm_num).trans_le
      ((pow_le_pow_left₀ (by norm_num) he 2).trans
        (pow_le_pow_right₀ (by linarith only [he]) hn))
  obtain ⟨R,hR⟩ := count_exists hv hc
  obtain ⟨m,hm⟩ := hR.slots hb hu ht
  exact ⟨R,m,hm.budget hn⟩

variable (h : Budget n d u g β R m w)
include h

theorem Budget.interior : 80*m + 4176 ≤ β/u := by
  refine le_trans ?_ h.fit
  have hm : m ≤ R*m := Nat.le_mul_of_pos_left m h.blocks
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by norm_num : (0:ℝ) ≤ 80)) _

theorem Budget.pos : 0 < m := lt_of_lt_of_le (by norm_num) h.many

theorem Budget.bound : 80*((R*m:ℕ):ℝ) ≤ β/u := by linarith only [h.fit]

end Tide
end Surface
end Plaquette
