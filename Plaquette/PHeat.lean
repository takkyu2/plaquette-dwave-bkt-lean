module

public import Plaquette.Picture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Heat commutes also with the semilinear symmetries. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


namespace Picture
variable (e : Picture n)

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem stamp_at (z : Tagged n) (x : Site n) :
    (e.stamp z).2 (e.site x) = sign e.flip * e.value (z.2 x) := by
  cases h : e.flip <;> simp [stamp,frequency,h,signed,sign]

theorem heat {C : Height.Op n} (hc : e.Keeps C) (z : Tagged n) :
    cook C (e.stamp z) = e.value (cook C z) := by
  rw [cook,cook,e.expo,map_div₀,map_ofNat]
  congr 2
  unfold quadratic pairWith
  rw [← Equiv.sum_comp e.site,map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Equiv.sum_comp e.site,map_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [e.stamp_at,hc x y,map_mul,e.real]
  cases e.flip <;> simp [sign]

theorem commutes {C : Height.Op n} (hc : e.Keeps C) (P : Packet n) :
    evolve C (e.send P) = e.send (evolve C P) := by
  induction P using packet_induction with
  | atom z => rw [send_atom,evolve_unit,evolve_unit,send_smul,send_atom,e.heat hc]
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | scale c P hp => rw [send_smul,map_smul,hp,map_smul,send_smul]

theorem move (j k : ℕ) (P : Packet n) :
    roll j k (e.send P) = e.send (roll j k P) :=
  e.commutes (e.keeps_part _ _) P

end Picture

end Coarse
end Plaquette
