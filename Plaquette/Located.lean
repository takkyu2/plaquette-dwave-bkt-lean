module

public import Plaquette.Pulse
public import Plaquette.Isolated
public import Plaquette.Pole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two odd factors are in the full microscopic algebra. Only their time separation enters the isolated corner. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


open Time
variable [Nonempty κ] {g t : ℝ}


def channels (i : I) : Channels κ :=
  fun q j => (G.site i).atSite (act1 (if G.odd i then !q else q) j)

def flash (g : ℝ) (i : I) (t : ℝ) := pulse (G.channels i) (heat (G.ham g) t)

omit [Nonempty κ] [Fintype I] [DecidableEq E] in
theorem channels_stripe (i : I) (q s k : Bool) :
    stripeOp (G.channels i) q s k =
      (G.site i).atSite (stripeOp act1 (if G.odd i then !q else q) s k) := by
  rw [stripeOp,stripeOp,map_sub]
  rfl

omit [DecidableEq E] in
theorem stripe_cost (g : ℝ) (i : I) (q s k : Bool) :
    G.Isolated g i 0 2 (stripeOp (G.channels i) q s k)
      (stripeOp act1 (if G.odd i then !q else q) s k) := by
  rw [G.channels_stripe]
  apply Isolated.mark
  rw [stripeOp,map_sub]
  exact (minus_cap (short_creation _ _ _) (short_creation _ _ _)).trans (by norm_num)

theorem bilocal_cost (hg : 0 ≤ g) (ht : 0 ≤ t) (i : I) (q s k : Bool) :
    G.Isolated g i t 4 (bilocal (G.channels i) (heat (G.ham g) t) q s k)
      (bilocal act1 (heat exactH t) (if G.odd i then !q else q) s k) := by
  have h := ((G.stripe_cost g i q (!s) (!k)).times (Isolated.free G i hg ht)).times
    (G.stripe_cost g i q s k)
  simpa only [bilocal,zero_add,add_zero,show (2:ℝ)*1*2=4 by norm_num] using h

theorem up_cost (hg : 0 ≤ g) (ht : 0 ≤ t) (i : I) (q : Bool) :
    G.Isolated g i t 1 (upPart (G.channels i) (heat (G.ham g) t) q)
      (upPart act1 (heat exactH t) (if G.odd i then !q else q)) := by
  have hh (s : Bool) : |-polarity s| = 1 := by cases s <;> norm_num [polarity]
  have he := (Isolated.many (u := univ) fun s _ => Isolated.many (u := univ)
    fun k _ => (G.bilocal_cost hg ht i q s k).scale (-polarity s)).scale (1/16)
  rw [show |(1/16:ℝ)| * ∑ s : Bool, ∑ _ : Bool, |-polarity s| * 4 = 1 by
    simp only [Fintype.sum_bool,hh]; norm_num] at he
  exact he

def switchedPulse (p : Bool) (t : ℝ) := polarity p • pulse act1 (heat exactH t)

theorem flash_cost (hg : 0 ≤ g) (ht : 0 ≤ t) (i : I) :
    G.Isolated g i t 1 (G.flash g i t) (switchedPulse (G.odd i) t) := by
  have hh := ((G.up_cost hg ht i false).plus ((G.up_cost hg ht i true).scale (-1))).scale (1/2)
  rw [show |(1/2:ℝ)| * (1+|-1| * 1) = 1 by norm_num,neg_one_smul,neg_one_smul,
    ← sub_eq_add_neg,← sub_eq_add_neg] at hh
  unfold flash pulse switchedPulse
  cases he : G.odd i <;> rw [he] at hh
  · simpa [pulse,polarity] using hh
  · simpa [pulse,polarity,neg_smul,← smul_neg] using hh

omit [Nonempty κ] [Fintype I] [DecidableEq E] in
theorem flash_corner (i : I) (t : ℝ) :
    (G.site i).atSite (sieve * switchedPulse (G.odd i) t * sieve) =
      amplitude t • G.east i := by
  rw [switchedPulse,Matrix.mul_smul,Matrix.smul_mul,pulse_corner,map_smul,map_smul,
    east,Rep.x,smul_comm]

theorem amplitude_cap (hg : 0 ≤ g) (ht : 0 ≤ t) (i : I) :
    ‖amplitude t • G.east i‖ ≤ 1 := by
  rw [← G.flash_corner,map_mul,map_mul]
  have he := short (G.site i).P_proj
  exact (product_le (product_le he (G.flash_cost hg ht i).norm) he).trans (by norm_num)

end Net
end Lattice
end Plaquette
