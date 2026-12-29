module

public import Plaquette.OpticSand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Comparison of the actual two-leg word with one centered spin insertion or zero. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time
open Mol.Cellar
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I] [Fintype E]
variable {G : Fabric κ I E} (F : G.Transfer)

variable [Fintype I] [DecidableEq E] [Nonempty κ]
variable {g t r : ℝ}

variable {a b : ℝ}

omit [DecidableEq E] in
theorem cut_flow (hg : 0 ≤ g) (ht : 0 ≤ t) (i : I) :
    Splice (F.total g) (7000*g) t 1 (heat (F.total g) t) (heat (cut F g i) t) :=
  Splice.flow (F.total g) ht (cut_cost F hg i)

omit [DecidableEq E] in
theorem stamp_splice (hg : 0 ≤ g) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i j : I) (q k : Bool) :
    Splice (F.total g) (7000*g) (a+t+b) 16
      (stripe (F.total g) a t b (stem (G.site i) q k) (stem (G.site j) q k) -
        buffer (F.total g) ((a+t+b)/2) (stamp G i j t q))
      (stripe (cut F g i) a t b (stem (G.site i) q k) (stem (G.site j) q k) -
        buffer (cut F g i) ((a+t+b)/2) (stamp G i j t q)) := by
  have he (u v : Bool) := ((Splice.mark (F.total g) (7000*g)
    (stem_cost (G.site i) q k u)).times (cut_flow F hg ht i)).times
      (Splice.mark _ _ (stem_cost (G.site j) q k v))
  have hs : ‖stamp G i j t q‖ ≤ 8 := by
    rw [stamp];split
    · exact onSite_norm _ _ ht _
    simp
  have hf := cut_flow F hg (show 0 ≤ (a+t+b)/2 by positivity) i
  have hu := ((hf.times (Splice.mark _ _ hs)).times hf)
  rw [add_zero,add_halves] at hu
  have hm := ((cut_flow F hg ha i).times ((he false true).add (he true false).neg)).times
    (cut_flow F hg hb i)
  rw [zero_add,add_zero] at hm
  simpa only [stripe,frame,two,buffer,sub_eq_add_neg,
    show (1:ℝ)*(2*1*2+2*1*2)*1+1*8*1=16 by norm_num] using hm.add hu.neg

theorem stripe_cost (hg : 0 ≤ g) (hi : g ≤ 1/10^120)
    (hr : 10^18 ≤ r) (hu : r ≤ 10^23)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+t+b ≤ 10^23)
    (i j : I) (q k : Bool) :
    Estimate (F.total g) (r+(a+t+b)+r) (1/10^80)
      (buffer (F.total g) r (stripe (F.total g) a t b (stem (G.site i) q k) (stem (G.site j) q k) -
        buffer (F.total g) ((a+t+b)/2) (stamp G i j t q))) :=
  vanish_at F hg hi hr hu (by positivity) hs (by norm_num) (stamp_splice F hg ht ha hb i j q k)
    (stamp_exact F g i j q k t a b)

end Optic
end Mol
end Plaquette
