module

public import Plaquette.SameStamp
public import Plaquette.HeatLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Price of replacing both windows, for the same or for different squares. -/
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


open Surface
variable {β : ℝ} {N : ℕ}

omit [Nonempty κ] [Fintype I] [DecidableEq E] in
theorem calibrated_site (i : I) : calibrated (G.channels i) := by
  have hh (q s k : Bool) : BoundedTag (stripeOp (G.channels i) q s k) := by
    rw [G.channels_stripe,stripeOp,map_sub]
    exact (minus_cap (short_creation _ _ _) (short_creation _ _ _)).trans (by norm_num)
  intro q k b
  cases b <;> exact hh _ _ _

theorem pair_move (hg : 0 ≤ g) (hε : g ≤ 1/10^18) (ht : 4176 ≤ t) (hb : t+4176 ≤ β)
    (i j : I) :
    |loopTrace (G.ham g) β (β-t-80) (t-80) (G.unitShot g i) (G.unitShot g j) -
      Time.pair (G.ham g) β t (G.east i) (G.east j)| ≤ 4/10^9 := by
  have hx := ((Estimate.insert (G.ham g) ((G.site i).x_norm (G.odd i))).bracket
    (by norm_num : (0:ℝ) ≤ 40)).bracket (by norm_num : (0:ℝ) ≤ 2048)
  have hy := (G.shot_price hg j).bracket (by norm_num : (0:ℝ) ≤ 2048)
  rw [show (2048:ℝ)+(40+0+40)+2048 = 4176 by norm_num] at hx
  rw [show (2048:ℝ)+80+2048 = 4176 by norm_num] at hy
  have he := loop_diff (β := β) (G.ham_sym g) (show 0 ≤ β-t-4176 by linarith)
    (show 0 ≤ t-4176 by linarith) (by ring) (G.shot_move hg hε i) (G.shot_move hg hε j) hx hy
  have h1 : ∀ X, G.sand g X = bracketed (G.ham g) 2048 X := fun _ => rfl
  have h2 : ∀ p, G.snapshot g p = bracketed (G.ham g) 40 (G.east p) := fun _ => rfl
  rw [h1,h1,h1,h1,h2,h2,shift_loop,shift_loop,shift_loop,
    show β-t-4176+2*2048=β-t-80 by ring,show t-4176+2*2048=t-80 by ring,
    show β-t-80+2*40=β-t by ring,show t-80+2*40=t by ring] at he
  exact he.trans (by norm_num)

def reading (g β : ℝ) (u v : Fin N) (i j : I) :=
  readings (G.ham g) β u v (G.channels i) (G.channels j)

omit [DecidableEq E] in
theorem first_read (g β : ℝ) {u v : Fin N} (h : u < v) (i j : I) :
    G.reading g β u v i j = loopTrace (G.ham g) β (β-stampTime u v-80)
      (stampTime u v-80) (G.unitShot g i) (G.unitShot g j) :=
  earlier _ _ _ _ h _ _

theorem reading_bound (hg : 0 ≤ g) (hb : 80*N ≤ β) (u v : Fin N) (i j : I) :
    |G.reading g β u v i j| ≤ 110000 := by
  have hf (u v : Fin N) (h : u < v) (i j : I) :
      |G.reading g β u v i j| ≤ 110000 := by
    have hh : (u.val:ℝ)+1 ≤ v.val := by exact_mod_cast (show u.val + 1 ≤ v.val from h)
    have ht : (v.val:ℝ)+1 ≤ N := by exact_mod_cast v.isLt
    rw [G.first_read g β h]
    exact (loop_bound (G.ham_sym g) (by unfold stampTime; linarith [Nat.cast_nonneg (α := ℝ) u.val])
      (by unfold stampTime; linarith) (by ring) (G.shot_price hg i) (G.shot_price hg j)).trans
      (by norm_num)
  rcases lt_trichotomy u v with h|h|h
  · exact hf u v h i j
  · subst v
    exact same_block (G.ham_sym g) _ hb (G.calibrated_site i) (G.calibrated_site j)
  · rw [reading,later _ _ v u h]
    exact hf v u h j i


end Net
end Lattice
end Plaquette
