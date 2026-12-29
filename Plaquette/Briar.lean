module

public import Plaquette.SprigCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A finite patch at the first scale gives a comparison at a prescribed later stage. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Briar
open Harmonic Canopy Background Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}

variable {R L K : ℕ} {δ : ℝ} {x₀' y₀' : Bool → Site n} {w : Bool → Bool → Winding} {G₀ : Bool → Bool → Batch n}


def space (J : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | i+1, d => max (J i) (max (J (i+1)) (space J i (d+spanR (J i))))

def fee (J : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | i+1, d => updateCost (d+spanR (J i)) (fee J i (d+spanR (J i)))

theorem space_ge (J : ℕ → ℕ) (i d : ℕ) : d ≤ space J i d := by
  induction i generalizing d with
  | zero => exact le_rfl
  | succ i ih =>
    rw [space]
    exact le_max_of_le_right (le_max_of_le_right ((Nat.le_add_right ..).trans (ih _)))

theorem fee_ge (J : ℕ → ℕ) (i d : ℕ) : 1 ≤ fee J i d := by
  induction i generalizing d with
  | zero => exact le_rfl
  | succ i ih => exact updateCost_ge _ (ih _)

structure Ground (s h t ε : ℝ) (D H : Background n) (G F : Batch n) (o : Site n)
    (R : ℕ) : Prop where
  start : Nearby s h t ε 0 G F o R 1
  data : ∀ j ≤ R, ∀ k ≤ R, ∀ d ≤ R, Patch s h t ε j k D H o d

theorem keep (gs : Ground s h t ε D H G F o R)
    (g : evolve D s h J p G m) (f : evolve H s h J p F m)
    (hz : J 0 = 0) (he : 0 ≤ ε) (hu : ε ≤ 1) (hh : 0 ≤ h)
    (hi : i ≤ m) (hd : space J i d ≤ R) :
    Nearby s h t ε (J i) (packets D s h J p G i) (packets H s h J p F i) o d
      (fee J i d) := by
  induction i generalizing d with
  | zero =>
    rw [hz,packets,packets,fee]
    intro X hx hs
    exact gs.start X hx (fun _ ha => mem_square.mpr ((mem_square.mp (hs ha)).trans hd))
  | succ i ih =>
    rw [space,max_le_iff,max_le_iff] at hd
    have a := g i hi
    have b := f i hi
    exact nearby_step a.lift b.lift a.stable b.stable he hu hh a.grows (fee_ge ..)
      (gs.data _ hd.1 _ hd.2.1 _ ((space_ge ..).trans hd.2.2)) (ih (by omega) hd.2.2)

end Briar
end Coarse
end Plaquette
