module

public import Plaquette.FerryRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A path from every close source to an admissible comparison source, confined to the original exceptional region. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

open Height Coarse Coarse.Background
variable {b : Bool} {i k : ℕ}

theorem safe (hxz : x ≠ z) (he : R (e.1-x) ≤ reachFactor) : Safe x z e := by
  intro A hf hm
  exact not_lt_of_ge he (hf _ (into_region Seed.seats hm (Seed.head_seat _))
    x (by simp [faultsOf,hxz]))

theorem row (h : Room y b d) (hd : 2*d ≤ n)
    (hx : R (x-y) + d ≤ reachFactor) (hz : x ≠ place y b d)
    (hi : i + k = d) : Walk x (place y b d) (place y b i) k := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero] at hi
    rw [hi]
    exact .endpt
  | succ k ih =>
    obtain ⟨e,c,hs,hm⟩ := step_along h (show i < d by omega)
    refine .next hs (safe hz ?_) (ih (i:=i+1) (by omega))
    refine (chain_dist _ y _).trans ?_
    rw [reverse_dist y x]
    rcases hm with hf|hf <;> rw [hf,place_dist _ _ (by omega)] <;> omega

def length : ℕ := 26880000

theorem reach (hn : 53760000 ≤ n) (hxy : R (x-y) ≤ 13440000) :
    ∃ z, 13440000 ≤ R (x-z) ∧ Walk x z y length := by
  have hd : 2 * length ≤ n := hn
  obtain ⟨b,hb⟩ := room y hd
  let z := place y b length
  have hx : 13440000 ≤ R (x-z) := by
    have ht := chain_dist z x y
    rw [reverse_dist z x,show R (z-y) = 26880000 from place_dist y b hd] at ht
    omega
  have hh : x ≠ z := by intro he;rw [he,sub_self,R_zero] at hx;omega
  have hm : R (x-y) + length ≤ reachFactor := by unfold length reachFactor;omega
  refine ⟨z,hx,?_⟩
  simpa only [place_zero] using row hb hd hm hh (Nat.zero_add length)

end Ferry
end Plaquette
