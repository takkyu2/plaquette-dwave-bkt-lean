module

public import Plaquette.GlenZoom
public import Plaquette.SeedSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Translate an initial label between two possibly singular backgrounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Glen
open Harmonic Canopy Background Loam

variable {n j k l d r L N : ℕ} {X Y : Label n} {o x y z : Site n} {F G : Batch n}
    {s h a t ε δ : ℝ} {D H : Background n} {u v : Winding} {b : Bool}


open Seed

variable {w : Word n} {ψ : Face n}

theorem relative_bare (g : Local X w) (e : (Loam.drift D H).lifted s 0 X ψ) :
    bare s D.field D.offset w.1 w.2 = bare s H.field H.offset w.1 w.2 * character ψ (key s w) := by
  obtain ⟨k,hk⟩ := shift_imag g e
  unfold Height.bare character Seed.key Test.tag
  rw [pair_value,shift_real g e,hk,← Complex.exp_add]
  simp only [Loam.drift,edge_sub,dotProduct_sub]
  have he : Complex.exp ((k:ℂ)*(2*Real.pi*Complex.I)) = 1 := by
    rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,_root_.one_zpow]
  conv_lhs => rw [← mul_one (Complex.exp _),← he,← Complex.exp_add]
  congr 1;push_cast;ring

theorem relative_letter (g : Local X w) (e : (Loam.drift D H).lifted s 0 X ψ) :
    letter s D.field D.offset w = shiftBy ψ (letter s H.field H.offset w) := by
  rw [letter,letter,map_smul,shift_atom,smul_smul,gasTerm,gasTerm,relative_bare g e]
  congr 1
  ring

def apartFrom (x y : Site n) : Background n := ⟨{x,y},reachFactor,0,0⟩

theorem inside (hx : distance N l < R (o-x)) (hy : distance N l < R (o-y))
    (hs : X ⊆ square o N) : (apartFrom x y).remote 0 X := by
  have h (z : Site n) (hz : distance N l < R (o-z)) (p : Site n) (hp : p ∈ X) :
      reach0 0 < R (p-z) := by
    have hr := mem_square.mp (hs hp)
    have ht := (le_max_right (reach0 l) (N+reach0 N)).trans_lt hz
    have he := chain_dist o p z
    rw [reverse_dist o p] at he
    have hv : reach0 0 ≤ reach0 N := Nat.mul_le_mul_left _ (span_mono (Nat.zero_le _))
    omega
  intro p hp z hz
  rcases mem_insert.mp hz with hz|hz
  · rw [hz];exact h x hx p hp
  rw [mem_singleton.mp hz]
  exact h y hy p hp

end Glen
end Coarse
end Plaquette
