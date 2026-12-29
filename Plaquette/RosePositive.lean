module

public import Plaquette.RoseImage
public import Plaquette.RoseMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Lower bound on the matrix element from a single real component per block. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}
open Matrix Filter Topology
open Phase (sn cs size)
variable {V : Cut H l F r D a b}

theorem Brief.pressure_lower (h : Brief (obs H l F Z) a U r P D Y B w)
    (hz : 0 < Z) {i : Cycle d} (V : Cut H l F r D a (i+1)) {p : ℝ}
    (hp : ∀ s, p + 3*(B*w) ≤ signal (obs H l F Z) (U s)) :
    2*p*Fintype.card S ≤ ∑ s, obs H l F Z (pressure a (i+1) r U s) := by
  calc
    _ = ∑ _s : S, ∑ _m : Bool, p := by
      rw [sum_const,sum_const,card_univ,card_univ,Fintype.card_bool,nsmul_eq_mul,
        nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun s _ => ?_
      rw [pressure_eq i s h.invol (h.flip s)]
      refine sum_le_sum fun m _ => ?_
      have hu := (h.test s).mean_lower (leftAt i m) (rightAt i (!m))
      have hv := (h.test s).move (leftAt i m) (rightAt i (!m)) (rightAt i m) true
      have ht := image i V hz h.invol (h.flip s) m
      linarith only [hp s,hu,hv,ht]

def Twisted (V : Cut H l F r D a b) (W : Dial V) (Z : ℝ) (z : ℝ → ℂ) :=
  ∀ t, Tendsto (fun k => ((start V k) ⬝ᵥ (cs t (W k)*start V k))/Z) atTop
    (𝓝 ((z t).re / (z 0).re))

theorem strict_loss {β : ℝ} {z : ℝ → ℂ} (h : StrictResponse β z) (t : ℝ) (ht : 0 < t) :
    2 * ((z 0).re / (z 0).re - (z t).re / (z 0).re) ≤ β*Mirror.response β z*t^2 := by
  rw [← sub_div,← mul_div_assoc,div_le_iff₀ (h.pos 0)]
  exact (h.finite_diff t ht).trans_eq (by ring)

end Rose
end Surface
end Plaquette
