module

public import Plaquette.RoseBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Electronic bound for the surface boundary commutator vector that couples to the phase twist. -/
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

open Matrix

def ceilingRate (Y B : ℝ) := rate B (overhead Y B) + 32*Y^2*B

def rotor (V : Cut H l F r D a b) (U : S → Pair T) (k : ℕ) :=
  kernel l V.G (fstAlt (twins a d U)) (sndAlt (twins a d U)) k

def start (V : Cut H l F r D a b) (k : ℕ) := Grove.slab V.A l V.B ∅ k

omit [Nonempty τ] in
theorem rotor_skew (V : Cut H l F r D a b) (U : S → Pair T) (k : ℕ) :
    (rotor V U k)ᵀ = -rotor V U k := alternating ..

theorem Brief.surface (h : Brief (obs H l F Z) a U r P D Y B w)
    (W : ∀ b, Cut H l F r D a b) (hz : 0 < Z)
    (hp : Positive (obs H l F Z) (planes a d U))
    (i : Cycle d) (V : Cut H l F r D a (i+1)) :
    Ceiling (fun k => ((rotor V U k *ᵥ start V k) ⬝ᵥ (rotor V U k *ᵥ start V k)) / Z)
      (ceilingRate Y B * (w*w) * Fintype.card S) := by
  have he := (h.twinKit i).skew V.frame V.sends V.orth hz (toll_nn ..)
    (alternating _ _ _)
  refine he.weaken ?_
  have ht := (h.input W hz hp).round i
  have hb := mul_le_mul_of_nonneg_right (toll_basic d Y w)
    (mul_nonneg h.price (Nat.cast_nonneg (α:=ℝ) (Fintype.card S)))
  simp only [ceilingRate,tol,Alt,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [ht,hb]

end Rose
end Surface
end Plaquette
