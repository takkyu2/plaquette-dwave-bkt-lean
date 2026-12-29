module

public import Plaquette.MolJadeTime
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Recover the full pair and normalizing traces from the finite angular polynomials. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

open Angular
open scoped Classical

def rescale (P : Tuning) (n m : ℕ) (c : ℝ) :=
  scaleD P * common hr P n m / Z none (H (hub P r m c) n) P.β
def selected (P : Tuning) (c : ℝ) (x y : Site n) :=
  corr (hub P r m c) none P.β (corner r (F (joint r x) 0)) (corner r (F (joint r y) 0)) x y

include hP
theorem prob_pos (n : ℕ) : 0 < rescale hr P n m c :=
  div_pos (mul_pos (scaleD_pos hP) (common_pos hr hP n))
    (Z_pos _ (Seam.grand n r m) _)

variable (hf : Fixed P r m c)
include hf

theorem marked_limit (hne : x ≠ y) :
    Tendsto (fun N => rescale hr P n m c * portion (activity hr F P) N x y)
      atTop (𝓝 (selected F P c x y)) := by
  let G := hub P r m c
  let p := corner r (F (joint r x) 0)
  let u := corner r (F (joint r y) 0)
  have ht : HasSum (fun j => pairWeight G none P.β p u x y j / Z none (H G n) P.β)
      (selected F P c x y) :=
    (Harmonic.total G none P.β (Seam.grand n r m) (block none (observable p u x y))).div_const _
  refine portion_limit ht (fun j hj => source_pair G none P.β (Seam.grand n r m) p u x y
    (fun he => hj (by simp [he]))) ?_
  intro j hj
  rw [rescale,div_mul_eq_mul_div]
  exact congrArg (· / _) (target_pair hr hP F hf hne (Height.charged_net hj))
theorem plain_limit (x : Site n) :
    Tendsto (fun N => rescale hr P n m c * portion (activity hr F P) N x x)
      atTop (𝓝 (scaleD P)) := by
  let G := hub P r m c
  have hh := Harmonic.total G none P.β (Seam.grand n r m) (1 : RealOp (Molecule.Orb r m) n none)
  rw [mul_one] at hh
  have ht : HasSum (loops G none P.β) (Z none (H G n) P.β) := hh
  have hu := (ht.mul_left (scaleD P)).div_const (Z none (H G n) P.β)
  rw [mul_div_cancel_right₀ _ (Z_pos G (Seam.grand n r m) P.β).ne'] at hu
  apply portion_limit hu
  · intro j hj f
    have hj' : loops G none P.β j ≠ 0 := fun he => hj (by simp [he])
    rw [source_free G none P.β (Seam.grand n r m) hj' f,sub_self,mul_zero]
  intro j hj
  have hc : closed j := fun f => by simpa using hj f
  have hd : Source 0 0 j := by rw [Source,Height.closed_net hc];simp [Height.source]
  rw [show loops G none P.β j = _ from target_loop hr hP F hf hd,rescale,div_mul_eq_mul_div,
    mul_assoc]


end Track
end Mol
end Plaquette
