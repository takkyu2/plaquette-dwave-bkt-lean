module

public import Plaquette.CrownSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Elementary spin insertions, their charges and their values on the circle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

def ladder (d : Bool) := if d then up else down
def degree (d : Bool) : ℤ := if d then 1 else -1

@[simp] theorem ladder_tr (d : Bool) : (ladder d)ᵀ = ladder (!d) := by
  cases d <;> simp [ladder]

@[simp] theorem degree_flip (d : Bool) : degree (!d) = -degree d := by
  cases d <;> simp [degree]

theorem ladder_norm (d : Bool) : ‖ladder d‖ ≤ 1 := by
  cases d
  · exact norm_down
  exact norm_up

inductive Note
  | unit
  | axis
  | climb (d : Bool)
  deriving DecidableEq

namespace Note

def ink : Note → Sq Bool
  | .unit => 1
  | .axis => axial
  | .climb d => ladder d

def charge : Note → ℤ
  | .climb d => degree d
  | _ => 0

def sample (r γ : ℝ) : Note → ℝ
  | .unit => 1
  | .axis => γ
  | .climb _ => r

theorem charge_abs (a : Note) : |a.charge| ≤ 1 := by
  cases a <;> simp [charge,degree]
  split <;> simp

theorem norm (a : Note) : ‖a.ink‖ ≤ 1 := by
  cases a
  · simp [ink]
  · exact norm_axial
  exact ladder_norm _

theorem simple (J : Type) [Fintype J] [DecidableEq J] (c : Bool) (a : Note) :
    Simple (group J c a.ink) := ⟨c,a.ink,a.norm,rfl⟩

theorem sample_abs (h : Setting t q w r γ) (a : Note) : |a.sample r γ| ≤ 1 := by
  cases a
  · simp [sample]
  · exact h.inside.trans (by norm_num)
  unfold sample
  rw [abs_of_pos (by linarith [h.radial] : 0 < r)]
  linarith [h.lt]

end Note

def key (J : Type) [Fintype J] [DecidableEq J] (d : Bool) := group J false (ladder d)

theorem key_simple (J : Type) [Fintype J] [DecidableEq J] (d : Bool) :
    Simple (key J d) := ⟨_,_,ladder_norm d,rfl⟩

theorem key_tr (J : Type) [Fintype J] [DecidableEq J] (d : Bool) : (key J d)ᵀ = key J (!d) := by
  rw [key,group_tr,ladder_tr];rfl

end Crown
end Plaquette
