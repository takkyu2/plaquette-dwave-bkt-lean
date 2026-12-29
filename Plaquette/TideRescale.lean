module

public import Plaquette.TideConstant
public import Plaquette.TideAssembly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The mean and reflection rules of an attenuated physical probe. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
namespace Tide
open Crystal Crystal.Canopy
open Crystal.Flow (length length_pos)
set_option synthInstance.maxSize 4096
variable {g β u w b V : ℝ} {n d R m : ℕ}

variable {T X κ α : Type} [Fintype T] [Fintype X] [Fintype κ]
    {r : T → T} {U : Rose.Pair T} {ρ : α → α} {F : X × T → Duo κ α}

omit [Fintype T] in
theorem attenuate_flip (h : Rose.Flip r U) : Rose.Flip r (attenuate U) := by
  exact ⟨fun i => by rw [attenuate,attenuate,h.1,mul_neg],
    fun i => by rw [attenuate,attenuate,h.2]⟩

omit [Fintype T] in
theorem attenuate_swap {c : T → ℝ}
    (h : ∀ b i, U (!b) i = c i * U b i) (b : Bool) (i : T) :
    attenuate U (!b) i = c i * attenuate U b i := by
  rw [attenuate,attenuate,h,mul_left_comm]

omit [Fintype κ] in
theorem attenuate_parity {f : X → ℝ} {b : Bool} {c : ℝ}
    (h : Parity ρ F (Rose.line U f b) c) :
    Parity ρ F (Rose.line (attenuate U) f b) c := by
  intro y hy
  have he : ∀ i, Rose.line (attenuate U) f b i = amplitude * Rose.line U f b i :=
    fun i => mul_assoc _ _ _
  simp only [he,mul_smul,← Finset.smul_sum]
  rw [h y hy,smul_comm amplitude]

variable [DecidableEq T] {φ : Rose.Form (Grid n d × T)}

theorem attenuate_signal (φ : Rose.Form (Grid n d × T)) (U : Rose.Pair T) :
    Rose.signal φ (attenuate U) = amplitude^2 * Rose.signal φ U := by
  have he : Rose.flatLine n d (attenuate U) false = amplitude • Rose.flatLine n d U false :=
    funext fun i => mul_assoc _ _ _
  rw [Rose.signal,Rose.signal,he,map_smul,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem Budget.signal (h : Budget n d u g β R m w)
    (hs : 0.0007 ≤ Rose.signal φ U) :
    threshold + 3*(1*w) ≤ Rose.signal φ (attenuate U) := by
  rw [attenuate_signal,threshold,amplitude]
  linarith only [hs,h.tiny]

end Tide
end Surface
end Plaquette
