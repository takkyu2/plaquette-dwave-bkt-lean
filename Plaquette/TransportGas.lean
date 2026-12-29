module

public import Plaquette.SameFund
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Only the labels present in a grouped term affect its translated value, including the normalization by a gas. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


variable [DecidableEq α] {p' u' : α → Packet n} {w' : α → ℂ}
    {f g : Finset α → Packet n} {ψ : Face n}

theorem piece_fixed (h : ∀ x ∈ A, w' x = w x) (G : Contact α) (B : Finset α) :
    piece G w' B A = piece G w B A := by
  apply mob_congr
  intro U hu
  rw [quotGas,quotGas,gas_congr (u:=w') (v:=w) (D:=U) (fun _ hx => h _ (hu hx)) G,
    gas_congr (u:=w') (v:=w) (D:=U\B) (fun _ hx => h _ (hu (sdiff_subset hx))) G]

omit [DecidableEq α] in
theorem transport_input (h : ∀ x ∈ A, p' x = shiftBy ψ (p x)) (j k : ℕ) (L : α → Label n) :
    input j k L p' A = shiftBy ψ (input j k L p A) := by
  change roll j k _ = shiftBy ψ (roll j k _)
  rw [← shift_roll]
  congr 1
  unfold term
  split
  · rw [map_prod]; exact prod_congr rfl h
  rw [map_zero]

theorem transport_survivors (hp : ∀ x ∈ A, p' x = shiftBy ψ (p x))
    (hu : ∀ x ∈ A, u' x = shiftBy ψ (u x)) (j k : ℕ) (L : α → Label n) :
    survivors j k L p' u' A = shiftBy ψ (survivors j k L p u A) := by
  unfold survivors renew
  rw [map_mul,map_prod]
  exact congrArg₂ (· * ·) (prod_congr rfl (fun _ hx => hu _ (solo_sub _ _ hx)))
    (transport_input (fun _ hx => hp _ (rest_sub _ _ hx)) j k L)

theorem transport_higher (hf : ∀ U ⊆ A, g U = shiftBy ψ (f U))
    (hw : ∀ x ∈ A, w' x = w x) (G : Contact α) (D : Finset α) :
    higher G D w' g A = shiftBy ψ (higher G D w f A) := by
  unfold higher fuse
  rw [map_sum]
  refine sum_congr rfl fun U hu => ?_
  rw [map_sum]
  refine sum_congr rfl fun V hv => ?_
  have he := piece_fixed (A:=V) (w':=w') (w:=w)
    (fun _ hx => hw _ (mem_powerset.mp hv hx)) G (fringe G D U)
  simp only [apply_ite (shiftBy ψ),map_smul,map_zero,he,hf _ (mem_powerset.mp hu)]

end Coarse
end Plaquette
