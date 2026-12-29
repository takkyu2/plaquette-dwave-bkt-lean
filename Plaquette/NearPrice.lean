module

public import Plaquette.PressCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The near support term occupies a bounded number of old squares, even at the next scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
def lossZone (D : Background n) :=
  (D.faults.card:ℝ) * (2*(D.radius:ℝ)+3)^2

def nearby (D : Background n) (j : ℕ) (m : Label n → ℝ) (X : Label n) :=
  if D.remote j X then 0 else m X

theorem near_total {m : Label n → ℝ} (a : LocalSum j (labels n j) id m M)
    (D : Background n) (hr : spanR j ≤ side n) :
    ∑ X ∈ labels n j, D.nearby j m X ≤ D.lossZone * M := by
  have h₀ : ∑ X ∈ labels n j, D.nearby j m X =
      ∑ X ∈ labels n j with ¬ D.remote j X, m X := by simp [sum_filter,nearby]
  rw [h₀]
  refine le_trans (b:=∑ o ∈ D.faults, ∑ X ∈ around (labels n j) id
    (D.radius * spanR j) o, m X) ?_ ?_
  · refine cover_sum (fun _ _ _ ha => a.nonneg _ (mem_around.mp ha).1) ?_
    intro X hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    unfold remote Far at h₂
    push Not at h₂
    obtain ⟨x,hx,y,hy,he⟩ := h₂
    exact ⟨y,hy,mem_around.mpr ⟨h₁,x,hx,by rw [reverse_dist]; exact he⟩⟩
  rw [lossZone,mul_assoc,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun o _ => a.radius hr (by rw [Nat.cast_mul]; exact le_rfl) o

theorem lossZone_pos (D : Background n) : 0 ≤ D.lossZone := by
  unfold lossZone; positivity

theorem near_local {m : Label n → ℝ} (a : LocalSum j (labels n j) id m M)
    (D : Background n) (hr : spanR j ≤ side n) (k : ℕ) :
    LocalSum k (labels n j) id (D.nearby j m) (D.lossZone*M) := by
  have hn (X : Label n) (hx : X ∈ labels n j) : 0 ≤ D.nearby j m X := by
    rw [nearby]; split
    · exact le_rfl
    exact a.nonneg _ hx
  refine ⟨mul_nonneg D.lossZone_pos a.base,hn,fun o => ?_⟩
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ hx _ => hn _ hx))
    (near_total a D hr)
end Background

end Coarse
end Plaquette
