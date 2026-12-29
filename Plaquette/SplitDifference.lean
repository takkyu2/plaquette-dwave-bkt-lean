module

public import Plaquette.EdgePacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Regrouping a signed sum along a matching. Complementary factors need not be positive or nonzero. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads

variable {E : Type} [DecidableEq E] {A I : Finset E} {F : Finset E → ℂ}

theorem mob_split (h : Disjoint A I) (F : Finset E → ℂ) :
    mob F (A ∪ I) = mob (fun D => mob (fun T => F (D ∪ T)) I) A := by
  induction A using Finset.induction_on generalizing F with
  | empty => simp
  | @insert e A he ih =>
    obtain ⟨hi,hd⟩ := disjoint_insert_left.mp h
    rw [insert_union,mob_insert _ (by simp [hi,he]),mob_insert _ he,ih hd,ih hd]
    simp only [insert_union]

omit [DecidableEq E] in
theorem mob_le {M : ℝ} (h : ∀ D ⊆ A, ‖F D‖ ≤ M) :
    ‖mob F A‖ ≤ 2^A.card * M := by
  apply le_trans (norm_sum_le ..)
  calc
    _ ≤ ∑ _ ∈ A.powerset, M :=
      sum_le_sum fun D hD => by simpa [norm_mul] using h D (mem_powerset.mp hD)
    _ = _ := by simp

omit [DecidableEq E] in
theorem mob_sum {T : Type} (s : Finset T) (A : Finset E) (F : T → Finset E → ℂ) :
    mob (fun D => ∑ t ∈ s, F t D) A = ∑ t ∈ s, mob (F t) A := by
  simp only [mob,mul_sum]
  exact sum_comm

omit [DecidableEq E] in
theorem mob_cross {T : Type} (s : Finset T) (A : Finset E)
    (F : Finset E → Finset T → ℂ) :
    mob (fun D => mob (F D) s) A = mob (fun U => mob (fun D => F D U) A) s := by
  simp only [mob,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem along (hh : I ⊆ A) {M : ℝ}
    (h : ∀ D ⊆ A \ I, ‖mob (fun T => F (D ∪ T)) I‖ ≤ M) :
    ‖mob F A‖ ≤ 2^(A \ I).card * M := by
  have hs := mob_split (A:=A \ I) (I:=I) disjoint_sdiff.symm F
  rw [sdiff_union_of_subset hh] at hs
  rw [hs]
  exact mob_le h

theorem difference_prod (I : Finset E) (a b : E → ℂ) (c : ℂ) :
    mob (fun T => c * (∏ e ∈ T, a e) * ∏ e ∈ I \ T, b e) I =
      c * ∏ e ∈ I, (a e - b e) := by
  rw [← toggle b a I]
  simp only [correction,pad,mob,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem along_prod {T : Type} (s : Finset T)
    (hI : I ⊆ A) {B : ℝ}
    (c : Finset E → T → ℂ) (a b : Finset E → T → E → ℂ)
    (h : ∀ D ⊆ A \ I, ∀ U ⊆ I, F (D ∪ U) =
      ∑ i ∈ s, c D i * (∏ e ∈ U, a D i e) * ∏ e ∈ I \ U, b D i e)
    (hb : ∀ D ⊆ A \ I, ∑ i ∈ s, ‖c D i‖ * ∏ e ∈ I, ‖a D i e - b D i e‖ ≤ B) :
    ‖mob F A‖ ≤ 2^(A \ I).card * B := by
  apply along hI
  intro D hD
  rw [mob_congr (h D hD),mob_sum s I
    (fun i U => c D i * (∏ e ∈ U, a D i e) * ∏ e ∈ I \ U, b D i e)]
  simp only [difference_prod]
  exact (norm_sum_le ..).trans (by simpa only [norm_mul,norm_prod] using hb D hD)

end Beads
end Plaquette
