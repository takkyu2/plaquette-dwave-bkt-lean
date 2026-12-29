module

public import Plaquette.JadeAvg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The exact finite selector for a family of linear phases. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

variable {X : Type} [AddCommGroup X] [Module ℝ X]

theorem kills {d : X →ₗ[ℝ] ℝ} (hd : d ≠ 0) : ∃ v, tone d v = -1 := by
  obtain ⟨x,hx⟩ : ∃ x, d x ≠ 0 := by
    by_contra! h
    exact hd (LinearMap.ext h)
  use (Real.pi / d x) • x
  rw [tone,map_smul,smul_eq_mul,div_mul_cancel₀ _ hx,Complex.exp_pi_mul_I]

theorem selector (S : Finset (X →ₗ[ℝ] ℝ)) :
    ∃ L : Mean X, Helps L ∧ L (tone 0) = 1 ∧ ∀ d ∈ S, d ≠ 0 → L (tone d) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.proj (R:=ℂ) (φ:=fun _ : X => ℂ) 0,fun _ hf => hf _,?_,by simp⟩
    change tone (0 : X →ₗ[ℝ] ℝ) 0 = 1
    simp [tone]
  | @insert d S _ ih =>
    obtain ⟨L,hL,h₀,h⟩ := ih
    by_cases hd : d = 0
    · exact ⟨L,hL,h₀,fun k hk hne => h _ ((mem_insert.mp hk).resolve_left (fun he =>
        hne (he.trans hd))) hne⟩
    obtain ⟨v,hv⟩ := kills hd
    refine ⟨shift v L,hL.shift v,?_,?_⟩
    · rw [stepped,h₀]
      simp [tone]
    intro k hk hne
    rw [stepped]
    rcases mem_insert.mp hk with rfl|hk
    · simp [hv]
    simp [h _ hk hne]

end Angular
end Plaquette
