module

public import Plaquette.PlaneStatements
public import Plaquette.ElbowShape
import Mathlib.Tactic.Choose

/-! Assemble all copy labels and their physical average into the same local kernel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096


open SpinWave
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  {G G' : Cell P I E} {v : Copy m → Fin 4 → P} {k k' : ℕ → Option ℕ} {β : ℝ}

def samples (G : Cell P I E) (v : Copy m → Fin 4 → P) (k : ℕ → Option ℕ)
    (β : ℝ) (x y : Point) (i j : Copy m) (n : ℕ) :=
  corr G (k n) β (v i) (v j) (place n x) (place n y)

def combine (Y : Point → Point → Copy m → Copy m → ℝ) : Kernel (Option (Copy m × Copy m)) :=
  fun a x y => a.elim ((Fintype.card (Copy m):ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, Y x y i j)
    (fun p => Y x y p.1 p.2)

theorem on_average {Y : Point → Point → Copy m → Copy m → ℝ}
    (h : ∀ x y, x ≠ y → ∀ i j, Tendsto (samples G v k β x y i j) atTop (𝓝 (Y x y i j))) :
    SpinWave.Local (values G v k β) id (combine Y) := by
  intro x y hxy a
  cases a with
  | some p => exact h x y hxy p.1 p.2
  | none =>
    simp only [values,combine,Option.elim_none,id,avgCorr_eq]
    exact (tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ =>
      h x y hxy i j))).const_mul _

theorem shared_local (h : ∀ x y, x ≠ y → ∀ i j, ∃ z,
    Tendsto (samples G v k β x y i j) atTop (𝓝 z) ∧
    Tendsto (samples G' v k' β x y i j) atTop (𝓝 z)) :
    ∃ W, SpinWave.Local (values G v k β) id W ∧ SpinWave.Local (values G' v k' β) id W := by
  choose! Y h₁ h₂ using h
  exact ⟨combine Y,on_average h₁,on_average h₂⟩

theorem full_local (h : ∀ x y, x ≠ y → ∀ i j, ∃ z,
    Tendsto (samples G v k β x y i j) atTop (𝓝 z)) :
    ∃ W, SpinWave.Local (values G v k β) id W := by
  choose! Y h₁ using h
  exact ⟨combine Y,on_average h₁⟩


end Result
end Plaquette
