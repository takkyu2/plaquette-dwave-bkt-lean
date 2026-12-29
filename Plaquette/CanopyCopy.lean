module

public import Plaquette.Infrared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Copying all components of a vector of potentials at a common cut. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


abbrev Field (B : Type) (n d : ℕ) := B → Grid n d → ℝ

def energy (f : Field B n d) := ∑ i, dir (f i) (f i)

def copy (a : Fin n) (b : Cycle d) (f : Field B n d) (r : Bool) : Field B n d :=
  fun i => duplicate a b (f i) r

def gap (a : Fin n) (b : Cycle d) (f : Field B n d) :=
  ∑ i, ∑ p, jump a b (f i) p ^ 2

theorem doubled (a : Fin n) (b : Cycle d) (f : Field B n d) :
    energy f = (energy (copy a b f false) + energy (copy a b f true)) / 2 + gap a b f := by
  simp only [energy,gap,copy,← Finset.sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  exact fun i _ => dir_average a b (f i)

theorem energy_const (c : B → ℝ) : energy (n := n) (d := d) (fun i _ => c i) = 0 := by
  simp [energy,dir,bondAt]

theorem gap_pos {f : Field B n d} {i : B} {a : Fin n} {x : Grid n d}
    (h : f i (step a x) ≠ f i x) : ∃ b, 0 < gap a b f := by
  obtain ⟨b,hb⟩ := locate_jump h
  exact ⟨b,sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ⟨i,mem_univ _,hb⟩⟩

end Canopy
end Crystal
end Plaquette
