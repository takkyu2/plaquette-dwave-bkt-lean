module

public import Plaquette.SameAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Independence of the root allocation from the chosen lift, also when the total input has charged terms. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ} {z : Tagged n}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
variable (a : D.lifted s j X ψ) (c : D.lifted s j X φ)
include a c

theorem lifted.project (ho : o ∈ X) (P : Packet n) :
    shiftBy ψ (Test.project P o) = shiftBy φ (Test.project P o) := by
  have u := a.same c ho false
  have v := a.same c ho true
  simp only [Test.project,Test.cross,map_add,map_smul,map_sub,u.pulse,v.pulse,
    (u.add v).pulse,(u.sub v).pulse]

theorem lifted.stripe (k : ℕ) (t : ℂ) :
    shiftBy ψ (Coarse.stripe k t X) = shiftBy φ (Coarse.stripe k t X) := by
  by_cases hx : ∃ v, X = {v}
  · obtain ⟨o,rfl⟩ := hx
    simp only [Coarse.stripe,single_value,mode,marginal,axis,map_smul,map_add,
      (a.same c (mem_singleton_self o) false).pulse,
      (a.same c (mem_singleton_self o) true).pulse]
  simp [Coarse.stripe,single_nil _ hx]

theorem lifted.give (ho : o ∈ X) (k : ℕ) (F : Batch n) (t : ℂ) :
    shiftBy ψ ((basic j k F t).give X o) = shiftBy φ ((basic j k F t).give X o) := by
  simp only [basic,alloc,map_smul,map_add,a.project c ho,a.stripe c k t]

end Background

end Coarse
end Plaquette
