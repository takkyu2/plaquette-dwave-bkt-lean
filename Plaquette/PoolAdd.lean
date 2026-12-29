module

public import Plaquette.Pool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local sums add directly, with no loss for overlapping supports of different species. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

theorem layout_join (a : Layout F.gate F.label F.list F.value)
    (b : Layout G.gate G.label G.list G.value) :
    Layout (F.join G).gate (F.join G).label (F.join G).list (F.join G).value := by
  constructor
  · rintro (i|i) h
    · exact a.allowed i (by simpa [join] using h)
    exact b.allowed i (by simpa [join] using h)
  · rintro (i|i) h
    · exact a.site i (by simpa [join] using h)
    exact b.site i (by simpa [join] using h)
  rintro (i|i) hi (j|j) hj ht
  · exact a.close i (by simpa [join] using hi) j (by simpa [join] using hj) ht
  · exact False.elim ht
  · exact False.elim ht
  exact b.close i (by simpa [join] using hi) j (by simpa [join] using hj) ht

theorem disjoint_join (g : F.Plain ∨ G.Plain)
    (a : Exclusive F.gate F.list F.value) (b : Exclusive G.gate G.list G.value) :
    Exclusive (F.join G).gate (F.join G).list (F.join G).value := by
  have hh (i : α) (hi : i ∈ F.list) (j : β) (hj : j ∈ G.list) (x : Site n)
      (u : (F.value i).2 x ≠ 0) (v : (G.value j).2 x ≠ 0) : False := by
    rcases g with hf|hg
    · exact u (by rw [hf i hi]; rfl)
    exact v (by rw [hg j hj];rfl)
  rintro (i|i) hi (j|j) hj x u v
  · exact a i (by simpa [join] using hi) j (by simpa [join] using hj) x u v
  · exact False.elim (hh i (by simpa [join] using hi) j (by simpa [join] using hj) x u v)
  · exact False.elim (hh j (by simpa [join] using hj) i (by simpa [join] using hi) x v u)
  exact b i (by simpa [join] using hi) j (by simpa [join] using hj) x u v

theorem Safe.join (hf : F.Safe a s z p) (hg : G.Safe a s z q) (h : F.Plain ∨ G.Plain) :
    (F.join G).Safe a s z (p+q) := by
  refine ⟨layout_join hf.layout hg.layout,disjoint_join h hf.distinct hg.distinct,?_,
    add_nonneg hf.budget.base hg.budget.base,?_,?_⟩
  · rintro (i|j) hi
    · exact hf.rank i (by simpa [Pool.join] using hi)
    exact hg.rank j (by simpa [Pool.join] using hi)
  · rintro (i|j) hi
    · exact hf.budget.nonneg i (by simpa [Pool.join] using hi)
    exact hg.budget.nonneg j (by simpa [Pool.join] using hi)
  intro x
  have he := add_le_add (hf.budget.bound x) (hg.budget.bound x)
  rw [around,sum_filter,show (F.join G).list = F.list.disjSum G.list from rfl,sum_disjSum]
  rw [around,sum_filter,around,sum_filter] at he
  exact he

end Pool

end Seed
end Plaquette
