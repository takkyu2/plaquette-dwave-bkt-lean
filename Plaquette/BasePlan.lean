module

public import Plaquette.AverageRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The homogeneous plan. Its one-input residue is independent of the running coefficient. -/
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

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


def family (j : ℕ) (F : Batch n) (t : ℂ) := F + stripe j t

def alloc (j k : ℕ) (F : Batch n) (t : ℂ) (X : Label n) (o : Site n) :=
  project (roll j k (F X)) o + stripe k t X

def basic (j k : ℕ) (F : Batch n) (t : ℂ) : Plan n where
  source := family j F t
  scalar X := fixed (roll j k (family j F t X))
  give X o := share X • alloc j k F t X o

def smallRest (j k : ℕ) (F : Batch n) (X : Label n) :=
  average X (residual (roll j k (F X)))

def save (j k : ℕ) (F : Batch n) (X : Label n) :=
  if tiles j X ≤ 1 then smallRest j k F X else roll j k (F X)

theorem mode_fixed (j k : ℕ) (X : Label n) (t : ℂ) :
    withoutOne (roll j k (stripe j t X)) = stripe k t X := by
  by_cases hx : ∃ o, X = {o}
  · obtain ⟨o,rfl⟩ := hx
    rw [stripe,stripe,single_value,single_value,roll,mode,mode,map_smul,
      without_smul,marginal_shift]
  simp [stripe,single_nil _ hx,roll,withoutOne,fixed,act]

theorem basic_left (k : ℕ) (F : Batch n) (t : ℂ) (hx : X ∈ labels n j) :
    (basic j k F t).left j k X = save j k F X := by
  have hx' := (mem_labels.mp hx).1
  by_cases ht : tiles j X ≤ 1
  · rw [save,ite_eq_left ht,Plan.left,Plan.cash,ite_eq_left ht]
    change withoutOne (roll j k (family j F t X)) -
      ∑ o, funded j (fun X o => share X • alloc j k F t X o) X o = _
    rw [average_fund ht (alloc j k F t),family,Pi.add_apply,roll,map_add,without_add,
      ← roll,← roll,mode_fixed]
    unfold smallRest
    change _ - average X (fun o => project (roll j k (F X)) o + stripe k t X) =
      average X (fun o => withoutOne (roll j k (F X)) - project (roll j k (F X)) o)
    have ha (v : Site n → Packet n) (P : Packet n) :
        average X (fun o => v o + P) = average X v + P := by
      conv_rhs => arg 2; rw [← average_const hx' P]
      simp only [average,smul_add,sum_add_distrib]
    rw [ha,average_sub,average_const hx']
    abel
  have he : ¬ ∃ o, X = {o} := by rintro ⟨o,rfl⟩; exact ht (valid_self j o).1
  simp [Plan.left,Plan.cash,funded,valid,save,ht,basic,family,stripe,single_nil _ he]

end Coarse
end Plaquette
