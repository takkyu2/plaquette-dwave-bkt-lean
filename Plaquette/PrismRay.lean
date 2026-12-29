module

public import Plaquette.SevenWindow
public import Plaquette.SevenProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Unnormalised odd orbital ladders without square roots.
Two positive spectral shifts, measured in units of the strong hopping. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def tip (a d : Bool) : Fin 7 :=
  if a then (if d then 3 else 2) else (if d then 1 else 0)

noncomputable def difference (j : Bool) (b : Bool) :=
  (up (slot (tip j false) b)).add ((up (slot (tip j true) b)).times (-1))

noncomputable def takeOut (j : Bool) (b : Bool) :=
  (down (slot (tip j false) b)).add ((down (slot (tip j true) b)).times (-1))

noncomputable def F (j b : Bool) : Op Orb := (difference j b).mat

theorem raise_eq (j b : Bool) :
    F j b = create Fin.val (slot (tip j false) b) - create Fin.val (slot (tip j true) b) := by
  simp [F,difference,Rule.add,Rule.times,up,sub_eq_add_neg]

theorem lower_eq (j b : Bool) : (takeOut j b).mat = (F j b)ᵀ := by
  simp [takeOut,Rule.add,Rule.times,down,raise_eq,sub_eq_add_neg]

theorem F_cap (j b : Bool) : Bound (F j b) 2 := by
  rw [raise_eq,sub_eq_add_neg]
  exact ((create_bound Fin.val _).add (create_bound Fin.val _).neg).mono (by norm_num)

theorem raise_shift (j b t : Bool) :
    Shift (nSpin t) (F j b) (if b = t then 1 else 0) := by
  have k (i : Fin 7) := create_shift Fin.val (oneSpin t) (slot i b)
  simp only [spin_at] at k
  rw [raise_eq,sub_eq_add_neg,← neg_one_smul ℝ]
  exact (k _).add ((k _).smul _)

abbrev Mark := Bool × Fin 3
def src (m : Mark) : ℕ := if m.2 = 2 then 4 else 3
def electrons (m : Mark) (t : Bool) : ℕ := if t then 3 else if m.2 = 1 then 2 else 4
noncomputable def ray (m : Mark) : Rule :=
  if m.2 = 2 then takeOut (!m.1) true
  else if m.2 = 1 then takeOut m.1 false
  else difference m.1 false

theorem ray_bound (m : Mark) : Bound (ray m).mat 2 := by
  unfold ray
  split
  · rw [lower_eq]; exact (F_cap _ _).transpose
  · split
    · rw [lower_eq]; exact (F_cap _ _).transpose
    · exact F_cap _ _

theorem ray_shift (m : Mark) (t : Bool) :
    Shift (nSpin t) (ray m).mat ((electrons m t:ℝ) - (src m:ℝ)) := by
  unfold ray
  split
  · rename_i e
    rw [lower_eq]
    have u := (raise_shift (!m.1) true t).transpose
    cases t <;> norm_num [electrons,src,e] at * <;> exact u
  · rename_i g
    split
    · rename_i e
      rw [lower_eq]
      have u := (raise_shift m.1 false t).transpose
      cases t <;> norm_num [electrons,src,e] at * <;> exact u
    · rename_i e
      have u := raise_shift m.1 false t
      cases t <;> norm_num [electrons,src,e,g] at * <;> exact u

end Prism

end Seven
end Plaquette
