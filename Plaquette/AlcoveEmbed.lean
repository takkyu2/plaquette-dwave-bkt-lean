module

public import Plaquette.AlcoveKets
public import Plaquette.CrestTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Charge shifts survive the signed fermion reordering and any amplified representation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo
namespace Alcove
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {l : Levels} {U d β r : ℝ} {j k : ℤ}

open scoped Kronecker
open Charge.Ladder Wedge
variable (v : Orb ↪ ι) (f : Amplify (Fock ι) τ)

theorem embed_shift {A : Op Orb} {z : ℝ} (h : Shift (charge ones) A z) :
    Shift (charge fun _ => 1) (embed v A) z := by
  let e := join (splitModes v)
  intro i j
  obtain ⟨⟨s,u⟩,rfl⟩ := e.perm.surjective i
  obtain ⟨⟨t,w⟩,rfl⟩ := e.perm.surjective j
  change e.conjugate (A ⊗ₖ (1 : Op (Outside v))) _ _ ≠ 0 → _
  rw [Signed.entry,kronecker_apply,Matrix.one_apply]
  intro hn
  have hh := right_ne_zero_of_mul hn
  have hu : u = w := by
    by_contra he
    exact hh (by rw [ite_eq_right he,mul_zero])
  subst w
  have hx := h s t (left_ne_zero_of_mul hh)
  have ht (a : Fock Orb) : charge (fun _ => 1) (e.perm (a,u)) = (a.card:ℝ)+u.card := by
    change charge (fun _ => 1) ((a.disjSum u).map (splitModes v).toEmbedding) = _
    simp [charge]
  rw [ht,ht,add_sub_add_right_eq_sub,← charge_one,← charge_one t]
  exact hx

def slice (f : Amplify (Fock ι) τ) (j : ℤ) := f.op (panel ι j)

theorem slice_proj (j : ℤ) : Projection (slice f j) :=
  f.proj ⟨panel_symm _ _,panel_sq _ _⟩

theorem local_move {A : Op Orb} (h : Shift (charge ones) A (k:ℝ)) (j : ℤ) :
    ambient v f A * slice f j = slice f (j+k) * ambient v f A := by
  rw [ambient,AlgHom.comp_apply,slice,slice,← map_mul,← map_mul,panel_move (embed_shift v h)]

theorem drop_move (l : Levels) (i : Fock Orb) (j : ℤ) :
    ambient v f (drop l i) * slice f j =
      slice f (j+(2-i.card)) * ambient v f (drop l i) :=
  local_move v f (drop_shift l i) j

end Alcove
end Plaquette
