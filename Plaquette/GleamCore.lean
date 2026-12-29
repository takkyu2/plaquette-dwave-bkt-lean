module

public import Plaquette.GleamLattice
public import Plaquette.SpecDimer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Cell charges of the two-molecule Hamiltonian. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

section
variable {X : Type} {A B : Matrix X X ℝ} {v : X → ℝ} {p : ℝ}
theorem Shift.neg (h : Shift v A p) : Shift v (-A) p := by
  simpa only [neg_one_smul] using h.smul (-1)
theorem Shift.sub (h : Shift v A p) (k : Shift v B p) : Shift v (A-B) p := by
  rw [sub_eq_add_neg]; exact h.add k.neg
end

namespace Mol.Dimer.LightGauge
open Crystal Tensor Matrix NormedSpace
open scoped Plaquette.Seven
open Gleam (ramp)
open Crystal.Flow (length)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
variable {n d : ℕ} {g β ξ ζ : ℝ}
variable (f : Grid n d → ℝ)
def value (f : Grid n d → ℝ) (y : Sites n d) := f y.1.1

theorem number_free (u : Index n d) (o : Orb) :
    Shift (charge (value f)) (Spec.number (u,o)) 0 := number_shift _ _

theorem count_free (u : Index n d) (i : Fin 7) :
    Shift (charge (value f)) (Spec.Dimer.countAt u i) 0 :=
  (number_free _ _ _).add (number_free _ _ _)

theorem local_free (u : Index n d) : Shift (charge (value f)) (Spec.Dimer.onsite u) 0 := by
  refine Shift.sum fun i _ => Shift.sub (Shift.smul ?_ _) (count_free f u i)
  simpa only [add_zero] using (number_free f u (Spec.Dimer.slot i false)).mul
    (number_free f u (Spec.Dimer.slot i true))

theorem line_free (u : Index n d) (i j : Fin 7) :
    Shift (charge (value f)) (Spec.Dimer.line u i j) 0 := by
  apply Shift.neg
  apply Shift.both
  refine Shift.sum fun b _ => ?_
  have hx (o p : Orb) : Shift (charge (value f)) (Plaquette.hop order (u,o) (u,p)) 0 := by
    simpa only [value,sub_self] using hop_shift order (value f) (u,o) (u,p)
  exact hx _ _

theorem core_free (u : Index n d) (U D μ t α : ℝ) :
    Shift (charge (value f)) (Spec.Dimer.core U D μ t α u) 0 := by
  have T := line_free f u
  have N := count_free f u
  have ha := ((T 0 4).add (T 1 4)).add ((T 2 5).add (T 3 5))
  have hb := ((T 0 6).add (T 1 6)).add ((T 2 6).add (T 3 6))
  have hc := ((T 0 1).sub (T 2 3)).smul D
  have hd := (((N 0).add (N 1)).sub ((N 2).add (N 3))).smul μ
  have he := ((N 4).sub (N 5)).smul α
  exact ((local_free f u).smul (U/2)).add
    (((ha.add (hb.smul t)).add (((hc.add hd).add he).smul (if u.2 then -1 else 1))).smul _)

end Mol.Dimer.LightGauge
end Plaquette
