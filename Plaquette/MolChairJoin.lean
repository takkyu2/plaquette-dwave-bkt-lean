module

public import Plaquette.MolChairPlant
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Product structure for a real word at each free cell and one complex marked word. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

def join (L : Seating V J ρ) (A : Finset V) (X : V → Sq (Room J)) (Y : CM (Fock ρ)) :=
  pack A (fun v => plant L v (X v)) * Y

omit [DecidableEq V]
theorem Within.mul (hx : Within L A X) (hw : Within L A W) :
    Within L A (fun v => X v * W v) := by
  intro v hv
  rw [map_mul]
  exact (hx v hv).mul (hw v hv)

theorem Within.join (hx : Within L A X) (hw : Within L A W) (hy : Away (plate L) T Y)
    (hd : Disjoint A T) (Z : CM (Fock ρ)) :
    Wire.join L A X Y * Wire.join L A W Z = Wire.join L A (fun v => X v * W v) (Y*Z) := by
  unfold Wire.join
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Y,← (hw.here.pass hy hd).eq,
    ← Matrix.mul_assoc,hx.separate.mul hw.separate (fun i hi j hj he =>
      (hx i hi).pass (hw j hj).away (by simp [he])),Matrix.mul_assoc]
  simp only [map_mul]

theorem Within.one (L : Seating V J ρ) (A : Finset V) : Within L A (fun _ => 1) := by
  intro v _
  rw [map_one]
  exact Here.same _ _

theorem exp_pack {α : Type} {s : Finset α} {f : α → CM κ} (h : Separate s f) :
    exp (∑ i ∈ s, f i) = pack s (fun i => exp (f i)) := by
  classical
  have he : Separate s (fun i => exp (f i)) :=
    fun _ hx _ hy ne => (h hx hy ne).exp_left.exp_right
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,Matrix.exp_add_of_commute _ _ (Commute.sum_right _ _ _ fun j hj =>
      h (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl;contradiction)),he.insert_head hi,
      ih (h.mono (subset_insert ..)) (he.mono (subset_insert ..))]

theorem Within.evolve (hx : Within L A X) (hy : Here (plate L) T Y) (hd : Disjoint A T) (t : ℝ) :
    exp (t • ((∑ v ∈ A, plant L v (X v)) + Y)) =
      Wire.join L A (fun v => waitFor (X v) t) (exp (t • Y)) := by
  rw [smul_add,smul_sum,Matrix.exp_add_of_commute _ _ ?_,exp_pack,Wire.join]
  · simp only [waitFor,plant_exp,map_smul]
  · exact fun _ hv _ hu hn => ((hx.separate hv hu hn).smul_left _).smul_right _
  exact ((Here.sum _ fun v hv => ((hx v hv).more
    (singleton_subset_iff.mpr hv)).scale _).pass (hy.scale t).away hd)

end Cellar.Wire
end Mol
end Plaquette
