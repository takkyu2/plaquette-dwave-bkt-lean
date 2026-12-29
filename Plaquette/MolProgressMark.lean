module

public import Plaquette.MolProgressAct
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A marked endpoint sees a fixed activation throughout the matching family. -/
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

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

omit [DecidableEq E] [DecidableEq O] in
theorem Regular.strike (hP : Regular P J O δ R σ) (hd : Disjoint A T)
    (hQ : Controlled (plate L) T Z r Q) (hc : Session P G L F A T I Q t C b s)
    (hv : v ∈ T) (i : Tag J) (a : Note) {α : Finset E → Bool} (hα : ∀ U ⊆ I, α U = α ∅) :
    Session P G L F A T I Q t (fun U => plant L v (P.moveCell i a (α U))*C U)
      (3*b) (update P F s v i) := by
  obtain ⟨Y,X,x,hy,hb,hx,he,hp,ht⟩ := hc
  let B := plant L v (P.moveCell i a (α ∅))
  have hh := P.move_here L v i a (α ∅)
  have hi : Here (plate L) T B := hh.more (singleton_subset_iff.mpr hv)
  have hn : spent Q B ≤ 3 := hQ.action v B hh (hP.move_cost ..)
  refine ⟨B*Y,X,x,hi.mul hy,?_,hx,?_,?_,ht⟩
  · have hb' := (spent_mul Q B Y).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  · intro W hw
    dsimp only
    have hh' := ((hx W hw).mul (start_within P L F A)).here.pass hi.away hd
    rw [hα W hw]
    change B * C W = _
    rw [he W hw,join,join,← Matrix.mul_assoc,← hh'.eq,Matrix.mul_assoc]
  intro u hu W hw
  have hne : u ≠ v := by rintro rfl; exact disjoint_left.mp hd hu hv
  rw [update,ite_eq_right hne]
  exact hp _ hu _ hw

omit [DecidableEq E] [DecidableEq O] in
theorem Regular.pulse (hP : Regular P J O δ R σ) (hd : Disjoint A T)
    (hQ : Controlled (plate L) T Z r Q) (hc : Session P G L F A T I Q t C b s)
    (hv : v ∈ A ∪ T) (i : Tag J) (a : Note) {α : Finset E → Bool}
    (hs : localSwitch I G v α) (hα : v ∈ T → ∀ U ⊆ I, α U = α ∅) :
    Session P G L F A T I Q t (fun U => plant L v (P.moveCell i a (α U))*C U)
      (3*b) (update P F s v i) := by
  rcases mem_union.mp hv with hv|hv
  · exact hP.touch hd hc hv i a hs
  exact hP.strike hd hQ hc hv i a (hα hv)

end Cellar.Wire
end Mol
end Plaquette
