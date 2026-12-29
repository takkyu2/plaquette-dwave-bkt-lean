module

public import Plaquette.FrameRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Insert a normalized physical boundary plane on the left of the cut. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Surface.Phase Filter Topology
namespace Layer

open Flow (length length_pos)
variable (a : Fin n) (b : Cycle d)




def flatWeight (a : Fin n) (d : ℕ) : Crystal.Slice a d → ℝ := fun _ => (length d^(n-1))⁻¹

theorem weight_pos (v : Crystal.Slice a d) : 0 ≤ flatWeight a d v := by
  have hp := length_pos d; unfold flatWeight; positivity

theorem weight_total (d : ℕ) : ∑ v, flatWeight a d v = 1 := by
  simp only [flatWeight,sum_const,nsmul_eq_mul,card_univ,count_slices]
  exact mul_inv_cancel₀ (pow_pos (length_pos d) (n-1)).ne'

theorem weight_square (d : ℕ) : ∑ v, flatWeight a d v ^ 2 = (length d^(n-1))⁻¹ := by
  simp only [flatWeight,sum_const,nsmul_eq_mul,card_univ,count_slices]
  have hp := length_pos d
  field_simp

def lhs (b : Cycle d) (c : Bool) := ahead b (bank d c)
def rhs (b : Cycle d) (c : Bool) := Crystal.back b (bank d c)

theorem face_match (c : Bool) :
    SameSum (Surface.rim d) (plane a (lhs b c) ∘ cells a b false)
      (seamWeight c (flatWeight a d)) := by
  have ha : Function.Injective (ahead b) := fun _ _ hi =>
    Sum.inl.inj (halves_inj b (a₁ := .inl _) (a₂ := .inl _) hi)
  intro f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (s := (univ : Finset Bool))]
  simp only [plane,Pi.smul_apply,smul_eq_mul,Function.comp_apply,sheetAt,lhs,cells,cell_ax,
    Bool.false_eq_true,ite_false,ha.eq_iff,seamWeight,flatWeight,Surface.rim,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

def beam (a : Fin n) (d M : ℕ) (g : ℝ) (N j : ℕ) (c : Bool) :=
  ray (seats (d := d) a M) g N j (flatWeight a d) c

theorem beam_active (hg : 0 < g) (β : ℝ) (M N j : ℕ) (c : Bool) :
    Active a b M N j g β (plane a (lhs b c)) (beam a d M g N j c) :=
  ray_action (seats a M) _ _ _ β hg _ c (face_match a b c)

theorem beam_charges (hg : 0 < g) (hM : 0 < M) (hN : 0 < N)
    {j : ℕ} (hj : 0 < j) {u : ℝ} (hχ : chi M N g / (length d)^(n-1) ≤ 0.000011*u^2) :
    Charges (beam a d M g N j false) (beam a d M g N j true) u := by
  apply ray_charges _ (seats_inj _) hg hM hN hj
  rw [weight_square,← div_eq_mul_inv]
  exact hχ

theorem beam_bridge (g β : ℝ) (M N j : ℕ) :
    Bridge (countAll _ N j) (countNear _ N j) (base a b g β M N j)
      (beam a d M g N j false) (beam a d M g N j true) :=
  Phase.bridge _ _ _ _ _ _ _ _ _
end Layer


end Crystal
end Plaquette
