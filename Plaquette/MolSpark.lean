module

public import Plaquette.MolTuningCell
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The autonomous vertex conserves its full electron number. -/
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

variable {B₀ : Tag J → Rep κ} {i j : Tag J} {k : ℤ} {p : ℕ}

def localN (B : Tag J → Rep κ) := ∑ i, N (B i)

variable (hb : Back B₀)
section
include hb
omit [DecidableEq J]
theorem localN_one (i : Tag J) (A : Op Orb) :
    lie (localN B₀) ((B₀ i).atSite A) = (B₀ i).atSite (lie numberOp A) := by
  rw [localN,lie_one i _ (fun j hj => (hb hj).left num_even _)]
  exact lie_map _ _ _

theorem localN_base (l : Levels) (U d : ℝ) :
    lie (localN B₀) (core B₀ l U d) = 0 := by
  have hx : lie numberOp (base l U d) = 0 := by
    rw [lie,bracket (base_shift l U d),zero_smul,add_zero,sub_self]
  simp only [core,lie_last,localN_one hb,hx,map_zero,sum_const_zero]

theorem localN_shaft (i j : Tag J) (x : Channel) (t u : Bool) :
    lie (localN B₀) (shaft (B₀ i) (B₀ j) x t u) =
      (polarity t + polarity u) • shaft (B₀ i) (B₀ j) x t u := by
  have h (D : Rep κ) (s : Bool) : lie numberOp (Mol.field D x s) =
      polarity s • Mol.field D x s := by
    simp only [Mol.field,arm_eq,lie_sub,count_act,smul_sub]
  rw [shaft,lie_smul,lie_mul,localN_one hb,localN_one hb,h,h,map_smul,map_smul,
    Matrix.smul_mul,Matrix.mul_smul,← add_smul,smul_comm]

theorem localN_hop (i j : Tag J) :
    lie (localN B₀) (hop2 (B₀ i) (B₀ j)) = 0 := by
  simp [hop2,beam,lie_last,lie_sub,localN_shaft hb,polarity]

theorem localN_tax (i j : Tag J) (l : Levels) (U d γ : ℝ) :
    lie (localN B₀) (tax J (B₀ i) (B₀ j) l U d γ) = 0 := by
  have he : lie numberOp volts = 0 := by
    rw [volts,lie_sub,lie_smul,lie_eq_zero (Commute.refl _),lie_eq_zero (Commute.one_right _)]
    simp
  simp only [tax,lie_add,lie_smul,localN_one hb,he,map_zero,lie_eq_zero (Commute.one_right (localN B₀)),
    add_zero,smul_zero]

theorem localN_comm (l : Levels) (U d γ g : ℝ) :
    Commute (localN B₀) (Intra.trueH B₀ l U d γ g) := by
  apply sub_eq_zero.mp
  change lie _ _ = 0
  simp only [Intra.trueH,Intra.T,Intra.V,Intra.extra,Intra.port,lie_add,lie_smul,lie_last,
    localN_hop hb,localN_tax hb,localN_base hb,smul_zero,add_zero,sum_const_zero]

end

end Cellar.Wire
end Mol
end Plaquette
