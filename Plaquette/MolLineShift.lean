module

public import Plaquette.MolLineRead
public import Plaquette.SquareFrame
public import Plaquette.SignedAngle
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Signed reindexing of a Laurent series in all edge variables. -/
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

open Harmonic
namespace LineSeries
variable {H N₀ B₀ U₀ : Sq κ} {R₀ : E → Sq κ} {c : ℝ} {d₀ : E → ℝ} {j : Freq E}

open Coarse
def paint (π : Equiv.Perm E) (s : E → Bool) (A : Type) [InvolutiveNeg A] :
    Equiv.Perm (E → A) where
  toFun j e := Coarse.signed (s (π.symm e)) (j (π.symm e))
  invFun j e := Coarse.signed (s e) (j (π e))
  left_inv j := by funext e; simp [sign_sq]
  right_inv j := by funext e; simp [sign_sq]

variable (π : Equiv.Perm E) (s : E → Bool)
omit [DecidableEq E] in
theorem paint_at {A : Type} [InvolutiveNeg A] (j : E → A) (e : E) :
    paint π s A j (π e) = Coarse.signed (s e) (j e) := by simp [paint]

omit [DecidableEq E] in
theorem paint_phase [Fintype E] (j : Freq E) (z : E → ℂ) :
    phase (paint π s ℤ j) (paint π s ℂ z) = phase j z := by
  rw [phase,← Equiv.sum_comp π,phase]
  refine sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp [paint_at,h,Coarse.signed]

omit [DecidableEq E] in
theorem paint_coeff [Fintype E] {X Y : (E → ℂ) → ℂ} {a b : Freq E → ℂ}
    (hx : Laurent X a) (hy : Laurent Y b)
    (he : ∀ z, Y (paint π s ℂ z) = X z) (j : Freq E) : b (paint π s ℤ j) = a j := by
  have ht : Laurent X (fun j => b (paint π s ℤ j)) := by
    intro z
    rw [← he z]
    refine ((paint π s ℤ).hasSum_iff.mpr (hy (paint π s ℂ z))).congr_fun ?_
    intro i
    simp only [Function.comp_apply,paint_phase]
  exact congrFun (ht.unique hx) j

theorem step_tr (Y : Sq κ) (z : ℂ) : (stepDir Y z)ᵀ = stepDir Y (-z) := by
  have he (X : Sq κ) : (tint _ X)ᵀ = tint _ Xᵀ := rfl
  rw [stepDir,stepDir,transpose_add,transpose_smul,transpose_smul,he,he,transpose_transpose,
    neg_neg,add_comm]

theorem step_signed (W : Signed κ κ) (X Y : Sq κ) (b : Bool)
    (h : W.push X = if b then Yᵀ else Y) (z : ℂ) :
    W.pushC (stepDir X z) = stepDir Y (Coarse.signed b z) := by
  have he (A : Sq κ) : W.pushC (tint _ A) = tint _ (W.push A) := W.real _
  rw [stepDir,map_add,map_smul,map_smul,he,he,W.push_transpose,h]
  cases b <;> simp [Coarse.signed,stepDir,add_comm]

end LineSeries
end Cellar.Wire
end Mol
end Plaquette
