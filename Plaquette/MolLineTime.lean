module

public import Plaquette.MolLineShift
public import Plaquette.PermuteZone
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transposition reverses all currents. A wedge change of basis handles spatial permutations. -/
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

open Coarse Polymer
variable (π : Equiv.Perm E) (s : E → Bool) (W : Signed κ κ)
  {B₁ Y₁ Y₀ : Sq κ} {R₁ : E → Sq κ}

omit [DecidableEq E] in
theorem sym_trace (hb : B₀.IsSymm) (hy : Y₀.IsSymm) (D : Finset E) (R : E → Sq κ)
    (z : E → ℂ) :
    (exp (lineSum B₀ R D (-z)) * tint κ Y₀).trace =
      (exp (lineSum B₀ R D z) * tint κ Y₀).trace := by
  have he (A : Sq κ) : (tint κ A)ᵀ = tint κ Aᵀ := rfl
  have ht : (lineSum B₀ R D z)ᵀ = lineSum B₀ R D (-z) := by
    simp only [lineSum,transpose_add,transpose_sum,step_tr,he,hb.eq,Pi.neg_apply]
  have hh := trace_transpose (exp (lineSum B₀ R D z) * tint κ Y₀)
  rw [transpose_mul,he,hy.eq,← Matrix.exp_transpose,ht,trace_mul_comm] at hh
  exact hh

omit [DecidableEq E] in
theorem signed_trace (hb : W.push B₀ = B₁) (hy : W.push Y₀ = Y₁)
    (hr : ∀ e, W.push (R₀ e) = if s e then (R₁ (π e))ᵀ else R₁ (π e))
    (D : Finset E) (z : E → ℂ) :
    (exp (lineSum B₁ R₁ (π.finsetCongr D) (paint π s ℂ z)) * tint κ Y₁).trace =
      (exp (lineSum B₀ R₀ D z) * tint κ Y₀).trace := by
  have he (A : Sq κ) : W.pushC (tint κ A) = tint κ (W.push A) := W.real _
  have ht : W.pushC (lineSum B₀ R₀ D z) =
      lineSum B₁ R₁ (π.finsetCongr D) (paint π s ℂ z) := by
    rw [lineSum,map_add,map_sum,he,hb,lineSum,pass_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    rw [paint_at,step_signed W _ _ _ (hr i)]
  have hh := W.traceC (exp (lineSum B₀ R₀ D z) * tint κ Y₀)
  rw [map_mul,W.pushC_exp,ht,he,hy] at hh
  exact hh

theorem transported [Fintype E] [Nonempty κ] (time : Bool)
    (hb : W.push B₀ = B₁) (hy : W.push Y₀ = Y₁)
    (hr : ∀ e, W.push (R₀ e) = if s e then (R₁ (π e))ᵀ else R₁ (π e))
    (hb' : B₁.IsSymm) (hy' : Y₁.IsSymm)
    (D : Finset E) (j : Freq E) :
    amplitude (π.finsetCongr D) B₁ R₁ Y₁ (paint π (fun e => time ^^ s e) ℤ j) =
      amplitude D B₀ R₀ Y₀ j := by
  apply Complex.ofReal_inj.mp
  refine paint_coeff π (fun e => time ^^ s e) (expansion D B₀ R₀ Y₀)
    (expansion (π.finsetCongr D) B₁ R₁ Y₁) ?_ j
  intro z
  cases time
  · simpa using signed_trace π s W hb hy hr D z
  have ht : paint π (fun e => true ^^ s e) ℂ z = -paint π s ℂ z := by
    funext i
    obtain ⟨e,rfl⟩ := π.surjective i
    cases h : s e <;> simp [paint_at,h,Coarse.signed]
  rw [ht,sym_trace hb' hy',signed_trace π s W hb hy hr]

end LineSeries
end Cellar.Wire
end Mol
end Plaquette
