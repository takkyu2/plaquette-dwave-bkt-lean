module

public import Plaquette.MolTuningCell
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Isolate the pressure of the two-species cell, retaining the unequal transverse and longitudinal costs. -/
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

namespace Hydro
variable (hP : Regular P J O δ R σ)

variable [Nonempty J]
include hP
omit [DecidableEq O]

theorem spinning :
    (exp (P.gas J)).trace ≤ Real.exp (2*pop J*gain P.jxy σ + excess (pop J) 728) := by
  have h₁ := hP.setting
  let μ := Twins.measure J P.jxy P.jz P.γ
  have hs (A) : 0 ≤ μ (Crown.square A) := (Twins.legal ..).square A
  have hu : 0 ≤ μ (Twins.drift J P.jxy P.jz σ P.γ) := by
    obtain ⟨ha,_,hb,_,hc,_⟩ := h₁.costs
    unfold Twins.drift Twins.tilt
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by linarith) (add_nonneg (hs _) (hs _))) (mul_nonneg (by linarith) (hs _)))
        (mul_nonneg (by linarith) (hs _)))
      (mul_nonneg (by norm_num) (add_nonneg (hs _) (hs _)))
  have hh : μ (P.gas J - roof J P.jxy σ) ≤ 0 := by
    rw [← neg_sub,Tuning.gas,Twins.roof_diff,map_neg,map_smul,smul_eq_mul]
    exact neg_nonpos.mpr (mul_nonneg (pop_pos J).le hu)
  have ht := Gibbs.endpoint (Twins.oven_sym ..) (roof_sym ..) hh
  rw [Real.exp_zero,one_mul] at ht
  exact ht.trans ((roof_bound J h₁.toSaddle).trans
    (Real.exp_le_exp.mpr (add_le_add_right (excess_mono J h₁.reference.cap) _)))

theorem idle :
    (exp (P.freeCell J)).trace ≤ (exp (P.gas J)).trace + 1 := by
  let E := (board (chair_ok J) P.l).full
  have he : E.P * 1 * E.P = E.op 1 := by rw [mul_one,E.proj.idem];rfl
  have hr := Ride.free (idle_sym (chair_ok J)) (idle_low (chair_ok J) hP.matchL)
    (idle_pay (chair_ok J) hP.matchL hP.temp (oven_cost J hP.setting)) zero_le_one
  have hh := hr.capped (Twins.oven_sym ..) (panel_size (chair_ok J) (room_size J) P.l)
    he (by simp : ‖(1:Sq (Room J))‖ ≤ 1) (by simp)
  rw [waitFor,one_smul,mul_one,mul_one] at hh
  have hu := Intra.tail (room_size J) hP.many.pos hP.positive hP.temp hP.lower hP.cutoff
  exact (le_abs_self _).trans (hh.trans (add_le_add_right (hu.trans hP.many.thin) _))

end Hydro

end Cellar.Wire
end Mol
end Plaquette
