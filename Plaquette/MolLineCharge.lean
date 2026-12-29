module

public import Plaquette.MolLyric
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local changes of charge in the real Laurent coefficients. -/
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

omit [DecidableEq κ] in
theorem adjoint_charge (hn : N₀.IsSymm) (hu : lie N₀ U₀ = c • U₀) :
    lie N₀ U₀ᵀ = (-c) • U₀ᵀ := by
  have hh := congrArg Matrix.transpose hu
  rw [lie_tr,hn.eq,transpose_smul,neg_eq_iff_eq_neg] at hh
  rw [hh,neg_smul]

theorem action (hu : lie N₀ U₀ = c • U₀) :
    twist (tint _ N₀) (tint _ U₀) = Complex.exp c • tint _ U₀ := by
  simpa only [charged_eq,one_smul,one_mul] using charged_eigen hu 1

theorem step_action (hn : N₀.IsSymm) (hu : lie N₀ U₀ = c • U₀) (z : ℂ) :
    twist (tint _ N₀) (stepDir U₀ z) = stepDir U₀ (z+c) := by
  rw [stepDir,stepDir,map_add,map_smul,map_smul,action hu,action (adjoint_charge hn hu),
    Complex.ofReal_neg,smul_smul,smul_smul,neg_add,Complex.exp_add,Complex.exp_add]

theorem trace_action (X Y : CM κ) : (twist X Y).trace = Y.trace := by
  rw [twist_eq,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,anticancel,mul_one]

open scoped Matrix.Norms.Operator in
theorem exp_action (X Y : CM κ) : twist X (exp Y) = exp (twist X Y) :=
  map_exp (twist X) (twist X).toLinearMap.continuous_of_finiteDimensional _

variable [Nonempty κ] [Fintype E]

def flux (D : Finset E) (j : Freq E) (d : E → ℝ) :=
  ∑ e ∈ D, -(d e) * (j e:ℝ)

omit [DecidableEq E] [Nonempty κ] [Fintype E] in
theorem transform (hn : N₀.IsSymm) (hb : Commute N₀ B₀)
    (hr : ∀ e ∈ D, lie N₀ (R₀ e) = d₀ e • R₀ e) (hu : lie N₀ U₀ = c • U₀)
    (z : E → ℂ) :
    Complex.exp c * (exp (lineSum B₀ R₀ D (z + (fun e => (d₀ e:ℂ)))) * tint κ U₀).trace =
      (exp (lineSum B₀ R₀ D z) * tint κ U₀).trace := by
  have he : twist (tint _ N₀) (lineSum B₀ R₀ D z) =
      lineSum B₀ R₀ D (z + (fun e => (d₀ e:ℂ))) := by
    rw [lineSum,lineSum,map_add,map_sum,twist_pass (hb.map (tint κ))]
    exact congrArg (_ + ·) (sum_congr rfl fun e he => step_action hn (hr e he) _)
  have hh := trace_action (tint κ N₀) (exp (lineSum B₀ R₀ D z) * tint κ U₀)
  rw [map_mul,exp_action,he,action hu,Matrix.mul_smul,trace_smul,smul_eq_mul] at hh
  exact hh

theorem select (hn : N₀.IsSymm) (hb : Commute N₀ B₀)
    (hr : ∀ e ∈ D, lie N₀ (R₀ e) = d₀ e • R₀ e) (hu : lie N₀ U₀ = c • U₀)
    (hj : amplitude D B₀ R₀ U₀ j ≠ 0) : flux univ j d₀ = c := by
  have he := (expansion D B₀ R₀ U₀).eigen (fun e => ↑(d₀ e)) (Complex.exp c) j
    (transform hn hb hr hu) (by exact_mod_cast hj)
  have ht : phase j (fun e => ↑(d₀ e)) = -(flux univ j d₀:ℂ) := by
    simp only [phase,flux,neg_mul,Finset.sum_neg_distrib,Complex.ofReal_neg,neg_neg,
      Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
  rw [ht,← Complex.exp_add,← sub_eq_add_neg,← Complex.ofReal_sub,
    ← Complex.ofReal_exp,← Complex.ofReal_one,Complex.ofReal_inj,
    Real.exp_eq_one_iff,sub_eq_zero] at he
  exact he.symm

end LineSeries
end Cellar.Wire
end Mol
end Plaquette
