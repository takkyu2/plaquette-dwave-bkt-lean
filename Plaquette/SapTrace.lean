module

public import Plaquette.RootDiag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tilted occupation moment equals the physical trace of the number operator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix NormedSpace Harmonic Filter Topology Tensor Track Flux
open scoped Matrix.Norms.Operator

def population (ι : Type) [DecidableEq ι] : Op ι := diagonal fun s => (s.card:ℝ)

namespace Bank
variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (β : ℝ)

theorem occupation_trace (n : ℕ) (X : Op (Mode n P)) :
    (exp (Charge.field c β (seamArg 0 : Bond n → ℝ)) * liftR X).trace =
      ((exp ((-β) • block none (H c n)) * block none X).trace : ℂ) := by
  rw [← view_trace,map_mul,view_exp,view_block,field_value,
    show traceField (inR 0) = (0 : LinkField n) by ext; simp [inR,traceField],
    matrix,← linkTrace,linkTrace_zero,physical_gen]

theorem occupation (n : ℕ) :
    Charge.mean (Charge.field c β (seamArg 0 : Bond n → ℝ)) =
      thermal none (H c n) β (population _) := by
  rw [Charge.mean,full_mass,thermal]
  congr 1
  have he := occupation_trace c β n (population _)
  apply Complex.ofReal_injective
  rw [← he,Matrix.trace,Complex.ofReal_sum]
  have hd : liftR (population (Mode n P)) =
      diagonal fun s : Fock (Mode n P) => (s.card:ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j;simp [liftR,population]
    simp [liftR,population,h]
  simp only [hd,diag_apply,mul_diagonal,Charge.diagonal_eq (Charge.field_herm ..),
    Complex.ofReal_mul,Complex.ofReal_natCast]

end Bank
end Plaquette
