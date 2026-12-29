module

public import Plaquette.RigShift
public import Plaquette.RigTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact complex generating matrix for the microscopic Hamiltonian. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

def fullGen (r m q : ℕ) (z : LinkField n) :=
  gen ((-P.β) • ∑ x : Site n, onsite (hub P r m q) x)
    (fun e => (-P.β) • transfer (hub P r m q) e) 1 z

theorem hide_port (e : Bond n) (z : LinkField n) :
    (∑ i : Fin (r+1), stepDir (currentOp P (layout n hr) (offsets hm) (installAll n r m) (e,i))
      (signal r z (e,i))) =
      tint _ ((-P.β) • hidden (r:=r) P m q e) +
        stepDir ((-P.β) • transfer (hub P r m q) e) (z e) := by
  rw [Fin.sum_univ_castSucc,port_actual,last_hop]
  rw [show signal r z (e,Fin.last r) = z e by simp [signal]]
  refine congrArg (· + _) ?_
  rw [hidden,smul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [port_actual,signal,Fin.castSucc_ne_last,ite_false,stepDir,neg_zero,Complex.exp_zero,
    one_smul,both,smul_add,transpose_smul,map_add]

theorem field_real (z : LinkField n) :
    Wire.field P (layout n hr) (offsets hm) (installAll n r m) 1 (signal r z) univ univ =
      fullGen P r m q z + (energyShift P n r m q:ℂ) • (1:CM (Space n r m)) := by
  rw [field_coeff,lineSum,base_real,Fintype.sum_prod_type (α₁:=Bond n) (α₂:=Fin (r+1))]
  simp only [hide_port hr hm P,sum_add_distrib,← map_sum,← Finset.smul_sum]
  have he : fullGen P r m q z =
      tint _ ((-P.β) • ∑ x : Site n, onsite (hub P r m q) x) +
        ∑ e, stepDir ((-P.β) • transfer (hub P r m q) e) (z e) := by
    simp only [fullGen,gen,Pi.one_apply,one_mul];rfl
  rw [he,onsite_real P,smul_add,map_add,map_add,map_smul,map_smul,map_one,
    Complex.coe_smul]
  abel

end Track
end Plaquette
