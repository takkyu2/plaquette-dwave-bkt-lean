module

public import Plaquette.RigInner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The only discrepancy in the uncharged generator is a scalar. -/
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

def homeTotal (n r m : ℕ) :=
  ∑ v : Point n r, (homeBase P m v + homeHop P m v)

theorem onsite_real (n r m q : ℕ) :
    (∑ x : Site n, onsite (hub P r m q) x) =
      homeTotal P n r m + ∑ e : Bond n, hidden (r:=r) P m q e := by
  rw [homeTotal,Fintype.sum_prod_type (α₁:=Site n) (α₂:=Bead r),Fintype.sum_prod_type (α₁:=Site n) (α₂:=Bool),
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [hub,onsite_eq,atoms_real,links_real,← add_assoc,sum_add_distrib]

theorem local_cell (v : Point n r) (m : ℕ) :
    embedCell (installAll n r m) v (P.trueCell (Label m)) =
      (-P.β) • ((homeBase P m v + homeHop P m v) +
        localEnergy P (Label m) • (1:Sq (Space n r m))) := by
  rw [Tuning.trueCell,Intra.exact,map_smul,embed_actual,true_electron]
  rfl

def energyShift (n r m q : ℕ) :=
  (∑ _ : Point n r, (-P.β) * localEnergy P (Label m)) +
  ∑ _ : Leg n r, edgeShift P (Label m) (ShiftSet q)

theorem base_real (n r m q : ℕ) :
    baseOp P (installAll n r m) (ShiftSet q) (univ:Finset (Point n r)) (univ:Finset (Leg n r)) =
      (-P.β) • homeTotal P n r m + energyShift P n r m q • (1:Sq (Space n r m)) := by
  simp only [baseOp,local_cell,energyShift,homeTotal,smul_add,sum_add_distrib,
    sum_smul,add_smul,smul_sum,smul_smul,add_assoc]

end Track
end Plaquette
