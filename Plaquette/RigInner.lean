module

public import Plaquette.RigPort
public import Plaquette.RigTax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two kinds of weak bonds inside a translation cell. -/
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

def homeHop (m : ℕ) (v : Point n r) := P.g • Intra.T (sitePlate (m:=m) v)
def homeBase (m : ℕ) (v : Point n r) :=
   ∑ i : Copy m, (sitePlate v i).atSite (Local.localH P.U P.d (chemical P))

def hidden (m q : ℕ) (e : Bond n) := ∑ i : Fin r, both (partHop P m q (e,i.castSucc))

theorem home_real (m : ℕ) (v : Point n r) :
    (∑ i : Label m, ∑ j : Label m, ∑ k, both
      (joinPort v v (false,i) (true,j) (weak m P.g) k)) = homeHop P m v := by
  rw [homeHop,Intra.T,Fintype.sum_prod_type,smul_smul,← weak_unit,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  exact physical_both (u:=v) (v:=v) (i₀:=(false,i)) (j₀:=(true,j)) (by simp) _

theorem hidden_real (e : Bond n) (k : Fin r) :
    (∑ c, both (move e.1 e.1 (extra P.g P.lam
      (Sum.inr (e.2,k,c) : Extra r m q)))) = both (partHop P m q (e,k.castSucc)) := by
  rw [partHop,finish_next]
  simp only [onWire,both,transpose_sum,sum_add_distrib]
  rfl

theorem links_real (x : Site n) :
    links r m q P.g P.lam x =
      (∑ b : Bead r, homeHop P m (x,b)) + ∑ a : Bool, hidden (r:=r) P m q (x,a) := by
  rw [links,Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type (α₁:=ZMod (m+1)) (α₂:=Fin 4)]
    exact home_real P m (x,b)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,hidden]
  exact sum_congr rfl fun k _ => hidden_real P (x,a) k

theorem atoms_real (x : Site n) :
    atoms r m P.U P.d (chemical P) x = ∑ b : Bead r, homeBase P m (x,b) := by
  rw [atoms,Fintype.sum_prod_type]
  rfl

end Track
end Plaquette
