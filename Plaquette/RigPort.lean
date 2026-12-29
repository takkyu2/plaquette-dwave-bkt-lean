module

public import Plaquette.RigMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Full edge channels, including all intermediate and boundary hops. -/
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

def channel (m q : ℕ) : ShiftSet q × Copy m × Fin 4 ≃ Channel m q where
  toFun a := (a.2.1,a.1.1,a.1.2,a.2.2)
  invFun b := ((b.2.1,b.2.2.1),b.1,b.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def onWire (m q : ℕ) (t : ℝ) (u v : Point n r) :=
  ∑ e : Channel m q, move u.1 v.1 (wire t u.2 v.2 e)

def stream (hm : 2*q+1 < m+1) (u v : Point n r) :=
  ∑ o, ∑ i, Wire.forward (sitePlate u i) (sitePlate v ((offsets hm).image o i))

theorem wire_real (h : u ≠ v) (t : ℝ) : onWire m q t u v = t • stream hm u v := by
  rw [onWire,← Equiv.sum_comp (channel m q),Fintype.sum_prod_type,stream,smul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact physical_move (u:=u) (v:=v) (i₀:=i) (j₀:=(offsets hm).image o i)
    (fun he => h (congrArg Prod.fst he)) t

def partHop (m q : ℕ) (p : Leg n r) := onWire m q (P.lam * weak m P.g) (start p) (finish p)

theorem last_hop (e : Bond n) :
    partHop P m q (e,Fin.last r) = transfer (hub P r m q) e := by
  rw [partHop,finish_last];rfl

theorem port_actual (p : Leg n r) :
    currentOp P (layout n hr) (offsets hm) (installAll n r m) p =
      (-P.β) • partHop P m q p := by
  rw [partHop,wire_real hm (start_diff hr p),weak_unit,smul_smul]
  rw [show -P.β * (P.lam * (P.g * Intra.unitJ (Label m))) = hopLead P (Label m) by
    rw [hopLead];ring]
  rfl

end Track
end Plaquette
