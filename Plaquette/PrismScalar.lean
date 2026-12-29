module

public import Plaquette.PrismRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The six readings at each step, the two mixing rules and the rational centers. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def combine (f : Fin 5 → ℝ) := 0.0384 * (f 0 + f 1) + 1.62 * (f 2 + f 3)

def approx (j : Bool) (k : Fin 3) : Fin 5 → ℝ :=
  if j then
    if k = 0 then ![12.575,-0.039,0.005,0.003,0.007]
    else if k = 1 then ![0.415,0.401,0.232,0.042,0.024]
    else ![-12.570,0.043,-0.001,0,0]
  else
    if k = 0 then ![20.078,1.158,0.153,-0.097,0.082]
    else if k = 1 then ![0.002,0.002,0.002,0.001,0.006]
    else ![-17.167,1.071,0.144,-0.102,0]

abbrev Reading := Mark → ℝ

def aligned (r : Bool) (D : Reading) : ℝ :=
  if r then 4*(D (false,0)*D (true,1)+D (true,0)*D (false,1))
  else 4*(D (false,0)*D (false,1)+D (true,0)*D (true,1))

def opposed (r : Bool) (D : Reading) : ℝ :=
  if r then 2*((D (false,0))^2+(D (true,0))^2+(D (false,1))^2+(D (true,1))^2)
  else 4*(D (false,0)*D (true,0)+D (false,1)*D (true,1))

def tunnel (r : Bool) (D : Reading) : ℝ :=
  if r then 2*((D (false,2))^2+(D (true,2))^2)
  else 4*(D (false,2)*D (true,2))

end Prism

end Seven
end Plaquette
