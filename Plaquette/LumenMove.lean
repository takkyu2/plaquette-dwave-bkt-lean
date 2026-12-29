module

public import Plaquette.IrisTrace
public import Plaquette.DawnTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Physical translations of the two-site thermal trace by a signed permutation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

open Matrix NormedSpace

def shift (u : Site n) (P : Type) : Mode n P ≃ Mode n P :=
  (Equiv.addLeft u).prodCongr (Equiv.refl _)

def translate (u : Site n) (P : Type) [Fintype P] [DecidableEq P] :
    Op (Mode n P) →ₐ[ℝ] Op (Mode n P) :=
  (Wedge.change (shift u P) order order).push

variable (u : Site n) (G : Cell O I B)

theorem tr (A : Op (Mode n O)) : translate u O Aᵀ = (translate u O A)ᵀ :=
  Signed.push_transpose _ _

theorem up (x : Site n) (j : O) (s : Bool) :
    translate u O (create order (x,j,s)) = create order (u+x,j,s) :=
  Wedge.up (shift u O) order_injective order_injective _

theorem count (x : Site n) (j : O) (s : Bool) :
    translate u O (number (x,j,s)) = number (u+x,j,s) := by
  rw [← occupancy order,← occupancy order,map_mul,tr,up]

theorem translated (n : ℕ) (u : Site n) : translate u O (H G n) = H G n := by
  have h₀ (x : Site n) : translate u O (onsite G x) = onsite G (u+x) := by
    simp only [onsite,siteTerm,both,move,hop,map_sum,map_add,map_smul,map_mul,tr,count,up]
  let e : Bond n ≃ Bond n := (Equiv.addLeft u).prodCongr (Equiv.refl _)
  have h₁ (a : Bond n) : translate u O (both (transfer G a)) = both (transfer G (e a)) := by
    have hu : tip (e a) = u + tip a := add_assoc _ _ _
    simp only [both,transfer,move,hop,map_sum,map_add,map_smul,map_mul,tr,up,hu]
    rfl
  rw [H,map_add,map_sum,map_sum]
  simp only [h₀,h₁]
  exact congrArg₂ (· + ·) (Equiv.sum_comp (Equiv.addLeft u) (onsite G))
    (Equiv.sum_comp e (fun a => both (transfer G a)))

theorem trace_move (u : Site n) (s t : Fin 4 → O) (x y : Site n) :
    corr G none β s t (u+x) (u+y) = corr G none β s t x y := by
  have ht (A : Op (Mode n O)) : (translate u O A).trace = A.trace := Signed.traceR _ _
  have he (A : Op (Mode n O)) : translate u O (exp A) = exp (translate u O A) :=
    Signed.push_exp _ _
  have hp (v : Fin 4 → O) (a : Site n) : translate u O (pair v a) = pair v (u+a) := by
    simp only [pair,D,singlet,map_smul,map_sum,map_add,map_mul,up]
  rw [corr,corr,Iris.raw_thermal,Iris.raw_thermal,← ht (exp ((-β) • H G n) * observable s t x y),
    map_mul,he,map_smul,translated,observable,observable,map_mul,tr,hp,hp]

end Lumen
end Plaquette
