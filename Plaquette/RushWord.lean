module

public import Plaquette.RushPrice
public import Plaquette.Deformation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! CAR words for a hopping, a number operator and an onsite repulsion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

omit [Fintype ι] [DecidableEq ι] [Fintype J] in
theorem inj_push (v : Bool) (hf : Function.Injective f) :
    Function.Injective (fun j => (f j,v)) := fun _ _ h => hf (congrArg Prod.fst h)

theorem as_hop (i j : ι) :
    liftR (hop order i j) = basic (i,false) * basic (j,true) := by
  rw [hop,liftR_mul]
  change _ = liftR (create order i) * (liftR (create order j))ᴴ
  congr 1
  ext;simp

theorem as_number (i : ι) : liftR (number i) = basic (i,false) * basic (i,true) := by
  rw [← as_hop,hop,occupancy]

theorem hop_chain (hf : Function.Injective f) (hg : Function.Injective g) :
    Chain basic false (fun j => liftR (hop order (f j) (g j))) (1+1) := by
  simp_rw [as_hop]
  exact (generator (inj_push false hf)).mul (generator (inj_push true hg))

theorem num_chain (hf : Function.Injective f) :
    Chain basic false (fun j => liftR (number (f j))) (1+1) := by
  simp_rw [as_number]
  exact (generator (inj_push false hf)).mul (generator (inj_push true hf))

theorem hop_load (hf : Function.Injective f) (hg : Function.Injective g)
    {z : J → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    Load basic (∑ j, z j • liftR (hop order (f j) (g j))) 6 := by
  convert (hop_chain hf hg).priced zero_le_one hz using 1
  norm_num

theorem number_load (hf : Function.Injective f) :
    Load basic (∑ j, liftR (number (f j))) 6 := by
  have hh := (num_chain hf).priced (K:=1) (z:=fun _ => 1) zero_le_one (by simp)
  norm_num at hh
  exact hh

theorem repulsion_load (hf : Function.Injective f) (hg : Function.Injective g) :
    Load basic (∑ j, liftR (number (f j) * number (g j))) 20 := by
  have hh := ((num_chain hf).mul (num_chain hg)).priced (K:=1) (z:=fun _ => 1)
    zero_le_one (by simp)
  norm_num [liftR_mul] at hh ⊢
  exact hh

end Charge
end Plaquette
