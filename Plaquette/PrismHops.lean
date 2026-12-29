module

public import Plaquette.PrismEmit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Fermionic signs in the two-hop matrix, including both spin orders. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

variable (x y : Vec) (W : Op Orb) (r a f m n c j b q k z : Bool)

def componentPair :=
  ε c * ε q * entry x y W a c j b m q k z *
    entry x y W f (!c) (orbitalAt r j) b n (!q) (orbitalAt r k) z

def cost (x y : Vec) (r a f m n : Bool) (W : Op Orb) :=
  br (emit x y r a f) (act W W (emit x y r m n))

theorem cost_expand : cost x y r a f m n W =
    ∑ c, ∑ j, ∑ b, ∑ q, ∑ k, ∑ z, componentPair x y W r a f m n c j b q k z := by
  simp only [cost,emit,br_sum]
  simp only [act,Finset.mul_sum,Finset.sum_mul,sum_br]
  iterate 6 refine sum_congr rfl fun _ _ => ?_
  rw [bitPair,bitPair,br_smul,Matrix.mul_smul,Matrix.smul_mul,smul_br,←act,
    act_rank,br_tensor,componentPair,entry,entry,formW,formW]
  ring

section
variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
    {W : Op Orb} (w : FunctionOf (energy (h U d μ t α) E) W)
include u w
variable (r a f m n c j b q k z : Bool)

theorem charge_cost (e : mass a + mass f ≠ mass m + mass n) :
    cost x y r a f m n W = 0 := by
  rw [cost_expand]
  iterate 6 refine sum_eq_zero fun _ _ => ?_
  rename_i d _ i _ o _ h _ l _ p _
  by_cases g : numberAt a d = numberAt m h
  · have k : numberAt f (!d) ≠ numberAt n (!h) := by
      have l (s : Bool) : ε (!s) + ε (!(!s)) = 0 := by cases s <;> norm_num [ε]
      intro w
      unfold numberAt at g w
      exact e (by linarith only [l d,l h,g,w])
    rw [componentPair,charge_zero u w f _ _ _ n _ _ _ k,mul_zero]
  · rw [componentPair,charge_zero u w a _ _ _ m _ _ _ g,mul_zero,zero_mul]

theorem same_component :
    componentPair x y W r a f a f c j b q k z =
      if c = q ∧ j = k ∧ b = z then
        diag (read x y W) a c j * diag (read x y W) f (!c) (orbitalAt r j)
      else 0 := by
  rw [componentPair,same_entry u w,same_entry u w]
  by_cases e : c = q ∧ j = k ∧ b = z
  · obtain ⟨rfl,rfl,rfl⟩ := e
    simp [show ε c * ε c = 1 by cases c <;> norm_num [ε]]
  · simp [e]

theorem diagonal_cost :
    cost x y r a f a f W =
      ∑ c, ∑ j, 2 * (diag (read x y W) a c j *
        diag (read x y W) f (!c) (orbitalAt r j)) := by
  rw [cost_expand]
  iterate 2 refine sum_congr rfl fun _ _ => ?_
  simp only [same_component u w,Fintype.sum_bool]
  rename_i d _ l _
  cases d <;> cases l <;> simp [two_mul]

end

end Prism

end Seven
end Plaquette
