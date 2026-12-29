module

public import Plaquette.RushBlock
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A subadditive local rate for a sum of monomials. The weights can include arbitrary unit phases. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [Fintype J] {E : J → CM κ} {X₀ Y₀ : ι → CM κ} {p q r : Bool}

structure Load (E : J → CM κ) (H : CM κ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  speed : ∀ i, ‖bracket H (E i)‖ ≤ K
  rate : BoundRate H E K

theorem Load.weaken (h : Load E H K) (hle : K ≤ a) : Load E H a :=
  ⟨h.nn.trans hle,fun i => (h.speed i).trans hle,fun s X =>
    (h.rate s X).trans (mul_le_mul_of_nonneg_right hle (var_nn ..))⟩

theorem Load.scale (h : Load E H K) (z : ℂ) : Load E (z • H) (‖z‖*K) := by
  have ht (Y : CM κ) : bracket (z • H) Y = z • bracket H Y := by
    simp [bracket,smul_sub]
  refine ⟨mul_nonneg (norm_nonneg _) h.nn,fun i => ?_,fun s X => ?_⟩
  · rw [ht,norm_smul]
    exact mul_le_mul_of_nonneg_left (h.speed _) (norm_nonneg _)
  simpa only [variation,ht,kick_scale,norm_smul,Finset.mul_sum,mul_assoc] using
    mul_le_mul_of_nonneg_left (h.rate s X) (norm_nonneg z)

theorem Load.add (h : Load E H K) (h' : Load E W R) : Load E (H+W) (K+R) := by
  have ht (Y : CM κ) : bracket (H+W) Y = bracket H Y + bracket W Y := by
    simp [bracket,add_mul,mul_add];abel
  refine ⟨add_nonneg h.nn h'.nn,fun i => ?_,fun s X => ?_⟩
  · rw [ht]
    exact (norm_add_le ..).trans (add_le_add (h.speed _) (h'.speed _))
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h.rate s X) (h'.rate s X))
  simp only [variation,ht,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [kick_flip s _ X,kick_add]
  exact norm_add_le ..

theorem load_sum {α : Type} {S : Finset α} {f : α → CM κ} {g : α → ℝ}
    (hf : ∀ i ∈ S, Load E (f i) (g i)) :
    Load E (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨le_rfl,by simp [bracket],fun s X => by cases s <;> simp [variation,bracket]⟩
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

end Charge
end Plaquette
