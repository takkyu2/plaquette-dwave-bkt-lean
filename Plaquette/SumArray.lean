module

public import Plaquette.SectorFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Products of absolutely summable one-bond laws, with arbitrary signs and finitely many addresses. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

open Filter Topology
variable {u : ℕ → ℝ} {e : ℕ → ℕ} {w : Winding}

theorem array_table (α : Type) [Fintype α] (F : α → ℤ → ℝ) (h : ∀ x, Summable (F x)) :
    HasSum (fun m : α → ℤ => ∏ x, F x (m x)) (∏ x, ∑' j, F x j) := by
  revert F
  apply Fintype.induction_empty_option (P:=fun β [Fintype β] =>
    ∀ F : β → ℤ → ℝ, (∀ x, Summable (F x)) →
      HasSum (fun m : β → ℤ => ∏ x, F x (m x)) (∏ x, ∑' j, F x j)) _ _ _ α
  · intro I J _ e ih F h
    let : Fintype I := Fintype.ofEquiv J e.symm
    apply (e.arrowCongr (Equiv.refl ℤ)).hasSum_iff.mp
    convert ih (F ∘ e) (fun x => h _) using 1
    · funext m
      rw [Function.comp_apply,← Equiv.prod_comp e]
      simp
    exact (Equiv.prod_comp e _).symm
  · intro F _
    simp
  · intro I _ ih F h
    apply (Jacobi.splitZ I).symm.hasSum_iff.mp
    have ha := h none
    have hb := ih (fun i => F (some i)) (fun i => h _)
    rw [Fintype.prod_option]
    exact (ha.hasSum.mul hb (summable_mul_of_summable_norm ha.norm hb.summable.norm)).congr_fun
      fun m => by simp only [Function.comp_apply,Fintype.prod_option];rfl

theorem array_sum [Fintype α] (F : α → ℤ → ℝ) (h : ∀ x, Summable (F x)) :
    Summable (fun m : α → ℤ => ∏ x, F x (m x)) :=
  (array_table α F h).summable

def block (x y : Site n) (w : Winding) (F : Bond n → ℤ → ℝ) : ℝ :=
  ∑' j : Height.Sector x y w, ∏ e, F e (j.val e)

theorem block_limit (x y : Site n) (w : Winding) {F : ℕ → Bond n → ℤ → ℝ}
    {G H : Bond n → ℤ → ℝ} (hs : ∀ x, Summable (H x))
    (h : ∀ i x m, |F i x m| ≤ H x m)
    (ht : ∀ x m, Tendsto (fun i => F i x m) atTop (𝓝 (G x m))) :
    Tendsto (fun i => block x y w (F i)) atTop (𝓝 (block x y w G)) := by
  refine tendsto_tsum_of_dominated_convergence
    ((array_sum H hs).subtype (Member x y w))
    (fun j => tendsto_finsetProd _ fun e _ => ht e _) (Eventually.of_forall fun i j => ?_)
  simp only [Real.norm_eq_abs,abs_prod,Function.comp_apply]
  gcongr with e
  exact h i e _

end Circuit

end Seed
end Plaquette
