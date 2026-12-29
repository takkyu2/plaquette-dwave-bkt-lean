module

public import Plaquette.OpticVanish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Diagonal and off-diagonal molecular insertions before and after compression. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time
open Mol.Cellar
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I] [Fintype E]
variable {G : Fabric κ I E} (F : G.Transfer)

def stem (M : Rep κ) (q k b : Bool) := M.atSite (sprig M q k b)
def two (A B : Bool → Sq κ) (W : Sq κ) := A false * W * B true - A true * W * B false
def onSite (G : Fabric κ I E) (i : I) (t : ℝ) (q : Bool) :=
  (polarity q * (2 * shape G.lvl t)) • (G.face i).op (Crown.ladder (!q))

theorem stem_cost (M : Rep κ) (q k b : Bool) : ‖stem M q k b‖ ≤ 2 := arm_cost ..
theorem stem_tr (M : Rep κ) (q k b : Bool) : (stem M q k b)ᵀ = stem M (!q) k b := by
  rw [stem,← M.tr,sprig_tr];rfl

theorem stem_low (G : Fabric κ I E) (i : I) (q k b : Bool) :
    G.gate i * stem (G.site i) q k b * G.gate i = 0 := by
  rw [Fabric.gate,Duo.oneP,stem,← map_mul,← map_mul,sprig,field,arm_eq,Matrix.mul_assoc,
    sub_mul,mul_sub,Duo.low_act1,Duo.low_act1,sub_self,map_zero]

open scoped Matrix.Norms.Operator in
theorem one_sprig (G : Fabric κ I E) (i : I) (q k : Bool) (t : ℝ) :
    G.gate i * two (stem (G.site i) q k) (stem (G.site i) q k)
      (heat (G.localH i) t) * G.gate i = onSite G i t q := by
  have he : (G.site i).atSite (wait G.lvl t) = heat (G.localH i) t := by
    have hx := NormedSpace.map_exp (G.site i).atSite
      (G.site i).atSite.toLinearMap.continuous_of_finiteDimensional ((-t) • localK G.lvl)
    rw [map_smul] at hx
    exact hx
  have hh := congrArg (G.site i).atSite (sprig_low G.lvl t (G.site i) q k)
  simp only [Surface.pairBody,map_mul,map_sub,map_smul,he] at hh
  exact hh

theorem marked_heat [Nonempty κ] (G : Fabric κ I E) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    ‖heat (G.localH i) t‖ ≤ 1 := by
  have hh : (G.localH i).IsSymm := (G.site i).sym (Mol.sym ..)
  have hl (x : κ → ℝ) : 0 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.localH i *ᵥ x) := by
    have hx := representation_gap (self_match G.lvl) (G.site i) x
    rw [exc_eq G] at hx
    rw [zero_mul]
    refine le_trans (mul_nonneg (by norm_num [Mol.gap]) ?_) hx
    have hm := gram_quad (G.exc i) x
    rw [(G.exc_proj i).square] at hm
    rw [hm];exact quad_self _
  simpa only [mul_zero,Real.exp_zero] using semigroup_decay hh hl ht

theorem onSite_norm [Nonempty κ] (G : Fabric κ I E) (i : I) {t : ℝ} (ht : 0 ≤ t) (q : Bool) :
    ‖onSite G i t q‖ ≤ 8 := by
  rw [← one_sprig G i q false t,two]
  have hh := short (G.gate_proj i)
  have hv (a b) := product_le (product_le (stem_cost (G.site i) q false a) (marked_heat G i ht))
    (stem_cost (G.site i) q false b)
  exact (product_le (product_le hh (minus_cap (hv ..) (hv ..))) hh).trans (by norm_num)

end Optic
end Mol
end Plaquette
