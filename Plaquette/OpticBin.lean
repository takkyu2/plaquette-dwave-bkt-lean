module

public import Plaquette.OpticEdge
public import Plaquette.BlockBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! One active odd label in a finite time bin, exactly as an exponential coefficient. -/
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

open Time Filter Topology NormedSpace
open Surface (block scan scan_one scan_limit)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℝ}

def lone (H : Sq κ) (δ : ℝ) (X : Sq κ) :=
  Surface.block ((-δ) • H) Bool.toNat (fun _ => X) {false}

variable [Nonempty κ] (H X : Sq κ)

theorem lone_limit (δ : ℝ) :
    Tendsto (fun n => scan H Bool.toNat (fun _ => X) δ (dt n) n {false}) atTop
      (𝓝 (lone H δ X)) := scan_limit ..

theorem block_one (δ : ℝ) (A : Bool → Sq κ) (q : Bool) :
    Surface.block ((-δ) • H) Bool.toNat A {q} = lone H δ (A q) := by
  apply tendsto_nhds_unique (scan_limit H Bool.toNat A δ {q})
  refine (lone_limit H (A q) δ).congr' (Eventually.of_forall ?_)
  intro n; simp only [scan_one]

theorem lone_scale (δ r : ℝ) : lone H δ (r • X) = r • lone H δ X := by
  apply tendsto_nhds_unique (lone_limit H (r • X) δ)
  refine ((lone_limit H X δ).const_smul r).congr' (Eventually.of_forall ?_)
  intro n
  simp only [scan_one,Finset.smul_sum,Matrix.mul_smul,Matrix.smul_mul,smul_comm r]

theorem lone_cost (hp : 0 ≤ δ) {c : ℝ} (hx : ‖X‖ ≤ c) :
    Estimate H δ c (lone H δ X) := by
  have he := (Surface.origin_bound (ι:=Bool) H).block (fun _ => le_rfl) Bool.toNat
    (fun _ => Estimate.insert H hx) hp {false}
  rw [add_zero,prod_singleton,zero_add] at he
  exact he

variable {H X} {a : ℝ}
def Slip (H X : Sq κ) (δ a : ℝ) :=
  ∀ s : ℝ, 0 ≤ s → s ≤ δ → Estimate H s a (heat H s * X - X * heat H s)

theorem Slip.inside (h : Slip H X δ a) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = δ) :
    Estimate H δ a (heat H u * X * heat H v - X * heat H δ) := by
  have hh := (h u hu (by linarith only [he,hv])).times (Estimate.free H hv)
  rwa [he,mul_one,Matrix.sub_mul,Matrix.mul_assoc X,← heat_add,he] at hh

end Optic
end Mol
end Plaquette
