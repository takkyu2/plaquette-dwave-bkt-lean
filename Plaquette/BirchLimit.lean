module

public import Plaquette.BirchIsolate
public import Plaquette.MirrorExp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The heat operator with the eigenvalue removed at zero flux. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

open NormedSpace
open scoped Matrix.Norms.Operator
variable [DecidableEq ι]

open Lattice.Time

def centered (A : ℂ → CM ι) (u : ℂ → ℂ) (z : ℂ) := A z - u z • (1:CM ι)

def proj (x : ι → ℝ) (v : ℂ → ι → ℂ) (z : ℂ) :=
  (↑(x ⬝ᵥ x):ℂ)⁻¹ • vecMulVec (v z) (col x)

variable {A : ℂ → CM ι} {u : ℂ → ℂ} {v : ℂ → ι → ℂ}

omit [DecidableEq ι] in
theorem projection (h : Branch A (col x) e u v) :
    proj x v 0 = liftR (point x) := by
  ext i j
  simp [proj,point,h.first,col,vecMulVec_apply]

theorem vanishing (h : Branch A (col x) e u v) :
    ∀ᶠ z in 𝓝 (0:ℂ), centered A u z * proj x v z = 0 := by
  filter_upwards [h.eig] with z hz
  rw [proj,Matrix.mul_smul,mul_vecMulVec,centered,sub_mulVec,smul_mulVec,one_mulVec,hz,
    sub_self]
  simp

theorem heat_eq (h : Branch A (col x) e u v) (h₀ : A 0 = liftR B) (s : ℝ) :
    exp (s • centered A u 0) = liftR (heat (center B e) s) := by
  rw [heat,liftR_exp,Mirror.liftR_smul,neg_smul,← smul_neg]
  congr 2
  ext i j
  by_cases ht : i = j <;> simp [ht,centered,center,h₀,h.base,Complex.real_smul]

theorem reduced_limit (h : Branch A (col x) e u v) (h₀ : A 0 = liftR B) (hb : Top B x e) :
    Tendsto (fun s : ℝ => exp (s • centered A u 0)) atTop (𝓝 (proj x v 0)) := by
  simp_rw [heat_eq h h₀,projection h]
  have hc : Continuous (liftR : Sq ι → CM ι) := by
    apply continuous_matrix; intro i j; simp only [liftR_apply]; fun_prop
  exact hc.continuousAt.tendsto.comp hb.projector

end Birch
end Plaquette
