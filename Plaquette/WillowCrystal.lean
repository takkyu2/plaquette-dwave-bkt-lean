module

public import Plaquette.WillowWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Curvature of the electronic ground energy for a staggered crystal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror Surface.Phase
namespace Willow
open Cedar
set_option synthInstance.maxSize 4096

open Crystal
variable {n d M : ℕ} {W P E : Type} [Fintype W] [DecidableEq W] [Fintype P] [Fintype E]
  (u : UnitCell W P E) {g : ℝ} (a : Fin n) (b : Crystal.Cycle d)

theorem bond_hermitian (x y : W) (t k θ : ℝ) : (bond x y t k θ)ᴴ = bond x y t k θ := by
  simp only [bond,hop,conjTranspose_add,conjTranspose_smul,star_trivial,
    phase_star,liftR_star,transpose_mul,transpose_transpose,neg_neg,add_comm]

theorem H_hermitian (t : ℝ) : (Crystal.H u g a b t).IsHermitian := by
  simp only [IsHermitian,Crystal.H,Crystal.drive,Crystal.home,conjTranspose_neg,conjTranspose_add,conjTranspose_sum,
    bond_hermitian,liftR_star,transpose_sum,transpose_add,transpose_smul,corr_symm,hub_symm]

theorem H_curved [Nonempty W] (he : Even d)
    (hu : ∀ i, (u.localEdge i).1 ≠ (u.localEdge i).2) (hg : 0 < g) :
    Birch.Curved (Crystal.H u g a b) := by
  let B := spread u g a (ahead b)
  let s := stripe a W (d:=d)
  let f := layout a W b
  refine curved (B.symmetric s g) (post_paired d g) (fun _ => hg)
    (Plum.generates B s hg) (post_frozen B s hg) (H_hermitian u a b) ?_
  intro β t
  rw [fold_H]
  have hh := B.Z_eq s f he (spread_ne u g a hu _) g β t
  rw [Layers.Z,Mirror.run] at hh
  rw [hh,physical]
  have hw := congrFun (wave_cut d (Crystal.Slice a d × W) g) t
  simp only [Finset.sum_apply,Pi.smul_apply] at hw
  rw [hw]

theorem square_curved [NeZero M] (he : Even d) (δ : ℝ) (hg : 0 < g) :
    Birch.Curved (Crystal.H (squares M δ g) g a b) :=
  H_curved _ a b he (distinct δ g) hg

end Willow
end Plaquette
