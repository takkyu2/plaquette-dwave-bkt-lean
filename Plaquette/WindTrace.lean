module

public import Plaquette.WindLimit
public import Plaquette.CrystalFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The displaced thermal trace and the physical partition function have the same twist ratio. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


namespace Phase


variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]

omit [Nonempty κ] in
theorem scalar_c (a : ℝ) : exp (a • (1 : CM κ)) = Real.exp a • (1 : CM κ) := by
  rw [← liftR_one,← liftR_smul,← liftR_exp,Crystal.exp_scalar,liftR_smul]

omit [Fintype κ] [Nonempty κ] in
theorem two_halves (A : Sq κ) (z x : ℝ) :
    twin (A - (z/2) • 1) x = twin A x + (-z) • 1 := by
  simp only [twin,sub_eq_add_neg,add_kronecker,kronecker_add,neg_kronecker,kronecker_neg,
    smul_kronecker,kronecker_smul,one_kronecker_one,liftR_add,Crystal.liftR_neg,
    liftR_smul,liftR_one]
  module

omit [Nonempty κ] in
theorem shifted_run (A : Sq κ) (B : Mirror.Field κ) (β z x : ℝ) :
    Mirror.read (run (A-(z/2) • 1) B β) x =
      Real.exp (-β*z) * Mirror.read (run A B β) x := by
  unfold Mirror.read run
  rw [two_halves,add_right_comm,smul_add,smul_smul,
    mul_neg,← neg_mul,Matrix.exp_add_of_commute _ _
    ((Commute.one_right _).smul_right _),scalar_c,Matrix.mul_smul,mul_one,trace_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Phase

end Surface
end Plaquette

namespace Plaquette.Crystal
open Mirror Surface Surface.Phase Plaquette.Lattice Local Filter Topology
set_option synthInstance.maxSize 4096

variable {n d M N : ℕ} (a : Fin n) (b : Cycle d) {g β : ℝ}

theorem panel_limit (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β)
    (M : ℕ) (z x : ℝ) :
    Tendsto (fun j =>
      let v := (panelAt a b z g β M N).vacuum (reel N) j
      v ⬝ᵥ (cs x (countNear _ N j)*v)) atTop
      (𝓝 (Real.exp (-β*z) * (Z (squares M tuned g) g β a b x).re)) := by
  let A := spread (squares M tuned g) g a (ahead b)
  let s := stripe (d := d) a (Tile M)
  have ht := wind_limit A s z hg.le hβ x
  rw [halfStep,shifted_run] at ht
  have hh : Z (squares M tuned g) g β a b x = A.Z s (layout a (Tile M) b) g β x := by
    rw [Z,fold_H,Layers.Z]
  rw [hh,A.Z_eq s _ he (spread_ne (squares M tuned g) g a (distinct tuned g) _)]
  exact ht

end Plaquette.Crystal
