module

public import Plaquette.CloudSpot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! The induced spin table of an arbitrary electronic state is positive. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

variable {M : I → Spot κ} (h : Distinct M) {μ : Sq κ →ₗ[ℝ] ℝ}

def block (M : I → Spot κ) (x y : I → Bool) :=
  pack univ fun i => entry (M i) (x i) (y i)
def family (M : I → Spot κ) (x : I → Bool) (t : I → Choice) :=
  pack univ fun i => path (M i) (x i) (t i)
def marginal (M : Pin → Spot κ) (μ : Sq κ →ₗ[ℝ] ℝ) : Table :=
  fun x y => μ (block M x y)

include h
omit [DecidableEq I] in
theorem path_sep (x : I → Bool) (t : I → Choice) :
    Separate univ (fun i => path (M i) (x i) (t i)) :=
  fun _ _ _ _ e => mix_path h e _ _ _ _

omit [DecidableEq I] in
theorem family_block (x y : I → Bool) (t : I → Choice) :
    (family M x t)ᵀ * family M y t =
    pack univ fun i => (path (M i) (x i) (t i))ᵀ * path (M i) (y i) (t i) := by
  have hs : Separate univ (fun i => (path (M i) (x i) (t i))ᵀ) :=
    fun _ _ _ _ e => commute_tr (mix_path h e _ _ _ _)
  rw [family,family,pack_reverse (path_sep h ..),hs.mul (path_sep h ..)
    (fun i _ j _ e => path_tr h e _ _ _ _)]

theorem decompose (x y : I → Bool) :
    block M x y = ∑ t, (family M x t)ᵀ * family M y t := by
  simp only [family_block h]
  symm
  rw [pack_choices (fun i a => (path (M i) (x i) a)ᵀ * path (M i) (y i) a)]
  · simp only [block,read_entry]
  intro i j e a b
  exact ((commute_tr (mix_path h e _ _ _ _)).mul_right (path_tr h e _ _ _ _)).mul_left
    (((path_tr h (Ne.symm e) _ _ _ _).symm).mul_right (mix_path h e _ _ _ _))

omit h in
theorem marginal_ok {F : Pin → Spot κ} (d : Distinct F) (l : Law μ) :
    Gram (marginal F μ) where
  diag x := by
    rw [marginal,decompose d,map_sum]
    exact sum_nonneg fun _ _ => l.square _
  square x y a b := by
    simp only [marginal,decompose d,map_sum,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_nonneg
    intro t _
    have k := l.square (a • family F x t - b • family F y t)
    simp only [transpose_sub,transpose_smul,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      map_sub,map_smul,smul_eq_mul] at k
    linarith only [k]

end Stellar
end Plaquette
