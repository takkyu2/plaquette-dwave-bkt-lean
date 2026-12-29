module

public import Plaquette.DimerTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Convert the exchange energy and the five-cell budget to the doubly decorated torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)

variable [NeZero n]
abbrev value (μ : Sq κ →ₗ[ℝ] ℝ) :=
  Stellar.energy A.q.j A.q.v A.q.w A.ratio (A.price μ)
abbrev target := Stellar.trial A.q.j A.q.v A.q.w A.ratio
abbrev cost0 (μ : Sq κ →ₗ[ℝ] ℝ) :=
  Stellar.first A.q.j A.q.v A.q.w A.ratio (A.price μ)
abbrev cost1 (μ : Sq κ →ₗ[ℝ] ℝ) := Stellar.second A.q.j A.q.v A.q.w (A.price μ)

theorem step_eq (a : Fin n) (x : Grid n d) :
    A.stars.T a x = Crystal.step a x := rfl

theorem sum_spins (μ : Sq κ →ₗ[ℝ] ℝ) :
    A.net.spins μ =
    A.unit * (4*A.value μ + Fintype.card (Grid n d) * A.shift) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  simp only [Fabric.spins,Fintype.sum_sum_type,Fintype.sum_prod_type,A.home,A.outer,
    value,price,Stellar.energy,Stellar.Compass.readings,Stellar.Compass.nearby,
    sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin,A.step_eq,unit]
  field_simp
  ring

theorem instant {μ : Sq κ →ₗ[ℝ] ℝ} (hm : Law μ) :
    0 ≤ Stellar.balance A.q.j A.q.v A.q.w A.ratio (A.price μ) :=
  A.stars.budget (Gem.split_spin A.split A.l) hm
    ⟨A.q.pair.1.le,A.q.pair.2.le⟩ ⟨A.q.length.1.le,A.q.length.2.le⟩
    ⟨A.q.stagger.1.le,A.q.stagger.2.le⟩ A.ratio_range

theorem prepare [Nonempty κ] :
    ∃ μ, Law μ ∧ A.net.Cold μ 0 ∧ μ A.net.initial = 0 ∧
        A.value μ = A.target * Fintype.card (Grid n d) := by
  obtain ⟨μ,h,p⟩ := Gem.trial A.split A.l
  refine ⟨μ,h,fun i => ?_,?_,Gem.product_energy A.split p h A.stars _ _ _ _⟩
  · rw [zero_pow two_ne_zero]
    exact (Gem.no_excitation A.split p i).le
  rw [Fabric.initial,map_sum]
  exact sum_eq_zero (fun i _ => Gem.no_initial A.split p i)


end ArrayData

end Dimer
end Mol
end Plaquette
