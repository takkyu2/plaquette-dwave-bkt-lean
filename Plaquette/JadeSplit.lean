module

public import Plaquette.JadeGentle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Separate a finite box into marked rows and its Gaussian complement. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

theorem tinted (a : ℝ) (N : ℕ) (A : Part n) (θ : Bond n → ℝ) :
    (∑ k ∈ box A (2*N), modulation θ k * (↑(∏ e ∈ A, pairBase a (k e)):ℂ)) =
      ∏ e ∈ A, kernel a N (θ e) := by
  rw [← show ∏ e ∈ A, ∑ k ∈ Theta.band (2*N), ray (θ e) k * (pairBase a k:ℂ) =
    ∏ e ∈ A, kernel a N (θ e) from rfl,
    ← box_prod A (2*N) (fun e k => ray (θ e) k * (pairBase a k:ℂ))]
  refine sum_congr rfl fun k hk => ?_
  rw [prod_mul_distrib,Complex.ofReal_prod,modulation,← prod_subset (subset_univ A)
    (fun e _ he => by rw [(mem_box.mp hk).1 e he,ray_zero])]

theorem two_parts (a : ℝ) (F : Errors n) (N : ℕ) (A : Part n) (θ : Bond n → ℝ) :
    (∑ k ∈ box univ (2*N), modulation θ k * (red a F A k:ℂ)) =
      polynomial F θ N A * ∏ e ∈ Aᶜ, kernel a N (θ e) := by
  have he : Disjoint A Aᶜ := disjoint_compl_right
  rw [← tinted,polynomial,← union_compl A,box_sum he,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hu := (mem_box.mp hk).1
  have hv := (mem_box.mp hj).1
  have hh : ∏ e ∈ Aᶜ, pairBase a ((k+j) e) = ∏ e ∈ Aᶜ, pairBase a (j e) :=
    prod_congr rfl fun e hx => by simp [hu e (mem_compl.mp hx)]
  rw [mod_add,red,(cut_pair he hu hv).1,hh,Complex.ofReal_mul]
  ring

end Angular
end Plaquette
