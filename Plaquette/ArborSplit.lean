module

public import Plaquette.ArborDelete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Recover the finite angular polynomial on an arbitrary subset of edges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}


open Cable
theorem recover_at (a : ℝ) (F : Errors n) (S : Part n) (u : Current n) (hu : On S u) :
    F S u = ∑ A ∈ S.powerset, coat a F A (cut A u) * ∏ e ∈ S \ A, pairBase a (u e) := by
  apply Complex.ofReal_inj.mp
  have hh := Beads.recover (fun e => ↑(pairBase a (u e))) (Cable.slice F u) S
  simp only [coat_cut,Complex.ofReal_sum,Complex.ofReal_mul,coat_eq,Complex.ofReal_prod]
  have he : cut S u = u := by
    funext e
    by_cases he : e ∈ S <;> simp [cut,he]
    exact (hu e he).symm
  simpa only [Cable.slice,he,Complex.ofReal_mul] using hh.symm

theorem isolate (a : ℝ) (F : Errors n) (N : ℕ) (hA : A ⊆ S) (θ : Bond n → ℝ) :
    (∑ k ∈ box S (2*N), modulation θ k *
      (↑(F A (cut A k) * ∏ e ∈ S \ A, pairBase a (k e)):ℂ)) =
      polynomial F θ N A * ∏ e ∈ S \ A, kernel a N (θ e) := by
  have he : Disjoint A (S \ A) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  rw [← tinted,polynomial,show box S (2*N) = box (A ∪ (S \ A)) (2*N) by
    rw [union_sdiff_of_subset hA],box_sum he,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hu := (mem_box.mp hk).1
  have hv := (mem_box.mp hj).1
  have hh : ∏ e ∈ S \ A, pairBase a ((k+j) e) = ∏ e ∈ S \ A, pairBase a (j e) :=
    prod_congr rfl fun e hx => by simp [hu e (mem_sdiff.mp hx).2]
  rw [mod_add,(cut_pair he hu hv).1,hh,Complex.ofReal_mul]
  ring

theorem expansion (a : ℝ) (F : Errors n) (θ : Bond n → ℝ) (N : ℕ) (S : Part n) :
    polynomial F θ N S = ∑ A ∈ S.powerset, polynomial (coat a F) θ N A *
        ∏ e ∈ S \ A, kernel a N (θ e) := by
  rw [polynomial]
  trans ∑ k ∈ box S (2*N), ∑ A ∈ S.powerset, modulation θ k *
    (↑(coat a F A (cut A k) * ∏ e ∈ S \ A, pairBase a (k e)):ℂ)
  · refine sum_congr rfl fun k hk => ?_
    rw [recover_at a F S k (mem_box.mp hk).1,Complex.ofReal_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ h => isolate _ _ _ (mem_powerset.mp h) _

end Arbor
end Plaquette
