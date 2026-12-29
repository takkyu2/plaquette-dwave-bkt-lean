module

public import Plaquette.SeparateOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A closed unit current cannot wind on components smaller than a period. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height

theorem dir_add (j k : Current n) : dir (j+k) = dir j + dir k := by
  funext i; simp [dir,winding,mul_add,sum_add_distrib]

theorem short_period (ha : A.card < side n) (hj : j ∈ box A 1) (hc : closed j) :
    dir j = 0 := by
  obtain ⟨hon,hl⟩ := mem_box.mp hj
  funext i
  have hh : |component (realJ j) i| ≤ A.card := by
    rw [component_sum,← sum_subset (subset_univ A) (by intro e _ he;simp [hon _ he])]
    refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum
      (show ∀ e ∈ A, |if e.2 = i then (j e:ℝ) else 0| ≤ (1:ℝ) from ?_)) ?_)
    · intro e _
      split
      · exact_mod_cast hl e
      simp
    simp
  have hs := Flux.side_pos n
  have he : |(winding i j:ℝ)| < 1 := by
    rw [← sub_zero (winding i j:ℝ),← hc (Flux.chart i),← chart_eq,flux,abs_div,
      abs_of_pos hs,div_lt_iff₀ hs,one_mul]
    exact hh.trans_lt (by exact_mod_cast ha)
  have he' : |winding i j| < 1 := by exact_mod_cast he
  change winding i j = 0
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he'
  omega

theorem clear_period (ha : Clear A) (hj : j ∈ box A 1) (hc : closed j) :
    dir j = 0 := by
  induction A using Finset.strongInductionOn generalizing j with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · exact short_period (by simp [side]) hj hc
    let B := clump (near n) A e
    have hs : B ⊆ A := clump_sub ..
    have hB : e ∈ B := mem_self _ he
    have he' : A \ B ⊂ A := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h he)).2 hB⟩
    have hp : Apart (near n) B (A \ B) := split_clump _ _ e
    have hu : cut B j + cut (A \ B) j = j := cut_union hp.disjoint
      (by rw [union_sdiff_of_subset hs];exact (mem_box.mp hj).1)
    have hk := (closed_parts hp (cut_on B j) (cut_on (A \ B) j)).mp (by rw [hu];exact hc)
    rw [← hu,dir_add,short_period (ha B hs (linked_clump _ he)) (cut_box _ _ hj) hk.1,
      ih _ he' (ha.sub he'.1) (cut_box _ _ hj) hk.2,zero_add]


end Veil
end Plaquette
