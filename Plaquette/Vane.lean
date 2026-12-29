module

public import Plaquette.WaveLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Convergence along every moving field in an interval determines a continuous limiting curve. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Vane
open Filter Topology
variable {I : Set ℝ} {f : ℕ → ℝ → ℝ} {y : ℝ → ℝ} {x : ℝ} {θ : ℕ → ℝ}


def Follows (f : ℕ → ℝ → ℝ) (y : ℝ → ℝ) (I : Set ℝ) :=
  ∀ x ∈ I, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 x) → Tendsto (fun n => f n (θ n)) atTop (𝓝 (y x))

theorem Follows.along (h : Follows f y I) (hx : x ∈ I) (ht : Tendsto θ atTop (𝓝 x))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun n => f (φ n) (θ n)) atTop (𝓝 (y x)) := by
  let a := Function.extend φ θ (fun _ => x)
  have ha (n) : a (φ n) = θ n := hφ.injective.extend_apply _ _ _
  have hu : Tendsto a atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
    filter_upwards [eventually_ge_atTop (φ N)] with n hn
    by_cases hp : ∃ k, φ k = n
    · obtain ⟨k,rfl⟩ := hp
      rw [ha]
      exact hN k (hφ.le_iff_le.mp hn)
    rw [show a n = x from Function.extend_apply' _ _ _ hp,dist_self]
    exact hε
  simpa only [Function.comp_def,ha] using (h x hx a hu).comp hφ.tendsto_atTop

theorem diagonal {g : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (ht : ∀ i, Tendsto (g i) atTop (𝓝 (z i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => z i - g i (φ i)) atTop (𝓝 0) := by
  have he (i : ℕ) := eventually_atTop.mp (Metric.tendsto_nhds.mp (ht i)
    (1/((i:ℝ)+1)) (by positivity))
  choose b hb using he
  let φ := fun i => i + ∑ j ∈ range (i+1), b j
  have hi : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro i
    unfold φ
    rw [sum_range_succ _ (i+1)]
    omega
  refine ⟨φ,hi,?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : b i ≤ φ i := by unfold φ; rw [sum_range_succ]; omega
  have hm := (hb i (φ i) hu).le
  rw [Real.dist_eq,abs_sub_comm] at hm
  exact hm

theorem Follows.continuous (h : Follows f y I) : ContinuousOn y I := by
  classical
  intro x hx
  by_contra hh
  obtain ⟨s,hs,hs'⟩ := not_tendsto_iff_exists_frequently_notMem.mp hh
  obtain ⟨a,ha,ha'⟩ := frequently_iff_seq_forall.mp hs'
  obtain ⟨ht,hm⟩ := tendsto_nhdsWithin_iff.mp ha
  let g (i n : ℕ) := if a i ∈ I then f n (a i) else y (a i)
  have hh (i : ℕ) : Tendsto (g i) atTop (𝓝 (y (a i))) := by
    by_cases he : a i ∈ I
    · simp only [g,he,ite_true]
      exact h _ he _ tendsto_const_nhds
    simp only [g,he,ite_false]
    exact tendsto_const_nhds
  obtain ⟨φ,hφ,hg⟩ := diagonal hh
  have hu : Tendsto (fun i => y (a i)) atTop (𝓝 (y x)) := by
    have hv := hg.add (h.along hx ht hφ)
    rw [zero_add] at hv
    refine hv.congr' ?_
    filter_upwards [hm] with i hi
    simp [g,hi]
  obtain ⟨i,hi⟩ := (hu.eventually hs).exists
  exact ha' i hi

end Vane
end Plaquette
