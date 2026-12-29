module

public import Plaquette.AirBox
public import Plaquette.IntegerCoeff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Project onto any Laurent mode while preserving the analytic radius and the uniform bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

open Harmonic
variable {I X : Type} [AddZeroClass X] {χ : I → X → ℂ} {a : ℝ → I → ℂ}

def Waves (R M : ℝ) (χ : I → X → ℂ) (a : ℝ → I → ℂ) :=
  (∀ t, |t| < R → Summable (a t)) ∧ ∀ x, Box R M (fun t => ∑' i, χ i x * a t i)

theorem Waves.half (h : Characters χ) (hb : Waves R M χ a) (u : X) :
    Waves R M χ (fun t i => (a t i + χ i u * a t i)/2) := by
  have hd (t : ℝ) (ht : |t| < R) := summable_twist h.unit (hb.1 t ht)
  refine ⟨fun t ht => ((hb.1 t ht).add (hd t ht u)).div_const _,fun x => ?_⟩
  refine ((hb.2 x).half (hb.2 (x+u))).congr ?_
  intro t ht
  have he (i : I) : χ i x * ((a t i + χ i u * a t i)/2) =
      (χ i x * a t i + χ i (x+u) * a t i)/2 := by rw [h.add]; ring
  simp only [he,tsum_div_const,(hd t ht x).tsum_add (hd t ht (x+u))]

theorem Waves.finite (h : Characters χ) (hb : Waves R M χ a) (k : I)
    (hk : ∀ x, χ k x = 1) (hs : ∀ i, i ≠ k → ∃ u, χ i u = -1) (s : Finset I) :
    ∃ b, Waves R M χ b ∧ ∀ t, b t k = a t k ∧ (∀ i ∈ s, i ≠ k → b t i = 0) ∧
      ∀ i, ‖b t i‖ ≤ ‖a t i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a,hb,fun _ => ⟨rfl,by simp,fun _ => le_rfl⟩⟩
  | @insert i s _ ih =>
    obtain ⟨b,hh,he⟩ := ih
    by_cases hi : i = k
    · exact ⟨b,hh,fun t => ⟨(he t).1,fun j hj hjk => (he t).2.1 j ((mem_insert.mp hj).resolve_left
        (fun e => hjk (e.trans hi))) hjk,(he t).2.2⟩⟩
    obtain ⟨u,hu⟩ := hs i hi
    refine ⟨_,hh.half h u,fun t => ⟨by rw [hk,(he t).1];ring,?_,?_⟩⟩
    · intro j hj hjk
      rcases mem_insert.mp hj with rfl | hj
      · rw [hu];ring
      simp [(he t).2.1 j hj hjk]
    intro j
    rw [norm_div]
    have hw := norm_add_le (b t j) (χ j u * b t j)
    rw [norm_mul,h.unit] at hw
    norm_num
    linarith [(he t).2.2 j]

theorem Waves.pick [Countable I] (h : Characters χ) (hb : Waves R M χ a) (k : I)
    (hk : ∀ x, χ k x = 1) (hs : ∀ i, i ≠ k → ∃ u, χ i u = -1) :
    Box R M (fun t => a t k) := by
  classical
  obtain ⟨s,ht⟩ := exists_seq_tendsto (atTop:Filter (Finset I))
  choose b hh he using fun n => hb.finite h k hk hs (s n)
  have hb' (n : ℕ) : Box R M (fun t => ∑' i, b n t i) := by
    simpa [h.start] using (hh n).2 0
  refine Box.pass hb' ?_
  intro t ht'
  have hu : ∑' i, (if i=k then a t k else 0) = a t k := by simp
  rw [← hu]
  refine tendsto_tsum_of_dominated_convergence (hb.1 _ ht').norm (fun i => ?_)
    (Eventually.of_forall fun n i => (he n t).2.2 i)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop {i})] with n hn
  by_cases hi : i=k
  · subst i;simp [(he n t).1]
  simp [hi,(he n t).2.1 i (singleton_subset_iff.mp hn) hi]

end Air
end Plaquette
