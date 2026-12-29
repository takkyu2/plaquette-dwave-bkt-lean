module

public import Plaquette.AirTwo
public import Plaquette.AirMode
public import Plaquette.MistLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Continuity of the real reference Gaussian in the weighted electron norm. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Fog
open Harmonic Beads Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K r R M : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Seed.Coat.Part n} {u v : Current n}
  {I : Type} [Fintype I] [DecidableEq I]
open Cable

theorem scalar (ha : 1 ≤ a) (he : 0 < ε) (j : ℤ) :
    ∀ᶠ t : ℝ in 𝓝 a, |pairBase t j - pairBase a j| ≤ toll ε j := by
  have hh : ContinuousAt (fun t : ℝ => pairBase t j) a := by
    by_cases hj : Even j
    · have hx : 0 < a := zero_lt_one.trans_le ha
      simp only [pairBase,hj,ite_true,base,Theta.bell,Theta.target]
      fun_prop (disch := positivity)
    simp [pairBase,hj,continuousAt_const]
  exact (hh.tendsto.eventually (Metric.ball_mem_nhds _ (by
    unfold toll;positivity : 0 < toll ε j))).mono (fun _ h => (by
      simpa [Metric.mem_ball,Real.dist_eq] using Metric.ball_subset_closedBall h))

theorem cap (ha : 1 ≤ a) (hab : a ≤ b) (j : ℤ) :
    |pairBase a j| ≤ Real.exp (50*b^2-5/2*|(j:ℝ)|) := by
  by_cases hj : Even j
  · obtain ⟨k,rfl⟩ := even_iff_two_dvd.mp hj
    rw [Circle.base_eq ha,Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (show 0 ≤ Circle.step (2*a^2) k from (Real.exp_pos _).le)]
    have hp := zero_lt_one.trans_le ha
    exact (Circle.step_tail (by positivity) k).trans (Real.exp_le_exp.mpr (by nlinarith))
  rw [pairBase,ite_eq_right hj,abs_zero]
  positivity

def Near (b a t : ℝ) := ∀ j : ℤ, |pairBase t j - pairBase a j| ≤ toll (reserve b) j

theorem close (ha : Big a) (hab : a ≤ b) : ∀ᶠ t : ℝ in 𝓝 a, Big t → t ≤ b → Near b a t := by
  have hp := reserve_pos (ha.trans hab)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(50*b^2-Real.log (reserve b/2)))
  have hh : ∀ᶠ t : ℝ in 𝓝 a, ∀ j : ↥(Theta.band m),
      |pairBase t j.val - pairBase a j.val| ≤ toll (reserve b) j.val :=
    eventually_all.mpr (fun j => scalar ha.one hp _)
  filter_upwards [hh] with t ht ht' htb j
  by_cases he : j ∈ Theta.band m
  · exact ht ⟨j,he⟩
  have hu : (m:ℝ) < |(j:ℝ)| := by exact_mod_cast lt_of_not_ge (mt Theta.mem_band.mpr he)
  have hv : Real.exp (50*b^2-5/2*|(j:ℝ)|) ≤ reserve b/2 * Real.exp (-2*|(j:ℝ)|) := by
    rw [← Real.exp_log (by positivity : 0 < reserve b/2),← Real.exp_add,Real.exp_le_exp]
    linarith
  unfold toll
  exact (abs_sub _ _).trans (by linarith [cap ht'.one htb j,cap ha.one hab j])

end Fog
end Plaquette
