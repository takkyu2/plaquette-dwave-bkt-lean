module

public import Plaquette.TriangleTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A single normalization works for all Hamiltonians, temperatures, volumes, cells and times. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


open Time
variable [Nonempty κ] {g t : ℝ}


open Surface Filter Topology

def smeared (g : ℝ) (i : I) := shot (G.ham g) (G.channels i)

theorem sample_free (hg : 0 ≤ g) (i : I) {n : ℕ} (hn : 0 < n) :
    Estimate (G.ham g) 80 1 (sample (G.ham g) (G.channels i) n) := by
  rw [sample_eq]
  apply Estimate.mono _ (total_cost hn zero_le_one)
  refine Estimate.many fun j hj => Estimate.many fun k hk => ?_
  obtain ⟨ha,ht,hb,h⟩ := gaps hj hk
  have he := (G.exposure_cost hg ha ht hb h i).comparison.exactCost.smul (2*dt n^2)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*dt n^2)] at he
  exact he

theorem sample_price (hg : 0 ≤ g) (hε : g ≤ 1/10^18) (i : I) {n : ℕ} (hn : 0 < n) :
    Estimate (G.ham g) 4176 (1/10^10)
      (G.sand g (sample (G.ham g) (G.channels i) n) -
        G.sand g (factorAt n • G.snapshot g i)) := by
  rw [sample_eq,factorAt,sumsOver,mul_smul]
  simp only [sand,Finset.smul_sum,sum_smul,Finset.mul_sum,Finset.sum_mul,
    ← sum_sub_distrib,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  apply Estimate.mono _ (total_cost hn (by norm_num : (0:ℝ) ≤ 1/10^10))
  refine Estimate.many fun j hj => Estimate.many fun k hk => ?_
  obtain ⟨ha,ht,hb,h⟩ := gaps hj hk
  have he := (G.recenter hg hε ha ht hb h i).smul (2*dt n^2)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*dt n^2),sand,sand,Matrix.mul_smul,
    Matrix.smul_mul] at he
  exact he

theorem smeared_price (hg : 0 ≤ g) (i : I) :
    Estimate (G.ham g) 80 1 (G.smeared g i) := by
  apply Estimate.closed _ tendsto_const_nhds (sample_limit _ _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using G.sample_free hg i hn

omit [Nonempty κ] [DecidableEq E] in
theorem sand_limit {f : ℕ → Sq κ} {X : Sq κ} (hf : Tendsto f atTop (𝓝 X)) (g : ℝ) :
    Tendsto (fun n => G.sand g (f n)) atTop (𝓝 (G.sand g X)) :=
  (tendsto_const_nhds.mul hf).mul tendsto_const_nhds

end Net
open Surface Filter Topology

def strength := Classical.choose factor_exists
theorem strength_floor : 0.185 ≤ strength := (Classical.choose_spec factor_exists).1
theorem strength_pos : 0 < strength := lt_of_lt_of_le (by norm_num) strength_floor
theorem strength_inv : strength⁻¹ ≤ 6 :=
  (inv_anti₀ (by norm_num) strength_floor).trans (by norm_num)


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


open Time
variable [Nonempty κ] {g : ℝ}

theorem smeared_snapshot (hg : 0 ≤ g) (hε : g ≤ 1/10^18) (i : I) :
    Estimate (G.ham g) 4176 (1/10^10)
      (G.sand g (G.smeared g i) - G.sand g (strength • G.snapshot g i)) := by
  obtain ⟨φ,hφ,hm⟩ := (Classical.choose_spec factor_exists).2
  have hh := (sample_limit (G.ham g) (G.channels i)).comp hφ.tendsto_atTop
  apply Estimate.closed _ tendsto_const_nhds ((G.sand_limit hh g).sub
    (G.sand_limit (hm.smul tendsto_const_nhds) g))
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop (0:ℕ))]
    with n hn using G.sample_price hg hε i hn

def unitShot (g : ℝ) (i : I) := strength⁻¹ • G.smeared g i

theorem shot_price (hg : 0 ≤ g) (i : I) :
    Estimate (G.ham g) 80 6 (G.unitShot g i) := by
  apply ((G.smeared_price hg i).smul _).mono
  rw [abs_inv,abs_of_pos strength_pos,mul_one]
  exact strength_inv

theorem shot_move (hg : 0 ≤ g) (hε : g ≤ 1/10^18) (i : I) :
    Estimate (G.ham g) 4176 (6/10^10)
      (G.sand g (G.unitShot g i) - G.sand g (G.snapshot g i)) := by
  have he := (G.smeared_snapshot hg hε i).smul strength⁻¹
  simp only [sand,Matrix.mul_smul,Matrix.smul_mul,smul_sub,inv_smul_smul₀ strength_pos.ne',
    abs_inv,abs_of_pos strength_pos] at he
  rw [sand,unitShot,Matrix.mul_smul,Matrix.smul_mul]
  exact he.mono (by linarith only [strength_inv])


end Net
end Lattice
end Plaquette
