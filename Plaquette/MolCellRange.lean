module

public import Plaquette.MolCellPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Size-independent exchange constants on the closed parameter window. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

def outside (l : Levels) (o : Bool) (γ : ℝ) := offset l o + Zw l o * γ^2

theorem adjust_cost (l : Levels) (o : Bool) (hγ : |γ| ≤ 201/500) :
    |outside l o γ| ≤ 806 := by
  have e : |γ|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
  have k := (channel_cost l o).2
  rw [outside]
  refine (abs_add_le ..).trans ((add_le_add (offset_cost ..) ?_).trans (by norm_num : (45:ℝ)+100 ≤ 806))
  rw [abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) e).trans k

def tax (J : Type) [Fintype J] (L R : Rep κ) (l : Levels) (_U _d γ : ℝ) :=
  (-slope J (rates l).J (rates l) γ/2) • (L.atSite volts + R.atSite volts) +
    (-(offset l (between L R) + shiftCost J (rates l).J (rates l) γ)) • (1:Sq κ)

def taxPrice := 200 * (‖volts‖ + ‖volts‖) + 1200

theorem field_price (J : Type) [Fintype J] [Nonempty J]
    (q : Twins.Mix) (hγ : |γ| ≤ 201/500) :
    |-slope J q.J q γ/2| ≤ 200 ∧ |shiftCost J q.J q γ| ≤ 1000 := by
  have h : 2 ≤ population J := population_min J
  have hm : 0 < population J - 1 := by linarith
  have n : 0 ≤ population J := by linarith
  have v : |q.J*(1+q.v)| ≤ 160 := by
    rw [abs_le];constructor <;> nlinarith [q.scale.1,q.scale.2,q.length.1,q.length.2]
  have x : |q.J*(1-q.j)| ≤ 100 := by
    rw [abs_le];constructor <;> nlinarith [q.scale.1,q.scale.2,q.pair.1,q.pair.2]
  have z : |q.J*(q.v-q.w)| ≤ 100 := by
    rw [abs_le];constructor <;>
      nlinarith [q.scale.1,q.scale.2,q.length.1,q.length.2,q.stagger.1,q.stagger.2]
  have p : |selfTerm q.J q| ≤ 100 := by
    simp only [selfTerm,factorX,factorZ,Bool.false_eq_true,ite_false]
    rw [abs_le];constructor <;> linarith [abs_le.mp x,abs_le.mp z]
  have f : |q.J*(1+q.v)*γ| ≤ 160 := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans v
  have g : |q.J*(1+q.v)*γ^2| ≤ 160 := by
    rw [sq,← mul_assoc,abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans f
  rw [slope,shiftCost,abs_div,abs_neg,abs_div,abs_div,abs_of_pos hm,abs_mul,abs_of_nonneg n,
    abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2),
    div_le_iff₀ hm,div_le_iff₀ hm]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left f n,h]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg n]
  linarith only [mul_le_mul_of_nonneg_left g n,p,h]

theorem tax_cost (J : Type) [Fintype J] [Nonempty J] [Nonempty κ]
    (_h : Matches l U d) (hγ : |γ| ≤ 201/500) (L R : Rep κ) :
    ‖tax J L R l U d γ‖ ≤ taxPrice := by
  have hv (L : Rep κ) := embedded_norm L.atSite (fun _ => (L.tr _).symm) volts
  obtain ⟨ha,hb⟩ := field_price J (rates l) hγ
  have hh : |-(offset l (between L R) + shiftCost J (rates l).J (rates l) γ)| ≤ 1200 := by
    rw [abs_neg]
    exact (abs_add_le ..).trans ((add_le_add (offset_cost ..) hb).trans (by norm_num))
  have ht := by_scale hh (norm_one (α:=Sq κ)).le
  rw [mul_one] at ht
  exact plus_cap (by_scale ha (plus_cap (hv L) (hv R))) ht

end Cellar
end Mol
end Plaquette
