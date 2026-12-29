module

public import Plaquette.MolLine
public import Plaquette.MolSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Arbitrary time-ordered words with uniform error thresholds for the two-orientation gas. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} {κ : Type} [Fintype κ] [DecidableEq κ]
  {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}
  {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}
  {F G : Finset (Tag J)} {k : ℤ}

def Regular (J : Type) [Fintype J] [DecidableEq J] (p : ℕ) (ε : ℝ) :=
  dropCost (pop J) p ≤ ε ∧ p*(2/pop J) ≤ ε ∧
    ∀ ⦃t q w r γ⦄, Range t q w r γ → Moves (oven J t q γ) ε

theorem regular_after (p : ℕ) (he : 0 < ε) :
    ∃ m : ℝ, ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      m ≤ pop J → Regular J p ε := by
  have hh : Tendsto (fun m : ℝ => (p:ℝ)*(2/m)) atTop (𝓝 0) := by
    simpa only [mul_zero,id_eq] using ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop
      (tendsto_id (α:=ℝ))).const_mul (p:ℝ)
  have hd : Tendsto (fun m : ℝ => dropCost m p) atTop (𝓝 0) := by
    simpa only [dropCost,mul_zero,add_zero] using hh.add (shrink_delay.const_mul 4)
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((hd.eventually (gt_mem_nhds he)).and
    (hh.eventually (gt_mem_nhds he)))
  obtain ⟨b,hb⟩ := moving he
  refine ⟨max a b,fun J _ _ _ hm => ?_⟩
  obtain ⟨hc,hf⟩ := ha _ (le_trans (le_max_left ..) hm)
  exact ⟨hc.le,hf.le,fun _ _ _ _ _ h => hb J (le_trans (le_max_right ..) hm) h⟩

theorem Regular.sample [Nonempty J] (h : Regular J p ε) (ht : Range t q w r γ)
    (hp : l ≤ p) (hm : Motion (oven J t q γ) l 1 X Y)
    {k : ℤ} (hl : Line J r γ l Y k a) :
    |X.trace / (exp (oven J t q γ)).trace - filterCharge k a| ≤ 2*l*ε := by
  refine (abs_sub_le _ _ _).trans ((add_le_add
    (hm.time (oven_sym ..) (h.2.2 ht)) (value_line hl ht hp)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) l)]

end Twins
end Crown
end Plaquette
