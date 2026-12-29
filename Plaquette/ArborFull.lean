module

public import Plaquette.ArborProject
public import Plaquette.JadeThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pass to the complete electronic currents after the zero-winding projection. -/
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

def bulk (a : ℝ) (F : Errors n) :=
  exactSum a (packet (coat a F)) (0 : Site n) 0 0

theorem unmarked (j : Current n) : Source 0 0 j ↔ closed j := by
  simp only [Source,Height.source,sub_self,smul_zero]
  exact ⟨fun h f => by simp [Height.out_as_net,h],Height.closed_net⟩

theorem bulk_sum (ha : Big a) (hc : Seed.Coat.budget a (coat a F)) :
    HasSum (fun j => if legal j then mask F univ j else 0) (bulk a F) := by
  have hz : twice 0 = 0 := by ext b; simp [twice]
  have hs : Function.support (fun j => if legal j then mask F univ j else 0) ⊆
      {j | dir j = twice 0} := by
    intro j hj
    by_cases h : legal j
    · exact h.2.trans hz.symm
    exact (hj (ite_eq_right h)).elim
  rw [← hasSum_subtype_iff_of_support_subset hs]
  have hh := current_has hc ha (0:Site n) 0 0
  refine hh.congr_fun fun j => ?_
  have he : dir j.val = 0 := j.property.trans hz
  simp only [Function.comp_apply,legal,he,and_true,mask,unmarked,coat_recover]
  split_ifs <;> tauto

theorem bulk_limit (ha : Big a) (hc : Seed.Coat.budget a (coat a F)) :
    Tendsto (fun N => finite (mask F) N univ) atTop (𝓝 (bulk a F)) :=
  (bulk_sum ha hc).comp (Angular.reach n)

theorem finite_empty (hF : Inputs F) (N : ℕ) : finite F N ∅ = 1 := by
  have hl : legal (0:Current n) := ⟨fun f => by simp [outflow],by ext; simp [dir,winding]⟩
  simp [finite,hl,hF.1]

theorem Costed.finite_pos (h : Costed a F) (ha : Big a) (hn : Bright a N) (S : Part n) :
    0 < finite F N S := by
  have hv := (h.finite_ratio ha hn (empty_subset S)).2
  rw [finite_empty h.1] at hv
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hv) (Real.exp_pos _).le

theorem Costed.bulk_pos (h : Costed a F) (ha : Big a) : 0 < bulk a F := by
  have hh := bulk_limit ha h.2.1
  have hv : ∀ᶠ N in atTop, 1 ≤ Real.exp ((↑(univ : Part n).card:ℝ)*rentSum a) *
      finite (mask F) N univ := by
    filter_upwards [bright ha] with N hn
    simpa only [finite_empty h.masked.1,card_empty,Nat.cast_zero,sub_zero] using
      (h.masked.finite_ratio ha hn (empty_subset univ)).2
  exact pos_of_mul_pos_right (zero_lt_one.trans_le (ge_of_tendsto (hh.const_mul _) hv))
    (Real.exp_pos _).le

end Arbor
end Plaquette
