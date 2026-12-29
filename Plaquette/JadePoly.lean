module

public import Plaquette.JadePhase
public import Plaquette.JadePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reality, factorization, and smallness of each marked set at arbitrary real phases. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

theorem EvenAt.real (hf : EvenAt F) (θ : Bond n → ℝ) (N : ℕ) (A : Part n) :
    polynomial F θ N A = (↑(polynomial F θ N A).re:ℂ) := by
  apply fixed_conj
  rw [polynomial,map_sum]
  have hh (j : Current n) (hj : j ∈ box A (2*N)) : -j ∈ box A (2*N) := by
    obtain ⟨hu,hb⟩ := mem_box.mp hj
    exact mem_box.mpr ⟨fun i hi => by simp [hu i hi],by simpa using hb⟩
  symm
  refine sum_bij' (fun i _ => -i) (fun i _ => -i) hh hh
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro i _
  rw [mod_neg,hf _ _,map_mul,Complex.conj_ofReal]

theorem poly_factor (hf : Inputs F) (θ : Bond n → ℝ) (N : ℕ) :
    Factor (near n) univ (polynomial F θ N) := by
  refine ⟨by simp [polynomial,modulation,hf.1],?_⟩
  intro A _ B _ ha
  rw [polynomial,box_sum ha.disjoint,polynomial,polynomial,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [hf.2 A B ha _ _ (mem_box.mp hj).1 (mem_box.mp hk).1,mod_add,Complex.ofReal_mul]
  ring

theorem poly_small (ha : Big a) (hb : Seed.Coat.budget a F) (θ : Bond n → ℝ) (N : ℕ) (A : Part n) :
    ‖polynomial F θ N A‖ ≤ small a ^ A.card := by
  refine (norm_sum_le ..).trans ((sum_le_sum ?_).trans (hb A (2*N)))
  intro j _
  rw [norm_mul,mod_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_mul_of_one_le_right (abs_nonneg _)
  refine le_trans (le_of_eq (prod_const_one (s:=A)).symm) ?_
  refine prod_cost (fun _ _ => zero_le_one) ?_
  intro e _
  exact Real.one_le_exp_iff.mpr (mul_nonneg (abs_nonneg _) (prices ha).1.le)

end Angular
end Plaquette
