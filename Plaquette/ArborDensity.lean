module

public import Plaquette.ArborCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pressure per site under the simultaneous current cutoff on a box and on its open patches. -/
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

theorem side_positive (n : ℕ) : 0 < (side n:ℝ) := by unfold side;positivity

theorem density_aux {V W p q d : ℝ} (hb : 0 ≤ b) (hd : 8404 ≤ d)
    (hv : 0 < V) (hw : 0 ≤ V-W) (hl : (V-W)*d ≤ 4202*V)
    (hp : |p| ≤ 2*b) (hq : |V*p-W*q| ≤ 2*(V-W)*b) :
    |p-q| ≤ 33616*b/d := by
  have hd' : 0 < d := by linarith
  have hm : V ≤ 2*W := by linarith only [hl,mul_le_mul_of_nonneg_left hd hw]
  have hu : 0 < W := by linarith
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hw
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 hw
  have hh : |W*(p-q)| ≤ 4*(V-W)*b := by
    rw [abs_le] at hq ⊢
    constructor <;> linarith
  rw [abs_mul,abs_of_pos hu] at hh
  rw [le_div_iff₀ hd',← mul_le_mul_iff_right₀ hu]
  linarith only [mul_le_mul_of_nonneg_right hh hd'.le,mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_right hm hb]

theorem Costed.log_abs (hf : Costed a F) (ha : Big a) (hn : Bright a N) (S : Part n) :
    |Real.log (finite F N S)| ≤ S.card * rentSum a := by
  have hv := (hf.finite_ratio ha hn (empty_subset S)).log
    (hf.finite_pos ha hn _) (hf.finite_pos ha hn _)
  simpa only [finite_empty hf.1,Real.log_one,sub_zero,card_empty,Nat.cast_zero] using hv

def pressureN (F : Errors n) (N : ℕ) :=
  Real.log (finite (mask F) N univ) / (side n:ℝ)^2

theorem Costed.pressure_abs (hf : Costed a F) (ha : Big a) (hn : Bright a N) :
    |pressureN F N| ≤ 2*rentSum a := by
  have hv := hf.masked.log_abs ha hn univ
  rw [card_univ,card_bond,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hv
  rw [pressureN,abs_div,abs_of_pos (pow_pos (side_positive n) _),div_le_iff₀ (pow_pos (side_positive n) _)]
  linarith only [hv]

variable {d : ℕ}
def patchN (G : Errors d) (N : ℕ) := Real.log (openSum G N (patch d)) / (d:ℝ)^2

theorem Consistent.match_log {G : Errors d} (hc : Consistent G F) (hf : Costed a F)
    (ha : Big a) (hn : Bright a N) (hd : 8404 ≤ d) (hl : 2*d^2 < side n) :
    |pressureN F N - patchN G N| ≤ 33616*rentSum a/d := by
  obtain ⟨hu,hv⟩ := area_loss (by omega) hl
  apply density_aux (rentSum_pos a).le (by exact_mod_cast hd) (pow_pos (side_positive n) _) hu hv
    (hf.pressure_abs ha hn)
  have hh := (hf.masked.finite_ratio ha hn (subset_univ (blocks d n))).log
    (hf.masked.finite_pos ha hn _) (hf.masked.finite_pos ha hn _)
  rw [blocks_value hc hf.1 hl,Real.log_pow,blocks_card,card_univ,card_bond] at hh
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hh
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [pressureN,patchN,mul_div_cancel₀ _ (pow_pos (side_positive n) _).ne',
    mul_assoc ((rows d n:ℝ)^2),mul_div_cancel₀ _ (pow_pos hd' _).ne']
  exact hh.trans_eq (by ring)


end Arbor
end Plaquette
