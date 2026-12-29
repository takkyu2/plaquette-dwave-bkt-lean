module

public import Plaquette.Damp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The scalar subtraction map on a small label. The estimate applies in particular to insertions without reversal symmetry. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def lossOne (b s h : ℝ) := 2*Real.exp 1*token h b + damp s
def subtractOne (T : Tagged n → ℂ) (z : Tagged n) := T z - T 0*clear z

theorem first_regular (H : Regular T) : Regular (subtractOne T) :=
  H.sub ((clear_regular n).scale _)

theorem one_guard (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1) (hs : 0 < s)
    (hX : SmallAt j X o) (H : Guard s h k X T M) :
    Guard s h j X (fun z => cook (part n j k) z * subtractOne T z) (M*lossOne b s h) := by
  have ht := token_pos hh g.pos
  have hm := H.nonneg
  refine ⟨(cook_regular _).mul (first_regular H.regular),
    mul_nonneg hm (by unfold lossOne; have := damp_pos s; positivity),?_⟩
  intro z m I η p q d
  have hv := fee_pos h j I p q
  by_cases hc : m = 0
  · subst m
    have hz : clear z = 1 := by rw [d.write]; simp [tag,clear]
    rw [subtractOne,hz,mul_one]
    exact (difference_fee g hh hu d hX H).trans
      ((show 2*(M * Real.exp 1 * chargeFee h j I p q * token h b) =
         M*(2*Real.exp 1*token h b)*chargeFee h j I p q by ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (damp_pos s).le) hm) hv.le))
  have hz : clear z = 0 := by
    rw [d.write,clear,ite_eq_right (show (tag m (curl I) η).1 ≠ 0 from hc)]
  rw [subtractOne,hz,mul_zero,sub_zero]
  exact (test_nonzero g hs d hX hc H).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show 0 ≤ 2*Real.exp 1*token h b by positivity)) hm) hv.le)

def withoutOne (P : Packet n) := P - fixed P • (1:Packet n)

theorem one_act (P : Packet n) (T : Tagged n → ℂ) :
    act (withoutOne P) T = act P (subtractOne T) := by
  have he : subtractOne T = T - T 0 • clear := rfl
  rw [withoutOne,act_sub,act_smul,act_unit,he,map_sub,map_smul,smul_eq_mul,fixed,mul_comm]

theorem Bound.scalar_step {P : Packet n} (u : Bound s h j X P N)
    (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1) (hs : 0 < s) (hX : SmallAt j X o) :
    Bound s h k X (withoutOne (Test.evolve (part n j k) P)) (lossOne b s h*N) := by
  refine ⟨mul_nonneg (by unfold lossOne; have := damp_pos s; have := token_pos hh g.pos; positivity)
    u.nonneg,?_⟩
  intro T M H
  rw [one_act,evolve_test,← mul_assoc]
  exact u.cost (one_guard g hh hu hs hX H)

end Test
end Plaquette
