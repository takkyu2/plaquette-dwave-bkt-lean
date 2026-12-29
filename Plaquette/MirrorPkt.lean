module

public import Plaquette.SecondPull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reversal as an exact symmetry of a finite signed sum. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def Balanced (P : Packet n) := ∀ T, act P (fun z => T (-z)) = act P T
variable {P Q : Packet n}
theorem Balanced.add (a : Balanced P) (b : Balanced Q) : Balanced (P+Q) :=
  fun _ => by rw [act_add,a,b,act_add]
theorem Balanced.scale (a : Balanced P) (c : ℂ) : Balanced (c • P) :=
  fun _ => by rw [act_smul,a,act_smul]
theorem Balanced.unit (n : ℕ) : Balanced (1:Packet n) :=
  fun _ => by rw [act_unit,act_unit,neg_zero]

theorem Balanced.mul (a : Balanced P) (b : Balanced Q) : Balanced (P*Q) := by
  intro T
  rw [act_mul,act_mul,← b (fun w => act P (fun z => T (z+w)))]
  congr 1
  funext w
  simp only [neg_add_rev,add_comm (-w)]
  exact a (fun v => T (v+ -w))

theorem cook_even (C : Height.Op n) (z : Tagged n) : cook C (-z) = cook C z := by
  simp [cook,quadratic,pairWith,sum_neg_distrib]

theorem Balanced.evolve (a : Balanced P) (C : Height.Op n) : Balanced (evolve C P) := by
  intro T
  rw [evolve_test,evolve_test,← a (fun z => cook C z * T z)]
  simp only [cook_even]

theorem Balanced.vanish (a : Balanced P) (T : Tagged n → ℂ) :
    act P (neutralOnly (slopeAt T)) = 0 := by
  have he := a (neutralOnly (slopeAt T))
  have hh : (fun z => neutralOnly (slopeAt T) (-z)) = -neutralOnly (slopeAt T) := by
    funext z
    simp only [neutralOnly,Prod.fst_neg,neg_eq_zero,slope_neg,Pi.neg_apply]
    split <;> simp
  rw [hh,map_neg] at he
  exact neg_eq_self.mp he

theorem Balanced.extract (a : Balanced P) (T : Tagged n → ℂ) (o : Site n) :
    act P (reduced o T) =
      act P T - fixed P * T 0 - act P (neutralOnly (response o T)) := by
  have he : reduced o T =
      T - T 0 • clear - neutralOnly (slopeAt T) - neutralOnly (response o T) := by
    funext z
    simp only [reduced,neutralOnly,clear,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [he,map_sub,map_sub,map_sub,map_smul,a.vanish,sub_zero,smul_eq_mul,fixed,mul_comm]

theorem Bound.quadratic_step (u : Bound s h j X P N) (a : Balanced P)
    (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1) (hs : 0 < s)
    (hX : SmallAt j X o) (H : Guard s h k X T M) :
    let Q := Test.evolve (part n j k) P;
    ‖act Q T - fixed Q * T 0 - act Q (neutralOnly (response o T))‖ ≤
      M * lossThree b s h * N := by
  dsimp only
  rw [← (a.evolve _).extract,evolve_test]
  exact u.cost (three_guard g hh hu hs hX H)

end Test
end Plaquette
