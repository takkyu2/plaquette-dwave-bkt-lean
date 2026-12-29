module

public import Plaquette.ResponsePkt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All estimates use finite sums before and after the scale change. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}


theorem pulse_times (g : Zoom n j k b) (hh : 0 < h) :
    price2 (lengthR j) h * dial k ^ 2 ≤ token h b ^ 2 := by
  have hr := lengthR_pos j
  have hb := g.pos
  rw [price2,← mul_pow]
  refine pow_le_pow_left₀ (by have := dial_pos k; positivity) ?_ _
  rw [dial,g.step,token]
  field_simp; norm_num

theorem pulse_cubic (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1) :
    price2 (lengthR j) h * dial k ^ 3 ≤ token h b ^ 3 := by
  rw [pow_succ,pow_succ (token ..),← mul_assoc]
  refine mul_le_mul (pulse_times g hh) ?_ (dial_pos _).le (sq_nonneg _)
  rw [dial,g.step,mul_comm b,token,← div_div]
  apply div_le_div_of_nonneg_right _ g.pos.le
  exact div_le_div₀ (by norm_num) (by norm_num) hh (hu.trans (one_length j))

def residual (P : Packet n) (o : Site n) :=
  withoutOne P - project P o

def lossRest (b s h : ℝ) := 34*Real.exp 1*token h b ^ 3 + damp s

variable {P : Packet n}

theorem Bound.rest (d : Bound s h j X P N) (a : Balanced P) (g : Zoom n j k b)
    (hh : 0 < h) (hu : h ≤ 1) (hs : 0 < s) (hX : SmallAt j X o) :
    Bound s h k X (residual (Test.evolve (part n j k) P) o) (lossRest b s h*N) := by
  have hn := d.nonneg
  have := token_pos hh g.pos
  have := damp_pos s
  refine ⟨by unfold lossRest; positivity,?_⟩
  intro T M H
  rw [residual,act_sub,withoutOne,act_sub,act_smul,act_unit]
  have he := d.gap_le g hh hu hX H
  dsimp only at he
  rw [norm_sub_rev] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (d.quadratic_step a g hh hu hs hX H) he).trans ?_)
  have hm := H.nonneg
  unfold lossThree lossRest
  linarith only [mul_le_mul_of_nonneg_left (pulse_cubic g hh hu)
    (show 0 ≤ M*N*Real.exp 1 by positivity)]

theorem Bound.project_le (d : Bound s h j X P N) (g : Zoom n j k b)
    (hh : 0 < h) (hu : h ≤ 1) (hX : SmallAt j X o) :
    Bound s h k {o} (project (Test.evolve (part n j k) P) o) (36*Real.exp 1*token h b^2*N) := by
  have hn := d.nonneg
  refine ⟨by positivity,?_⟩
  intro T M H
  simp only [project,cross,act_add,act_smul,act_sub]
  have hm := d.amplitude_le g.scale_lt.le hh hX g.fits_moment
  have he {U : Z n} (hu' : UnitMode o U) :=
    (hu'.cost hh.le hu g.fits g.dial_le (mem_singleton_self o) s).cost H
  refine (three_price (mul_nonneg (sq_nonneg _) hn) (hm ..) (hm ..) (hm ..)
    (he (mode_basis ..)) (he (mode_basis ..)) (half_diff (he (mode_add ..)) (he (mode_sub ..)))).trans ?_
  have hv := H.nonneg
  have hh' := pulse_times g hh
  unfold price2 at hh'
  linarith only [mul_le_mul_of_nonneg_left hh'
    (show 0 ≤ M*N*Real.exp 1 by positivity)]

theorem Balanced.rest (d : Balanced P) (o : Site n) : Balanced (residual P o) :=
  (d.sub ((Balanced.unit _).scale _)).sub (project_bal P o)

theorem On.rest (d : On X (margin j+2) P) (hx : o ∈ X) :
    On X (margin j+2) (residual P o) :=
  (d.sub ((On.unit ..).scale _)).sub ((project_on ..).mono
    (singleton_subset_iff.mpr hx) (by unfold margin; have := span_pos j; omega))
end Test
end Plaquette
