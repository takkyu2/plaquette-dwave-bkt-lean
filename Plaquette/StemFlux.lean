module

public import Plaquette.StemSeam
public import Plaquette.GrowFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact seam number and a uniform Gaussian lower bound for a marked insertion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

variable {w : Winding} {K : ℝ}

def Little (w : Winding) := ∀ c, |(w c:ℝ)| ≤ 1

theorem jump_dir (D : ℕ) (p : Mark n) (c : Bool) :
    dir (jump D p) c = count D p c * charge p.2.2 := by
  induction D with
  | zero => simp [dir,winding,jump,count,Pi.single_apply]
  | succ D ih =>
    rw [show jump (D+1) p = jump D p + Pi.single (ray p (D+1)) (charge p.2.2) by
          rw [jump,jump,sum_range_succ],dir_add,Pi.add_apply,ih,
        show count (D+1) p c = count D p c + cross c (ray p (D+1),false) by
          rw [count,count,sum_range_succ],add_mul]
    simp [dir,winding,Pi.single_apply]

theorem jump_flux (p : Mark n) (h : 2*(D+1) ≤ side n) :
    ∃ w, dir (jump D p) = twice w ∧ Little w := by
  refine ⟨fun c => if p.2.2 then -count D p c else count D p c,?_,?_⟩
  · ext c
    rw [jump_dir,twice]
    cases p.2.2 <;> simp [charge] <;> ring
  intro c
  rcases count_unit p c h with hc|hc <;> cases p.2.2 <;> simp [hc]

theorem few : ∀ᶠ n in atTop, ∀ w, Little w → Horizon.near n (twice w) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp 4)
  filter_upwards [eventually_ge_atTop N] with n hn w hw
  have h : (N:ℝ) ≤ side n := by exact_mod_cast show N ≤ side n by unfold side;omega
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) (hN.trans_le h)
  rw [size_twice]
  unfold Harmonic.size
  linarith [hw false,hw true]

theorem wind_floor (hw : Little w) (hK : 1000 ≤ K) (x y : Site n) :
    99/100 ≤ Horizon.wind K x y w := by
  have hb (c : Bool) : Height.drift x y w c ^ 2 ≤ 4 := by
    have hh := Height.drift_le c x y w
    rw [← sq_abs]
    nlinarith [hw c,abs_nonneg (Height.drift x y w c)]
  unfold Horizon.wind
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [Fintype.sum_bool,← sub_le_iff_le_add,le_div_iff₀ (by linarith)]
  linarith [hb false,hb true]

end Stem
end Plaquette
