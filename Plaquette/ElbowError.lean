module

public import Plaquette.ElbowResponse
public import Plaquette.ElbowCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The response per unit area is asymptotically independent of any bounded winding, in unnormalized form. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

open Coarse.Sky
variable {w : Winding}

def noise (a R : ℝ) (n : ℕ) := 4 / window n a R / (side n:ℝ)^2

theorem noise_limit (a R : ℝ) : Tendsto (noise a R) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (side n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<19/10)).comp ht
  have hl : Tendsto (fun n => 4/(R*early a)*(side n:ℝ)^(-(19/10:ℝ))) atTop (𝓝 0) := by
    simpa using hp.const_mul (4/(R*early a))
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have h : 0 < (side n:ℝ) := by unfold side;positivity
  rw [noise,Coarse.Sky.window,div_div,← Real.rpow_two (side n:ℝ),
    mul_assoc (R*early a),← Real.rpow_add h,show -(1/10:ℝ)+2=19/10 by norm_num,
    Real.rpow_neg h.le,← div_eq_mul_inv,div_div]

def response (l : Form) (F : Family n) (w : Winding) :=
  moment l F w / loop (F ∅) 0 / (side n:ℝ)^2

theorem compare (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b)
    (hs : ∀ X, Summable (F X univ)) (l : Form)
    (ht : Track.Rain.Stage n a) (hw : Horizon.near n (twice w)) :
    |response l F (twice w) - signal a l F * (loop (F ∅) (twice w) / loop (F ∅) 0)| ≤
      noise a (radius b l) n := by
  have hp : loop (F ∅) 0 ≠ 0 := by
    rw [at_zero ha (hf.cost ha hb)]
    exact ((hf.cost ha hb).bulk_pos ha).ne'
  have hz : loop (addPaths l F 0) 0 ≠ 0 := by rwa [no_paths]
  have hh := (at_origin hs l (twice w)).div (at_origin hs l 0) hz
  have hd := quotient_bound
    (window_pos ha (radius_pos (ha.trans (show a ≤ b by linarith [ha.pos])) l) n)
    hz (pair hf ha hb l ht hw) hh
  rw [no_paths] at hd
  rw [signal_eq hf ha hb hs,response,noise]
  refine le_trans ?_ (div_le_div_of_nonneg_right hd (sq_nonneg (side n:ℝ)))
  conv_rhs => rw [← abs_of_nonneg (sq_nonneg (side n:ℝ)),← abs_div]
  exact le_of_eq (congrArg abs (by field_simp))

end Elbow
end Plaquette
