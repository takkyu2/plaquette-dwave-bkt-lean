module

public import Plaquette.Monopole
public import Plaquette.MaxPrinciple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! A sharp one-source bound at every edge and an explicit small-field test in the presence of two charges. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem slope_top (a : Bool) (x : Site n) :
    (along n a *ᵥ pole 0) x ≤ drop n := by
  refine weak_max (f:=along n a *ᵥ pole 0) (-step a) ?_ ?_ x
  · rw [along_at,neg_add_cancel,reversal,quarter]
  intro z hz
  have hne : z+step a ≠ 0 := by
    intro he
    have he' : z = -step a := eq_neg_of_add_eq_zero_left he
    rw [he',along_at,neg_add_cancel,reversal,quarter] at hz
    exact lt_irrefl _ hz
  rw [mulVec_mulVec,(along_lap n a).eq,← mulVec_mulVec,along_at,single_drop,
    single_drop,ite_eq_right hne]
  split <;> linarith

theorem slope_abs (a : Bool) (x y : Site n) :
    |(along n a *ᵥ pole y) x| ≤ 1/4 := by
  have hu : drop n ≤ 1/4 := by
    unfold drop
    linarith [one_div_pos.mpr (vol_pos n)]
  rw [along_at,relocate (x+step a) y,relocate x y,show x+step a-y=x-y+step a by abel,abs_le]
  have h := (slope_top a (x-y)).trans hu
  have h' := (slope_top a (-(x-y+step a))).trans hu
  rw [along_at] at h
  rw [along_at,show -(x-y+step a)+step a=-(x-y) by abel,reversal,reversal] at h'
  exact ⟨by linarith,h⟩

theorem slope_far (a : Bool) (x y : Site n) :
    (1+(R (x-y):ℝ))*|(along n a *ᵥ pole y) x| ≤ 336000 := by
  have he := sharp_green (is:=[a]) (by simp) (by simp) x y
  norm_num [deriv_step,deriv_nil] at he
  rw [← mulVec_mulVec] at he
  exact he

theorem slope_tiny (a : Bool) {x y : Site n} (h : 6720000 ≤ R (x-y)) :
    |(along n a *ᵥ pole y) x| ≤ 1/20 := by
  have hh : (6720000:ℝ) ≤ R (x-y) := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < 1+(R (x-y):ℝ) by positivity)
  linarith [slope_far a x y]

/- Short-coordinate representation as in QXY/Across (Apache-2.0). -/
theorem short_repr (x : Coord n) : x = (rad x:Coord n) ∨ x = -(rad x:Coord n) := by
  unfold rad
  rcases le_total x.val (side n - x.val) with h|h
  · left
    rw [min_eq_left h,ZMod.natCast_zmod_val]
  right
  rw [min_eq_right h,Nat.cast_sub (ZMod.val_lt x).le,ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_sub,neg_neg]

theorem shifted (x : Coord n) (k : ℕ) :
    rad (x+(k:Coord n)) ≤ rad x+k ∧ rad (x-(k:Coord n)) ≤ rad x+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,← sub_sub]
    have h₁ := rad_step (x+(k:Coord n))
    have h₂ := rad_step (x-(k:Coord n)-1)
    rw [sub_add_cancel] at h₂
    omega

theorem radial_triangle (x y : Coord n) : rad (x-y) ≤ rad x + rad y := by
  rcases short_repr y with he|he
  · exact (congrArg (fun z => rad (x-z)) he).trans_le (shifted x _).2
  refine (congrArg (fun z => rad (x-z)) he).trans_le ?_
  simpa only [sub_neg_eq_add] using (shifted x (rad y)).1

theorem triangle (x y : Site n) : R (x-y) ≤ R x + R y := by
  simp only [R,Prod.fst_sub,Prod.snd_sub]
  have h := radial_triangle x.1 y.1
  have h' := radial_triangle x.2 y.2
  omega

theorem pair_field (a : Bool) {x y : Site n} (he : 13440000 ≤ R (x-y))
    (z : Site n) {w : ℝ} (hw : |w| ≤ 3/100) :
    |(along n a *ᵥ (pole x - pole y)) z + w| ≤ 33/100 := by
  have ht := triangle (z-y) (z-x)
  rw [show z-y-(z-x)=x-y by abel] at ht
  rw [mulVec_sub,Pi.sub_apply]
  refine (abs_add_le ..).trans ((add_le_add (abs_sub ..) hw).trans ?_)
  rcases (show 6720000 ≤ R (z-x) ∨ 6720000 ≤ R (z-y) by omega) with h|h
  · linarith [slope_tiny a h,slope_abs a z y]
  linarith [slope_abs a z x,slope_tiny a h]

end Height
end Plaquette
