module

public import Plaquette.DiskGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform signed response of Euler products follows by adding the per-step margins. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


theorem walk_gain (ha : Big a) (hq : 0 < q) (hu : q ≤ 1)
    (ht : along q t u i) (hw : ∀ j ≤ i, pos t u j ≤ 1/a^2)
    (hs : s ∈ Set.Icc a (2*a)) (hy : y ∈ Set.Icc (1/2:ℝ) 1)
    (hc : (ceiling q u i - 1)*mass q ≤ 1/40000) (he : z*u = |u|) (n : ℕ) :
    i* |u| /20000 ≤ z * Seed.slopeSum s y (band (i*(2*(n+1)))) (walk (2*(n+1)) t u i) := by
  induction i with
  | zero => simp [Seed.slopeSum,walk]
  | succ i ih =>
    have hb := ht.earlier (Nat.le_succ i)
    have hv : ceiling q u i - 1 ≤ ceiling q u (i+1) - 1 :=
      by linarith only [ceil_mono hq u (Nat.le_succ i)]
    have hd : (ceiling q u i - 1)*mass q ≤ 1/40000 :=
      (mul_le_mul_of_nonneg_right hv (mass_pos hq).le).trans hc
    have h₁ := ih hb (fun _ hj => hw _ (hj.trans (Nat.le_succ i))) hd
    have h₂ := walk_cost hq hu hb (2*(n+1))
    have h₃ := touch_gain ha hq hu (ht _ le_rfl) (hw _ le_rfl) hs hy
      ((mul_le_mul_of_nonneg_right (show price (rate q) (i*(2*(n+1)))
        (walk (2*(n+1)) t u i) ≤ ceiling q u i - 1 by linarith only [h₂])
        (mass_pos hq).le).trans hd) n
    rw [walk,Nat.succ_mul]
    unfold advance
    rw [slope_add,slope_scale,(small_walk ..).slope_eq (Nat.le_add_right _ _),mul_add,
      ← mul_assoc z u,he,Nat.cast_succ]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (abs_nonneg u)]

end Theta
end Plaquette
