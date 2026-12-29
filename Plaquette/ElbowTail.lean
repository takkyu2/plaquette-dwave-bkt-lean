module

public import Plaquette.ElbowTrace
public import Plaquette.ElbowSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform summability after shifting the seam flux and restoring the electronic normalization. -/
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

variable {O I E : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype E]
  {G : Cell O I E} {β α d₀ K : ℝ} {f g : Fin 4 → O}


open Flux
def bill (q : ℝ) := max (grant q) (scalePrice q * Real.exp 16)

theorem bill_ratio (q : ℝ) : scalePrice q ≤ bill q := by
  have h : 0 < scalePrice q := div_pos (grant_pos q) (Real.exp_pos _)
  exact (le_mul_of_one_le_right h.le (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 16))).trans
    (le_max_right ..)

theorem shifted_price (q : ℝ) (w u : Winding) (hu : ∀ i, |(u i:ℝ)| ≤ 2) :
    scalePrice q * Real.exp (-2 * size (w+twice u)) ≤ bill q * Real.exp (-2 * size w) := by
  have hh (i : Bool) : |(w i:ℝ)| ≤ |((w+twice u) i:ℝ)| + 4 := by
    have he := abs_sub (((w+twice u) i:ℝ)) ((twice u i):ℝ)
    simp only [Pi.add_apply,Int.cast_add,add_sub_cancel_right] at he
    rw [Pi.add_apply,Int.cast_add]
    refine he.trans (add_le_add le_rfl ?_)
    rw [twice,Int.cast_mul,abs_mul]
    norm_num
    linarith [hu i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (div_nonneg (grant_pos _).le (Real.exp_pos _).le)
  unfold size
  linarith [hh false,hh true]

theorem Correct.measured (h : Correct l F G β f g d₀) (hf : Covariant F)
    (hb : 0 ≤ β) (hn : 2*l.length ≤ side n) (p : Mark n) :
    Measured (n:=n) (closedRatio G none β n) (observe l G β f g)
      (emptyW G none β n 0) (value l G β f g p) (bill (bare G β)) := by
  have hk := unrestricted O n
  refine ⟨center_pos G none β hk hb,?_,closed_sum G none β hk,?_,?_,?_⟩
  · have hh := (le_abs_self _).trans (empty_tail G none β hk hb 0)
    exact (show emptyW G none β n 0 ≤ grant (bare G β) by simpa [size] using hh).trans
      (le_max_left ..)
  · intro q
    rw [h.common hf p q,← oriented]
    exact (Equiv.addRight (dir (jump l q))).hasSum_iff.mpr
      (charge_sum G none β hk _ _ _ _)
  · intro w
    exact (closed_ratio_tail G none β hk hb w).trans
      (mul_le_mul_of_nonneg_right (bill_ratio _) (Real.exp_pos _).le)
  intro w q
  obtain ⟨z,hz,hs⟩ := small_jump l q hn
  rw [observe,hz]
  exact (pair_ratio_tail G none β hk hb _ _ _ _ _).trans (shifted_price _ _ _ hs)

end Elbow
end Plaquette
