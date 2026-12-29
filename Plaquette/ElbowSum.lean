module

public import Plaquette.ElbowPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Restoring the signed sum over all electronic windings in the two-point function. -/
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

variable {w : Winding} {W : ℕ → Winding → ℝ} {V : ∀ n, Mark n → Winding → ℝ}
  {α ε m : ℕ → ℝ} {c : ℝ} {U : ∀ n, Family n}

structure Measured (C : Winding → ℝ) (M : Mark n → Winding → ℝ) (D Y K : ℝ) : Prop where
  pos : 0 < D
  price : D ≤ K
  vacuum : HasSum C (1/D)
  pair : ∀ p, HasSum (M p) (Y/D)
  bound : Decay K C M

theorem Measured.total {D Y K s : ℝ} {C : Winding → ℝ} {M : Mark n → Winding → ℝ}
    (h : Measured C M D Y K) : ∑' w, gap M C s w = (16*Y-s)/D := by
  have hh := ((hasSum_sum (s:=univ) (fun p _ => h.pair p)).div_const ((side n:ℝ)^2)).sub
    (h.vacuum.mul_left s)
  refine hh.tsum_eq.trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,count,Nat.cast_mul,Nat.cast_pow]
  push_cast
  have hn := volume n
  have hD := h.pos
  field_simp

theorem limit (h : Fits a b l U W V α ε) (ha : Big a) (hb : 2*a ≤ b)
    (he : Tendsto ε atTop (𝓝 0))
    (hm : Tendsto (fun n => α n*signal a l (U n)) atTop (𝓝 c)) {K : ℝ}
    (ht : ∀ᶠ n in atTop, ∃ D, Measured (W n) (V n) D (m n) K) :
    Tendsto m atTop (𝓝 (c/16)) := by
  let s := fun n => α n*signal a l (U n)
  let g := fun n => ∑' w, gap (V n) (W n) (s n) w
  have hg : Tendsto g atTop (𝓝 0) :=
    total_gap h ha hb he hm (ht.mono fun _ hn => hn.choose_spec.bound)
  have hx : Tendsto (fun n => 16*m n - s n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hz : Tendsto (fun n => |g n| * K) atTop (𝓝 0) := by simpa using hg.abs.mul_const K
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hz
    filter_upwards [ht] with n hn
    obtain ⟨D,hD⟩ := hn
    have hh := mul_le_mul_of_nonneg_left hD.price (abs_nonneg (g n))
    refine le_trans (le_of_eq ?_) hh
    rw [show g n = (16*m n-s n)/D from hD.total,abs_div,abs_of_pos hD.pos,div_mul_cancel₀ _ hD.pos.ne']
    rfl
  have hy := (hx.add hm).div_const 16
  simp only [s,sub_add_cancel,zero_add] at hy
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (16:ℝ) ≠ 0)] using hy

end Elbow
end Plaquette
