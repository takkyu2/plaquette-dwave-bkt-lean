module

public import Plaquette.RoseAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An angular response bound requiring no convergence of unbounded charge moments. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Filter Topology
open Phase (sn cs size)
variable {I : Type} [Fintype I] {j : I → ℝ} {A B X Y : Sq I}

theorem response {ι : ℕ → Type} [∀ n, Fintype (ι n)] {x W : (n : ℕ) → ι n → ℝ}
    {K H : (n : ℕ) → Sq (ι n)} {Z p a b r : ℝ} {z : ℝ → ℝ}
    (hz : 0 < Z) (h : ∀ n, Spin (W n) (K n) (-(H n))) (ht : ∀ n, (K n)ᵀ = -K n)
    (hx : ∀ t, Tendsto (fun n => (x n ⬝ᵥ (cs t (W n)*x n))/Z) atTop (𝓝 (z t)))
    (hd : ∀ t, 0 < t → 2 * (z 0 - z t) ≤ r*t^2)
    (hp : Tendsto (fun n => valueAt (x n) Z (H n)) atTop (𝓝 p))
    (ha : Ceiling (fun n => size (K n *ᵥ x n)/Z) a)
    (hb : Ceiling (fun n => size (H n *ᵥ x n)/Z) b) : p^2 ≤ 4*r*a := by
  obtain ⟨f,hf,he⟩ := ha
  obtain ⟨g,hg,hj⟩ := hb
  have hA := ge_of_tendsto hf (he.mono fun _ hn =>
    (div_nonneg (Phase.size_pos _) hz.le).trans hn)
  have hB := ge_of_tendsto hg (hj.mono fun _ hn =>
    (div_nonneg (Phase.size_pos _) hz.le).trans hn)
  have hc : Tendsto (fun n => size (x n)/Z) atTop (𝓝 (z 0)) := by
    have h0 (n : ℕ) : cs 0 (W n) = 1 := by funext i; simp [cs]
    simpa only [h0,one_mul,size] using hx 0
  apply remove_angle (b:=b)
  intro t ht'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd t ht') (by positivity))
  refine le_of_tendsto_of_tendsto ((hp.const_mul _).pow 2)
    (((hc.sub (hx t)).const_mul _).mul ((hg.const_mul _).add (hf.const_mul _))) ?_
  filter_upwards [he,hj] with n hn hm
  refine ((h n).normalized (ht n) t (x n) Z).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) (mul_le_mul_of_nonneg_left hn (sq_nonneg _))) ?_
  rw [← sub_div,← mul_div_assoc]
  exact div_nonneg ((Phase.size_pos _).trans (Phase.missing ..)) hz.le

end Rose
end Surface
end Plaquette
