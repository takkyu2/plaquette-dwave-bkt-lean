module

public import Plaquette.SkyAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The spatial symmetries act linearly on the four generators without requiring reality. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

open Picture

theorem Spatial.even (g : Spatial j F) : EvenAt j F := by
  intro X hx T
  have h : F X = (reverseAll n).send (F X) := by
    have he := g.flip X hx
    change F ((same n).label X) = _ at he
    rwa [same_id] at he
  rw [← all_reverse,← h]

theorem Spatial.next (g : Spatial j F) (k : ℕ) (t : ℝ) (ha : 1000*spanR j < side n)
    (hp : Supported j F) : Spatial k (remainder j k F t) := by
  exact ⟨fun o => Picture.remainder _ k t (g.trans o) ha hp,
    Picture.remainder _ k t g.swap ha hp,Picture.remainder _ k t g.mirror ha hp,
    Picture.remainder _ k t g.flip ha hp⟩


theorem add_stripe (e : Picture n) (h : e.Carries j F) (hw : e.value z = z) :
    e.Carries j (F + stripe j z) := by
  intro X hx
  simp only [Pi.add_apply,h X hx,map_add]
  congr 1
  unfold stripe singleSite
  rw [← Equiv.sum_comp e.site,map_sum]
  refine sum_congr rfl fun o _ => ?_
  simp only [← e.point,e.label.injective.eq_iff,apply_ite e.send,mode,e.send_smul,
    e.send_marginal,hw,map_zero]

theorem Spatial.add (g : Spatial j F) (z : ℂ) : Spatial j (F + stripe j z) :=
  ⟨fun o => add_stripe _ (g.trans o) rfl,add_stripe _ g.swap rfl,add_stripe _ g.mirror rfl,
    add_stripe _ g.flip rfl⟩

variable (c : Setup n s h j k b r ρ)
include c
theorem tensor_bound (a : Sized s h j r F M) (g : Round j k F) :
    ‖tensor j k F 0 false false‖ ≤ (1000/h)^2*M := by
  obtain ⟨q,d⟩ := a
  have hp := c.tensor_total d false false
  simp_rw [g.equal _ false] at hp
  rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow] at hp
  have he := d.pay.total c.fit (fun _ hx => (mem_labels.mp hx).1)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(side n:ℝ)^2 by positivity)
  refine hp.trans ?_
  calc
    _ = (1000/h)^2 * (lengthR j^2 * ∑ X ∈ labels n j, paidRate j r id q X) := by
      unfold price2; ring
    _ ≤ (1000/h)^2 * ((side n:ℝ)^2*M) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by ring


theorem delta_le (a : Sized s h j r F M) (g : Round j k F) :
    ‖delta j k F‖ ≤ axisCost h*M := by
  rw [delta,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos ..),axisCost,
    mul_right_comm]
  exact mul_le_mul (tensor_bound c a g) (factor_small c.wide.fits c.wide.dial_le _ _)
    (factor_pos ..).le (mul_nonneg (sq_nonneg _) a.base)

end Coarse.Sky
end Plaquette
