module

public import Plaquette.TestDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A neutral small label has two local dipole expansions. The price of the original direction is retained as a separate bound. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

structure SmallAt (j : ℕ) (X : Label n) (o : Site n) : Prop where
  root : o ∈ X
  localFit : ∀ x ∈ X, R (x-o) ≤ spanR j

structure Zoom (n j k : ℕ) (b : ℝ) : Prop where
  large : 1000 ≤ b
  step : lengthR k = b * lengthR j
  fits : spanR k ≤ side n
  patch : 1000*spanR j < side n

def area (j : ℕ) := 202*spanR j
def outlay (p q : ℝ) := 204*(p+q)

theorem area_length (j : ℕ) : (area j:ℝ) = 202*lengthR j := by
  unfold area lengthR; push_cast; rfl

theorem Zoom.stepN (g : Zoom n j k b) : 1000*spanR j ≤ spanR k := by
  have ht := mul_le_mul_of_nonneg_right g.large (lengthR_pos j).le
  rw [← g.step] at ht
  unfold lengthR at ht
  exact_mod_cast ht

theorem Zoom.scale_lt (g : Zoom n j k b) : j < k := by
  by_contra! he
  have hs := span_mono he
  have hh := g.stepN
  have hp := span_pos j
  omega

theorem Zoom.fits_moment (g : Zoom n j k b) : 4*area j+8 < side n := by
  have hh := g.patch
  have hp := span_pos j
  unfold area; omega

theorem Zoom.packed (g : Zoom n j k b) : 2*area j+1+15*spanR k ≤ margin k := by
  have hh := g.stepN
  have hp := span_pos j
  unfold area margin; omega

theorem Zoom.pos (g : Zoom n j k b) : 0 < b := by linarith [g.large]

theorem Zoom.ratio (g : Zoom n j k b) : lengthR j/lengthR k = b⁻¹ := by
  have := lengthR_pos j
  have := g.pos
  rw [g.step]; field_simp

theorem Paid.centered (d : Paid s j X z 0 I η p q) (hX : SmallAt j X o) :
    AtScale {o} (area j) (lengthR j) 1 (curl I) (outlay p q) ∧
    AtScale {o} (area j) (lengthR j) 1 η (outlay p q) := by
  obtain ⟨hp,hq⟩ := d.nonneg
  have hq₀ := d.total
  rw [Int.cast_zero,mul_zero] at hq₀
  have hv : area j = 2*(margin j+spanR j) := by unfold area margin; omega
  have he : ((margin j+spanR j:ℕ):ℝ) = 101*lengthR j := by
    unfold margin lengthR; push_cast; ring
  rw [hv]
  refine ⟨((d.realPart.center hX.localFit).around (b:=2*(margin j+spanR j)) (by omega)).raise ?_,
    ((d.imagPart.center hX.localFit).neutral (lengthR_pos j) hq₀).raise ?_⟩
  · unfold outlay; linarith
  rw [he,show 2*(101*lengthR j)*(lengthR j)⁻¹=202 by have := lengthR_pos j; field_simp; ring]
  unfold outlay
  linarith

end Test
end Plaquette
