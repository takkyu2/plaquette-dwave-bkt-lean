module

public import Plaquette.StemFlux
public import Plaquette.WavePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Read the spin-wave exponent on each path, including paths through a seam. -/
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

open SpinWave Horizon Seed.Circuit
variable {w : Winding} {K ε z X Y : ℝ}

theorem insert_power (h : Gap X (pay a z x y w * (Y:ℂ)) (1/10))
    (hY : 0 < Y) (hw : Little w) (hk : 1000 ≤ Theta.root a z ^ 2) :
    Power (Theta.root a z ^ 2) (R (x-y)) (X/Y/8) := by
  have hp := norm_nonneg (pay a z x y w)
  rw [norm_pay a z x y w,Gap,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hp hY.le)] at h
  let K := Theta.root a z ^ 2
  have ht : 0 < K := lt_of_lt_of_le (by norm_num) hk
  have hu := wind_le ht x y w
  have hl := wind_floor hw hk x y
  have he := gain_pay a z x y w
  change gain K x y * _ = wind K x y w at he
  have hm := gain_pos K x y
  rw [← he] at hu hl
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hm.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hm.le
  refine SpinWave.power (α:=1/8) hk (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ gain K x y * (X/Y/8)
    rw [← mul_div_assoc (gain K x y),← mul_div_assoc (gain K x y),le_div_iff₀ (by norm_num),le_div_iff₀ hY]
    linarith only [h₁,mul_le_mul_of_nonneg_right hl hY.le,hY]
  change gain K x y * (X/Y/8) ≤ _
  rw [← mul_div_assoc (gain K x y),← mul_div_assoc (gain K x y),div_le_iff₀ (by norm_num),div_le_iff₀ hY]
  linarith only [h₂,mul_le_mul_of_nonneg_right hu hY.le,hY]

def Readout (F : Errors n) (a K : ℝ) :=
  ∀ D, 13440000 ≤ D+1 → 2*(D+1) ≤ side n → ∀ p,
    Power K (D+1) (offset F (jump D p) / bulk a F / 8)

theorem readout (hc : Costed a F) (ha : Big a)
    (hf : Fair a 0 0 (Cable.coat a F) (Cable.coat a F))
    (hn : ∀ w, Little w → Horizon.near n (twice w))
    (hk : 1000 ≤ Theta.root a z ^ 2)
    (hj : ∀ w, Horizon.near n (twice w) → Coarse.Background.shortBand n i w)
    (h : Check a ε i (packet (Cable.coat a F)) z (exactSum a)) :
    Readout F a (Theta.root a z ^ 2) := by
  intro D hd hD p
  obtain ⟨x,y,he,hs⟩ := ends p hD
  obtain ⟨w,hw,h₁⟩ := jump_flux p hD
  have hp := packet_fair hf ha
  have hg := (h x y w _ (hj _ (hn _ h₁)) (Or.inr (he.symm ▸ hd))
    hp.1 hp.2.1 (fun _ _ _ _ _ => rfl)).1
  rw [shift_exact ha hc hs hw]
  exact he ▸ insert_power hg (hc.bulk_pos ha) h₁ hk

end Stem
end Plaquette
