module

public import Plaquette.FarRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! An infrared estimate for many parallel unit gradients and the reflected variation bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {G : Grid n d → Grid n d → ℝ} {P : ℝ → ℝ} {R : ℕ}
variable {X Y : Fin R → Grid n d} {j : Fin n} {s : ℝ}

theorem spread (hc : Short G P) (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : Parallel j X Y) (hs : 0 < s) (hR : 5*P (s^2) ≤ R*s^2) :
    formOf G (charge X Y) ≤ 5*R^2*s^2 := by
  obtain ⟨f,hf,_⟩ := poisson (charge_zero X Y)
  have hs' := sq_pos_of_pos hs
  obtain ⟨Q,_,he,hp⟩ := hc.close _ hs'
  have hd := budget hx hy h hf
  have ht := hp f
  rw [hf] at ht
  have hw := (abs_le.mp (he (charge X Y))).1
  have hu : Time.mass (charge X Y) ^ 2 ≤ (2*(R:ℝ))^2 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (charge_mass X Y) _
  have hh := mul_le_mul_of_nonneg_left (add_le_add hd (charge_sq hx hy)) (hc.nonneg _ hs')
  linarith only [ht,hw,hh,mul_le_mul_of_nonneg_right hu hs'.le,
    mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α:=ℝ) R)]

theorem variation (hg : Gram G) (hc : Short G P)
    (hx : Function.Injective X) (hy : Function.Injective Y) (h : Parallel j X Y)
    (hs : 0 < s) (hr : 0 < R) (hR : 5*P (s^2) ≤ R*s^2)
    (x z y : Grid n d)
    (ha : ∀ i, (G x y-G z y)^2 ≤
      cov (formOf G) (atomAt (X i) - atomAt (Y i)) (atomAt x - atomAt z)) :
    (G x y - G z y)^2 ≤ 5*s := by
  let u := charge X Y
  let v := atomAt x - atomAt z
  have hl : R*(G x y - G z y)^2 ≤ cov (formOf G) u v := by
    unfold u v charge
    rw [(reg G).sum]
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
      sum_le_sum (s:=univ) fun i _ => ha i
  have hh := hg.pos (u-((R:ℝ)*s) • v)
  rw [(reg G).minus,(reg G).smul,(reg G).symm,(reg G).scale,(reg G).symm v u] at hh
  have hm := spread hc hx hy h hs hR
  have ht := mul_le_mul_of_nonneg_left (hg.pair x z) (sq_nonneg ((R:ℝ)*s))
  have hw := mul_le_mul_of_nonneg_left hl (show 0 ≤ (R:ℝ)*s by positivity)
  have hp : 0 < (R:ℝ)^2*s := by positivity
  apply le_of_mul_le_mul_left _ hp
  unfold u v at *
  linarith only [hh,hm,ht,hw,mul_nonneg hp.le hs.le]

end Far
end Crystal
end Plaquette
