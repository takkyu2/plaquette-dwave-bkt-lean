module

public import Plaquette.StripPrice
public import Plaquette.CubicStiffness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Planar equilibrium twist curvature in finite boxes below the logarithmic temperature scale. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface Layer
open Flow (length length_pos)

variable {g β : ℝ}

theorem thin_floor (he : Even d) (hl : 10000 ≤ length d)
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 10^6 ≤ β*g^2)
    (ht : Sheet.effort (d+1) ≤ β*g^2) (hv : β*g^2 ≤ volume 2 d)
    (a : Fin 2) (b : Cycle d) :
    10^(-8:ℤ)*g^2 < Mirror.response β (Z (squares 64 tuned g) g β a b) := by
  obtain ⟨u,hp,hu,hs⟩ := thin_scale hc
  obtain ⟨N,h⟩ := long_clock hg hi (by linarith only [hc] : 1/200 ≤ β*g^2)
  have hd : 0 < d := by
    by_contra! hh
    rw [show d = 0 by omega,length] at hl
    norm_num at hl
  have hn : 64 + 2*2 ≤ 70 := by decide
  have ho := strip_prices a hd hn he hg hi hb ht hv h hp hu hs
  have hq := cascade_bound a b hd hn he hg h.le h.pos
  have hx : chi 64 N g / length d ^ (2-1:ℕ) ≤ 0.000011*u^2 := by
    rw [show (2:ℕ)-1 = 1 from rfl,pow_one,div_le_iff₀ (length_pos d)]
    linarith only [thin_scaled hs h.fee,mul_le_mul_of_nonneg_left hl (sq_nonneg u),sq_nonneg u]
  have hf := seam_force a b hd hn he hg hi hb h hp hu hx ho hq
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ β*u^2 by positivity)
  norm_num
  linarith only [hf,hs]

theorem planar_stiffness {m : ℕ} (hl : 10000 ≤ 2*(2*m+1))
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 10^6 ≤ β*g^2)
    (ht : 1 + Real.log ((2:ℝ)*m+2) ≤ β*g^2) (hv : β*g^2 ≤ volume 2 (2*m))
    (a : Fin 2) (b : Cycle (2*m)) :
    10^(-8:ℤ)*g^2 < stiffness2 m tuned g β a b := by
  apply thin_floor (even_two_mul m) (by rw [← side_length]; exact_mod_cast hl)
    hg hi hb hc _ hv
  rw [Sheet.effort]
  push_cast
  rwa [show (2:ℝ)*m+1+1 = 2*m+2 by ring]

end Crystal
end Plaquette
