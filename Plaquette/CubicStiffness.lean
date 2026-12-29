module

public import Plaquette.CascadeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform positive equilibrium pair-twist stiffness for the original three-dimensional Hubbard Hamiltonian. -/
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

theorem convert_fee {g β u L k : ℝ} (h : Precision g β L u) (hb : 0 < β)
    (hc : 0.00041^2 ≤ β*k*(4*u)^2) : 10^(-8:ℤ)*g^2 < L⁻¹*k := by
  have hl : 0 < L := by linarith only [h.len]
  have hu := h.pos
  rw [show L⁻¹*k = k/L by ring,lt_div_iff₀ hl]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ β*u^2 by positivity)
  norm_num
  linarith only [hc,h.balance]

theorem twist_floor (he : Even d) (hl : 200000000 ≤ length d)
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 1/200 ≤ β*g^2)
    (hv : β*g^2 ≤ 0.001 * volume 3 d) (a : Fin 3) (b : Cycle d) :
    10^(-8:ℤ)*g^2 < (length d)⁻¹ *
      Mirror.response β (Z (squares 64 tuned g) g β a b) := by
  obtain ⟨u,hs⟩ := precision hc hl
  obtain ⟨N,ht⟩ := long_clock hg hi hc
  have hd : 2 ≤ d := by
    by_contra! hh
    have h : (d:ℝ) < 2 := by exact_mod_cast hh
    unfold length at hl
    linarith only [h,hl]
  have hd' : 0 < d := by omega
  have hn : 64 + 2*3 ≤ 70 := by decide
  have ho := actual_plates a hd' hn hd he hg hi hb hc hv ht hs
  have hq := cascade_bound a b hd' hn he hg ht.le ht.pos
  exact convert_fee hs hb (seam_force a b hd' hn he hg hi hb ht hs.pos hs.cap (fees ht hs).2.1 ho hq)

theorem side_length (m : ℕ) : (↑(2*(2*m+1) : ℕ) : ℝ) = length (2*m) := by
  simp [length]

/-- Uniform equilibrium twist stiffness lower bound at every sufficiently large admissible period,
simultaneously for all positive temperatures in the stated finite-volume range. -/
theorem cubic_stiffness {m : ℕ} (hl : 200000000 ≤ 2*(2*m+1))
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 1/200 ≤ β*g^2)
    (hv : β*g^2 ≤ 0.001 * volume 3 (2*m)) (a : Fin 3) (b : Cycle (2*m)) :
    10^(-8:ℤ)*g^2 < stiffness3 m tuned g β a b := by
  rw [stiffness3,side_length]
  exact twist_floor (even_two_mul m) (by rw [← side_length]; exact_mod_cast hl)
    hg hi hb hc hv a b

end Crystal
end Plaquette
