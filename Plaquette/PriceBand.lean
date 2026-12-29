module

public import Plaquette.ClockDebit
public import Plaquette.SideBand
public import Plaquette.SpinTime
public import Plaquette.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Finite-volume infrared estimate for the midpoint and the mixed, off-center covariance. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

open Time.Band
namespace Sheet


def Admits (w : Grid n d → ℝ) (e : ℝ) : Prop :=
  (∃ f, lap f = w ∧ dir f f ≤ e) ∧ Time.mass w ^ 2 ≤ 10000*e

theorem Admits.nonneg {w : Grid n d → ℝ} {e : ℝ} (h : Admits w e) : 0 ≤ e := by
  linarith only [sq_nonneg (Time.mass w),h.2]

def packet (g : ℝ) (w : Grid n d → ℝ) :=
  mix (squareWeight 64 w) ((network hd hn).centered g)

def spread (g β : ℝ) (u : Fin (N+1)) (w : Grid n d → ℝ) :=
  Band.row ((network hd hn).ham g) β (packet hd hn g w) u

theorem packet_tr (g : ℝ) (w : Grid n d → ℝ) :
    (packet hd hn g w)ᵀ = packet hd hn g w :=
  mix_tr _ ((network hd hn).centered_tr g)

theorem chi_cost (hg : 0 < g) (hN : 0 < N) :
    g^2 * (80*N * chi 64 N g) ≤ 0.000357 := by
  have hs := strength_pos
  rw [chi,Nat.cast_ofNat,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) strength_floor 2)
    (show 0 ≤ N*g^2 by positivity),show 0 ≤ N*g^2 by positivity]

variable {w : Grid n d → ℝ} {e : ℝ}

theorem low_row (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hr : Fits β N)
    (hw : Admits w e) :
    ∃ u : Fin (N+1), g^2 * spread hd hn g β u w ≤ 0.000358 * e := by
  obtain ⟨u,hu⟩ := (network hd hn).cheap_row hg.le hr.left (squareWeight 64 w)
  refine ⟨u,(mul_le_mul_of_nonneg_left hu (sq_nonneg g)).trans ?_⟩
  have hβ : 80*(((N+1):ℕ):ℝ) ≤ β := by push_cast; exact hr.left
  obtain ⟨f,hf,hh⟩ := hw.1
  have hk := infrared hd hn he hg hβ (by norm_num) (by omega) f
  rw [hf] at hk
  rw [Net.take,← combined_form,mass_square (by norm_num : 0 < 64)]
  have h₁ := mul_le_mul_of_nonneg_left hk (show 0 ≤ g^2*(80*(((N+1):ℕ):ℝ)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (chi_cost hg (show 0 < N+1 by omega)) (dir_nonneg f)
  norm_num at hi
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hi 2) (sq_nonneg (Time.mass w))
  linarith only [h₁,h₂,h₃,hw.2,hh,hw.nonneg]

def cross (g β : ℝ) (w v : Grid n d → ℝ) :=
  fluctuating ((network hd hn).ham g) β (packet hd hn g w) (probes hd hn g v)

def cost (g β : ℝ) (v : Grid n d → ℝ) :=
  distribution n d 64 g β (double (generator n d 64 g) (probes hd hn g v))

theorem cost_network (g β : ℝ) (v : Grid n d → ℝ) :
    Time.state ((network hd hn).ham g) β
      (double ((network hd hn).ham g) (probes hd hn g v)) = cost hd hn g β v := by
  have hid (B : Sq (bulk n d)) (r : ℝ) : lie (r • (1:Sq (bulk n d))) B = 0 :=
    lie_eq_zero ((Commute.one_left _).smul_left _)
  rw [cost,← actual hd hn]
  change (network hd hn).avg g β _ = _
  rw [network_ham,double,lie_both,hid,add_zero]; rfl

end Sheet

end Crystal
end Plaquette
