module

public import Plaquette.DimerPortCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! All couplings of the physical two-molecule crystal. There is no volume in the coupling data. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


structure Solid (n : ℕ) where
  l : Levels
  r : ℝ
  ξ : ℝ
  ζ : ℝ
  lower : 2 ≤ n
  upper : n ≤ 3
  pos : 0 < r
  left : 0.62*(2*n:ℝ) ≤ r^2
  right : r^2 ≤ 0.625*(2*n:ℝ)
  complement : 0 < ξ ∧ ξ ≤ 10^(-60:ℤ)
  off : 0 < ζ ∧ ζ ≤ 10^(-60:ℤ)

def attenuation (ζ : ℝ) (e : Link n d) := match e with
  | .inl _ => 1
  | .inr (_,_,i,j) => if i = j then 1 else 1-ζ

def hop (r ξ ζ : ℝ) (e : Link n d) :=
  coefficient r e • (attenuation ζ e • tunnel (src e) (dst e) ξ)

def h0 (n d : ℕ) (U D μ t α : ℝ) :=
  ∑ i : Index n d, (raw i).atSite (core U D μ t α (paint i.1) i.2)

def h (n d : ℕ) (U D μ t α r ξ ζ g : ℝ) :=
  h0 n d U D μ t α + g • ∑ e : Link n d, hop r ξ ζ e

namespace Solid
variable (S : Solid n)

include S in
theorem ratio_pos : 0 < (2*n:ℝ) := by
  have hh := S.lower
  have h : 0 < n := by omega
  positivity

def data (hd : 0 < d) : ArrayData (Box n d) n d where
  l := S.l
  M := seat
  split := apart_seat
  side := fun _ _ => rfl
  r := S.r
  ratio := S.r^2/(2*n)
  ratio_range := ⟨(le_div_iff₀ S.ratio_pos).mpr S.left,(div_le_iff₀ S.ratio_pos).mpr S.right⟩
  internal := by rw [sq,mul_div_cancel₀ _ S.ratio_pos.ne']
  lower := S.lower
  upper := S.upper
  large := hd

theorem xi_one : S.ξ ≤ 1 := S.complement.2.trans (by norm_num)
theorem zeta_one : S.ζ ≤ 1 := S.off.2.trans (by norm_num)

theorem atten_le (e : Link n d) : |attenuation S.ζ e| ≤ 1 := by
  rcases e with x|⟨a,x,i,j⟩
  · simp [attenuation]
  rw [attenuation]
  split
  · simp
  rw [abs_of_nonneg (sub_nonneg.mpr S.zeta_one)]
  linarith only [S.off.1]

theorem atten_close (e : Link n d) : |attenuation S.ζ e - 1| ≤ S.ζ := by
  rcases e with x|⟨a,x,i,j⟩
  · simpa [attenuation] using S.off.1.le
  rw [attenuation]
  split
  · simpa using S.off.1.le
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos S.off.1]

theorem hop_rows (hd : 0 < d) (e : Link n d) : Bound (hop S.r S.ξ S.ζ e) 100 := by
  apply (((tunnel_row (src e) (dst e) S.complement.1.le S.xi_one).smul
    (attenuation S.ζ e)).smul (coefficient S.r e)).mono
  have hw : |coefficient S.r e| ≤ 2 := (S.data hd).amplitude e
  exact (mul_le_mul hw (mul_le_mul_of_nonneg_right (S.atten_le e) (by norm_num : (0:ℝ) ≤ 28))
    (by positivity) (by norm_num)).trans (by norm_num)

end Solid

end Dimer
end Mol
end Plaquette
