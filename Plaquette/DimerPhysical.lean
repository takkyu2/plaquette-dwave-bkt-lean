module

public import Plaquette.DimerBulk
public import Plaquette.Planes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The original pair, the source-free grand canonical trace and the physical correlation matrix. -/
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


open Crystal.Light

def dPlus (x : Grid n d) (i : Bool) := (raw (x,i)).atSite pairD
def observable (σ : Option Bool) (x : Grid n d) :=
  match σ with
  | some i => dPlus x i
  | none => (1/2:ℝ) • (dPlus x false + dPlus x true)

def correlation (H : Op (Sites n d)) (β : ℝ) (σ : Option Bool) (x y : Grid n d) :=
  Time.state H β (observable σ x * (observable σ y)ᵀ)

namespace Solid
variable (S : Solid n)

def physical (d : ℕ) (g : ℝ) := h n d S.l.U S.l.d S.l.μ S.l.t S.l.α S.r S.ξ S.ζ g

theorem physical_avg (hd : 0 < d) (g β : ℝ) :
    (S.transfer hd).avg g β = Time.state (S.physical d g) β := by
  rw [Fabric.Transfer.avg,S.total hd,sub_eq_add_neg,smul_add,smul_neg,smul_smul,
    ← neg_smul,avg_const]
  rfl

theorem physical_sym (hd : 0 < d) (g : ℝ) : (S.physical d g).IsSymm := by
  have h := ((S.transfer hd).total_sym g).eq
  rw [S.total hd,transpose_sub,transpose_smul,transpose_one] at h
  exact sub_left_inj.mp h

theorem average (hd : 0 < d) (x : Grid n d) : (S.data hd).dWave x = observable none x := by
  change (1/2:ℝ) • ((seat (x,false)).atSite pairD + (seat (x,true)).atSite pairD) = _
  rw [seat_pair,seat_pair]
  rfl

theorem physical_corr (hd : 0 < d) (g β : ℝ) (x y : Grid n d) :
    correlation (S.physical d g) β none x y = (S.data hd).dCorr ((S.transfer hd).avg g β) x y := by
  rw [correlation,ArrayData.dCorr,S.physical_avg,S.average,S.average]

include S in
theorem vol_high (hd : 10^24 ≤ d) : 10^12 ≤ vol n d := by
  have he : (10:ℝ)^24 ≤ d := by exact_mod_cast hd
  have hl : (10:ℝ)^12 ≤ Flow.length d := by unfold Flow.length; linarith only [he]
  change _ ≤ Crystal.volume n d
  rw [Layer.volume_count]
  have hn : 1 ≤ n := le_trans (by decide) S.lower
  have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ Flow.length d by linarith only [hl]) hn
  rw [pow_one] at hh
  exact hl.trans hh

end Solid

end Dimer
end Mol
end Plaquette
