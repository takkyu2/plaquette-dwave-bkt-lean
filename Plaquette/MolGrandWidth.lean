module

public import Plaquette.MolGrandBox
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact scaling with the real between-cell intensity C. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}


def intensity (c : ℝ) (r : ℕ) := ((r:ℝ)+1)*c
def coupling (c : ℝ) (r m : ℕ) := Real.sqrt (intensity c r) / Real.sqrt (M m)
theorem mult_pos (m : ℕ) : 0 < M m := by unfold M;positivity

theorem wired (hl : P.lam = coupling c r m) : Fixed P r m c := by
  have hm := mult_pos m
  unfold Fixed
  rw [Molecule.between,hl,coupling,intensity,Intra.unitJ,pop_eq,Real.sqrt_inv]
  have := Real.sqrt_pos.mpr hm
  field_simp
  rw [Real.sq_sqrt hm.le]

theorem count_unit (hc : 0 ≤ c) (r m : ℕ) :
    (Fintype.card (Copy m):ℝ) * coupling c r m ^2 = intensity c r := by
  have hm := mult_pos m
  have h : (Fintype.card (Copy m):ℝ) = M m := by rw [card_copy,M]; push_cast; rfl
  have ht : 0 ≤ intensity c r := by unfold intensity; positivity
  rw [coupling,div_pow,Real.sq_sqrt ht,Real.sq_sqrt hm.le,h]
  field_simp

theorem intensity_le (hc : mega^2 ≤ c) (r : ℕ) : intensity c r ≤ maximumX c r := by
  have hb := (capacity_big hc).two
  have hh : 0 ≤ c := (sq_nonneg _).trans hc
  have hs : c ≤ capacity c := by unfold capacity;linarith
  rw [intensity,maximumX,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (by nlinarith : c ≤ 2*capacity c ^ 2) (by positivity)

theorem link_match (hc : mega^2 ≤ c) (hl : P.lam = coupling c r m)
    (ht : Twins.Range P.jxy P.jz σ P.r P.γ) (hcap : P.cap = maximumX c r) :
    P.linkX (Copy m) = Fintype.card (Fin (r+1)) * (2*width P c ^2) ∧
    P.linkX (Copy m) ≤ P.cap := by
  obtain ⟨ha,hb,he⟩ := width_range hc ht
  have hh : 0 ≤ c := (sq_nonneg _).trans hc
  have hx : P.linkX (Copy m) = (Fintype.card (Fin (r+1)):ℝ) * (2*width P c ^2) := by
    rw [he,Tuning.linkX,hl,mul_comm P.b,← mul_assoc _ _ P.b,count_unit hh,intensity,
      Fintype.card_fin,Nat.cast_add,Nat.cast_one,squareSize,Tuning.jxy]
    ring
  refine ⟨hx,?_⟩
  rw [hx,hcap,maximumX]
  have := ha.pos
  gcongr

end Track
end Mol
end Plaquette
