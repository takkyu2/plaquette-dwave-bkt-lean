module

public import Plaquette.MolRigRaw
public import Plaquette.MolReadRed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A real subdivision intensity and uniform two-angle widths for the subdivided seven-site molecular array. -/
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

def capacity (c : ℝ) := 1000 * c
def maximumX (c : ℝ) (r : ℕ) := (Fintype.card (Fin (r+1)):ℝ) * (2*capacity c ^ 2)
def squareSize (P : Tuning) := P.jxy * P.r^2 / 2
def width (P : Tuning) (c : ℝ) := Real.sqrt (c * squareSize P)

theorem capacity_big (hc : mega^2 ≤ c) : Big (capacity c) := by
  have hh : Big mega := le_rfl
  unfold capacity Big
  nlinarith [hh.two]

theorem max_nn (c : ℝ) (r : ℕ) : 0 ≤ maximumX c r := by unfold maximumX;positivity

theorem size_range (ht : Twins.Range P.jxy P.jz σ P.r P.γ) :
    1 ≤ squareSize P ∧ squareSize P ≤ 1000 := by
  have hk := ht.reference.high
  have hh := ht.reference.radial
  have h₀ : 0 ≤ P.jxy := by linarith
  have h₂ : 0 ≤ P.r := by linarith
  rw [squareSize]
  constructor
  · refine le_trans (b:=(38:ℝ)*0.28^2/2) (by norm_num) ?_
    gcongr
  refine le_trans (b:=(140:ℝ)*(1/2)^2/2) ?_ (by norm_num)
  have := ht.lt.le
  have := ht.cap
  gcongr

theorem width_range (hc : mega^2 ≤ c) (ht : Twins.Range P.jxy P.jz σ P.r P.γ) :
    Big (width P c) ∧ width P c ≤ capacity c ∧ width P c ^ 2 = c*squareSize P := by
  obtain ⟨h₁,h₂⟩ := size_range ht
  have hc₀ : 0 ≤ c := (sq_nonneg _).trans hc
  have hs : 0 ≤ c*squareSize P := by positivity
  have hb := (capacity_big hc).two
  have he : width P c ^ 2 = c*squareSize P := Real.sq_sqrt hs
  refine ⟨?_,?_,he⟩
  · rw [Big,width,Real.le_sqrt (show 0 ≤ mega from (Big.pos (show Big mega from le_rfl)).le) hs]
    exact hc.trans (le_mul_of_one_le_right hc₀ h₁)
  have h₃ : c*squareSize P ≤ capacity c := by
    rw [capacity,mul_comm (1000:ℝ)]
    exact mul_le_mul_of_nonneg_left h₂ hc₀
  nlinarith

end Track
end Mol
end Plaquette
