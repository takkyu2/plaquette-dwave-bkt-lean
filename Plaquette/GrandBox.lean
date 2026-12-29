module

public import Plaquette.RigRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The full parameter rectangle gives a single compact stiffness window for each connectivity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

def capacity (c : ℕ) := 1000 * (c:ℝ)
def maximumX (c r : ℕ) := (Fintype.card (Fin (r+1)):ℝ) * (2*capacity c ^ 2)
def squareSize (P : Tuning) := P.lam^2 * P.jxy * P.r^2 / 2
def width (P : Tuning) (c : ℕ) := Real.sqrt (c * squareSize P)

theorem capacity_big (hc : mega^2 ≤ (c:ℝ)) : Big (capacity c) := by
  have hh : Big mega := le_rfl
  unfold capacity Big
  nlinarith [hh.two]

theorem max_nn (c r : ℕ) : 0 ≤ maximumX c r := by unfold maximumX;positivity

theorem size_range (ht : Setting P.jxy P.jz σ P.r P.γ)
    (hl : 9/10 ≤ P.lam) (hu : P.lam ≤ 11/10) :
    1 ≤ squareSize P ∧ squareSize P ≤ 1000 := by
  have hk := ht.high
  have hh := ht.radial
  have h₀ : 0 ≤ P.jxy := by linarith
  have h₁ : 0 ≤ P.lam := by linarith
  have h₂ : 0 ≤ P.r := by linarith
  rw [squareSize]
  constructor
  · refine le_trans (b:=(9/10:ℝ)^2*38*0.28^2/2) (by norm_num) ?_
    gcongr
  refine le_trans (b:=(11/10:ℝ)^2*728*(1/2)^2/2) ?_ (by norm_num)
  have := ht.lt.le
  have := ht.cap
  gcongr

theorem width_range (hc : mega^2 ≤ (c:ℝ)) (ht : Setting P.jxy P.jz σ P.r P.γ)
    (hl : 9/10 ≤ P.lam) (hu : P.lam ≤ 11/10) :
    Big (width P c) ∧ width P c ≤ capacity c ∧ width P c ^ 2 = ↑c*squareSize P := by
  obtain ⟨h₁,h₂⟩ := size_range ht hl hu
  have hs : 0 ≤ (c:ℝ)*squareSize P := by positivity
  have hb := (capacity_big hc).two
  have he : width P c ^ 2 = c*squareSize P := Real.sq_sqrt hs
  refine ⟨?_,?_,he⟩
  · rw [Big,width,Real.le_sqrt (show 0 ≤ mega from (Big.pos (show Big mega from le_rfl)).le) hs]
    exact hc.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁)
  have h₃ : c*squareSize P ≤ capacity c := by
    rw [capacity,mul_comm (1000:ℝ)]
    exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
  nlinarith

end Track
end Plaquette
