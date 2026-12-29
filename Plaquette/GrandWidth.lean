module

public import Plaquette.GrandBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Quantifier order for integer chain lengths, populations and the weak electronic coupling. -/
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

theorem link_match (hc : mega^2 ≤ (c:ℝ)) (hq : 4*q = (r+1)*c)
    (ht : Setting P.jxy P.jz σ P.r P.γ) (hl : 9/10 ≤ P.lam) (hu : P.lam ≤ 11/10) :
    P.linkX (ShiftSet q) = Fintype.card (Fin (r+1)) * (2*width P c ^2) ∧
    P.linkX (ShiftSet q) ≤ maximumX c r := by
  obtain ⟨ha,hb,he⟩ := width_range hc ht hl hu
  have hh : (4:ℝ)*q = ((r:ℝ)+1)*c := by exact_mod_cast hq
  have hx : P.linkX (ShiftSet q) = (Fintype.card (Fin (r+1)):ℝ) * (2*width P c ^2) := by
    simp only [he,Tuning.linkX,ShiftSet,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,squareSize,Tuning.jxy]
    push_cast
    rw [show (q:ℝ) = ((r:ℝ)+1)*c/4 by linarith]
    ring
  refine ⟨hx,?_⟩
  rw [hx,maximumX]
  have := ha.pos
  gcongr

def toll (c r : ℕ) := Cable.tolerance (capacity c) (Fin (r+1))

theorem toll_le (hc : mega^2 ≤ (c:ℝ)) (r : ℕ) : toll c r ≤ 1 := by
  have ht : Cable.tax (Fin (r+1)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Fin (r+1)))])
      (by positivity)
  exact (mul_le_of_le_one_left (Cable.reserve_pos (capacity_big hc)).le ht).trans (min_le_left ..)

structure Provision (c r m q : ℕ) where
  p : ℕ
  δ : ℝ
  R₀ : ℝ
  prepared : Prepared (Label m) (ShiftSet q) (toll c r) (maximumX c r) p δ R₀
  population : 2*q+1 < m+1

theorem provisions (hc : mega^2 ≤ (c:ℝ)) (r q : ℕ) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Provision c r m q) := by
  obtain ⟨p,δ,M,hm⟩ := prepare (ShiftSet q)
    (show 0 < toll c r from Cable.tolerance_pos (capacity_big hc) _) (toll_le hc r) (max_nn c r)
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop m₀,eventually_ge_atTop (2*q+1)] with m h₁ h₂
  have he : M ≤ pop (Label m) := by
    simp only [pop,Label,ZMod.card]
    exact hm₀.le.trans (by exact_mod_cast h₁.trans (Nat.le_succ _))
  obtain ⟨R₀,hR⟩ := hm (Label m) he
  exact ⟨⟨p,δ,R₀,hR,by omega⟩⟩

def Provision.cutoff (B : Provision c r m q) :=
  min (shrinkG (Label m) (ShiftSet q) B.δ B.R₀) (Odd.threshold r m q 2 Veil.cap)

theorem Provision.positive (B : Provision c r m q) : 0 < B.cutoff :=
  lt_min B.prepared.shrink_pos
    (Odd.threshold_pos r m q (by norm_num) Veil.cap_pos Veil.cap_lt.le)

end Track
end Plaquette
