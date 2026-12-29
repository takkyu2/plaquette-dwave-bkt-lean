module

public import Plaquette.MolLineTake
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Summing positive and negative charges gives an exactly symmetric real source. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

variable {B₀ : Tag J → Rep κ} (hb : Back B₀) (f₀ : ℕ → Tag J)

omit [DecidableEq J] [Fintype J] in
theorem source_tr (B : Tag J → Rep κ) (f : ℕ → Tag J) (i : ℕ) (b : Bool) :
    (sourceAt B f i b)ᵀ = sourceAt B f i (!b) := by
  cases b <;> simp [sourceAt,Cellar.source,← Rep.tr]

section
include hb
omit [DecidableEq J] [Fintype J]
theorem source_comm (i k : ℕ) (b : Bool) : Commute (sourceAt B₀ f₀ i b)
    (stack (fun n => sourceAt B₀ f₀ n b) k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih =>
    rw [stack]
    refine ih.mul_right ?_
    by_cases h : f₀ i = f₀ k
    · simp only [sourceAt,h]; exact Commute.refl _
    exact (hb h).left (source_even b) _

theorem stack_tr (k : ℕ) (b : Bool) :
    (stack (fun n => sourceAt B₀ f₀ n b) k)ᵀ = stack (fun n => sourceAt B₀ f₀ n (!b)) k := by
  induction k with
  | zero => simp [stack]
  | succ k ih =>
    rw [stack,transpose_mul,ih,stack,source_tr,(source_comm hb f₀ k k (!b)).eq]

theorem ribbon_tr (k : ℤ) :
    (ribbon (sourceAt B₀ f₀) k)ᵀ = ribbon (sourceAt B₀ f₀) (-k) := by
  by_cases hk : k=0
  · simp [hk,ribbon,stack]
  have hu : upwards (-k) = !upwards k := by
    rcases lt_or_gt_of_ne hk with h|h
    · simp [upwards,h.not_ge,h.le]
    simp [upwards,h.le,h.not_ge]
  rw [ribbon,stack_tr hb,ribbon,hu,Int.natAbs_neg]

theorem insert_sym (p : ℕ) (l : Levels) (r : ℝ) :
    (insertD p l r B₀ f₀).IsSymm := by
  have hh (i : ℤ) (hi : i ∈ strings p) : -i ∈ strings p := by simpa [mem_strings] using hi
  rw [Matrix.IsSymm,insertD,bouquet,transpose_sum]
  refine sum_bij' (fun i _ => -i) (fun i _ => -i) hh hh (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro i _
  rw [transpose_smul,ribbon_tr hb,Int.natAbs_neg]

end

omit [DecidableEq V] in
theorem source_symmetric (P : Tuning) (L : Seating V J ρ) (F : V → ℕ → Tag J) (A : Finset V) :
    (sourceBlock P L F A).IsSymm := by
  rw [source_real,Matrix.IsSymm,transpose_smul,pack_reverse ((together_fixed P L F).sep A)]
  exact congrArg (_ • ·) (pack_congr fun v _ => (insert_sym ((seated L).back v) ..).eq)

omit [DecidableEq V] [DecidableEq E] [DecidableEq O] in
theorem base_symmetric (P : Tuning) (L : Seating V J ρ) (S : Shifts J O)
    (A : Finset V) (D : Finset E) : (baseOp P L S A D).IsSymm := by
  have hh : (P.trueCell J).IsSymm := (Intra.real_sym (chair_ok J) ..).smul _
  simp only [Matrix.IsSymm,baseOp,transpose_add,transpose_smul,transpose_one,transpose_sum,
    embedCell,← Lift.entry_tr,hh.eq]
end Cellar.Wire
end Mol
end Plaquette
