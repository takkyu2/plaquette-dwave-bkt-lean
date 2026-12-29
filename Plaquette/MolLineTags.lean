module

public import Plaquette.MolLinePack
public import Plaquette.MolNotated
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A bouquet can be read at just the prescribed charge. -/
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

variable {B K W₀ : Finset E}
variable (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)

open Harmonic
variable [Fintype E] {j : Freq E} {k : ℤ}

variable (F : V → ℕ → Tag J)
def together (P : Tuning) (L : Seating V J ρ) (F : V → ℕ → Tag J) (v : V) :=
  insertD P.p P.l P.r (plate L v) (F v)

def chosen (P : Tuning) (L : Seating V J ρ) (F : V → ℕ → Tag J) (v : V) (k : ℤ) :=
  ((ampD P.l P.r)⁻¹^k.natAbs) • ribbon (sourceAt (plate L v) (F v)) k

omit [DecidableEq V] [DecidableEq J] [Fintype J] in
theorem together_fixed : fixedAt (plate L) (together P L F) :=
  fun v => insert_here (seated L) (mem_singleton_self v) ..

omit [DecidableEq V] [DecidableEq J] [Fintype J] in
theorem chosen_fixed (K : V → ℤ) :
    fixedAt (plate L) fun v => chosen P L F v (K v) := by
  intro v
  simp only [chosen,ribbon,map_smul]
  exact (stack_here (seated L) (mem_singleton_self v) ..).scale _

omit [DecidableEq V] [DecidableEq J] in
theorem chosen_charge (v : V) (k : ℤ) :
    lie (localN (plate L v)) (chosen P L F v k) = (2*(k:ℝ)) • chosen P L F v k := by
  rw [chosen,lie_smul,ribbon_charge ((seated L).back v),smul_comm]

omit [DecidableEq V] in
theorem source_real (A : Finset V) : sourceBlock P L F A =
    P.normalize J ^ A.card • pack A (together P L F) := by
  simp only [sourceBlock,Tuning.startD,Tuning.sourceD,map_smul,embed_insert]
  exact (pack_scale (fun _ => P.normalize J) ((together_fixed P L F).sep A)).trans
    (by rw [prod_const])

omit [DecidableEq O] in
theorem take_one (hk : k ∈ strings P.p) (h : balance G j v = 2*(k:ℝ))
    (Y : Sq (Fock ρ)) (hy : Commute (localN (plate L v)) Y) :
    ticket P G S L D j (together P L F v * Y) =
      ticket P G S L D j (chosen P L F v k * Y) := by
  rw [together,insertD,bouquet,Finset.sum_mul,map_sum,sum_eq_single_of_mem k hk]
  · rfl
  intro i _ hi
  by_contra he
  have ht := require_charge P G S L (c:=2*(i:ℝ)) (v:=v) (D:=D) (j:=j)
    (Y:=chosen P L F v i * Y) (by
      rw [lie_mul,chosen_charge,lie_eq_zero hy,mul_zero,add_zero,Matrix.smul_mul]) he
  apply hi
  exact_mod_cast (show (i:ℝ) = k by linarith)
end Cellar.Wire
end Mol
end Plaquette
