module

public import Plaquette.MolProgressWord
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Per-mark normalization and initial value for the family of trajectories. -/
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

def stamp (J : Type) [Fintype J] [DecidableEq J] (p : ℕ) :=
  3*(Fintype.card (Room J):ℝ)*48^p

def sleeve (J : Type) [Fintype J] [DecidableEq J] (p : ℕ) := Real.exp 2 * stamp J p

theorem stamp_pos (J : Type) [Fintype J] [DecidableEq J] (p : ℕ) :
    0 < stamp J p := by unfold stamp; positivity

def insertions (P : Tuning) (L : Seating V J ρ) (F : V → ℕ → Tag J) (A : Finset V) :=
  pack A (fun v => plant L v (P.startD (F v)))

omit [DecidableEq V] in
theorem insertion_here (P : Tuning) (L : Seating V J ρ) (F : V → ℕ → Tag J) (A : Finset V) :
    Here (plate L) A (insertions P L F A) := (start_within P L F A).here

theorem pack_price {α : Type} {A : Finset α} {f : α → CM κ} [Nonempty κ]
    (h : Separate A f) (hf : ∀ i ∈ A, ‖f i‖ ≤ a) :
    ‖pack A f‖ ≤ a^A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [h.insert_head hi,card_insert_of_notMem hi,pow_succ']
    exact cx_mul (hf _ (mem_insert_self ..))
      (ih (h.mono (subset_insert ..)) (fun _ hv => hf _ (mem_insert_of_mem hv)))

variable [Nonempty J]
omit [DecidableEq O] [DecidableEq V] in
theorem Regular.stamps (hP : Regular P J O δ R σ) (hf : ∀ v, Fresh (F v) P.p)
    (L : Seating V J ρ) (T : Finset V) :
    ‖insertions P L F T‖ ≤ stamp J P.p ^ T.card := by
  refine pack_price (start_within P L F T).separate (fun v _ => ?_)
  have he : 1 ≤ 3*P.singleZ J :=
    (mass_ge_one J hP.setting hP.accurate.1).trans (hP.ticket (hf v)).normalized
  have hm : P.normalize J ≤ 3*Fintype.card (Room J) := by
    rw [Tuning.normalize,div_le_iff₀ (P.singleZ_pos J),mul_right_comm]
    exact le_mul_of_one_le_left (by positivity) he
  rw [Tuning.startD,map_smul,Tuning.sourceD,plant_eq,embed_insert,norm_smul,Real.norm_eq_abs,
    abs_of_pos (P.normalize_pos J)]
  exact mul_le_mul hm ((tint_short _).trans
    (insertD_norm hP.matchL hP.setting.reference _ _ _)) (norm_nonneg _) (by positivity)

omit [DecidableEq E] [DecidableEq O] in
theorem Regular.begin (hP : Regular P J O δ R σ) (hf : ∀ v, Fresh (F v) P.p)
    (hd : Disjoint A T) (hn : 2 * ‖Q‖ ≤ T.card) (G : RouteMap V E)
    (L : Seating V J ρ) (I : Finset E) :
    Session P G L F A T I Q 0 (fun _ => insertions P L F (A ∪ T))
      (sleeve J P.p ^ T.card) (start V (Tag J)) := by
  refine ⟨insertions P L F T,fun _ _ => 1,fun _ => 1,insertion_here ..,?_,
    fun _ _ => Within.one L A,?_,fun _ _ _ _ => Track.begin ..,fun _ _ _ _ _ _ _ => rfl⟩
  · have hc := (sNorm Q _).trans (mul_le_mul (Real.exp_le_exp.mpr hn)
      (hP.stamps hf L T) (norm_nonneg _) (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans_eq ?_
    rw [sleeve,mul_pow,← mul_assoc,← Real.exp_add,← Real.exp_nat_mul]
    ring_nf
  intro _ _
  rw [insertions,(start_within P L F _).separate.union hd]
  simp only [join,one_mul,insertions]

end Cellar.Wire
end Mol
end Plaquette
