module

public import Plaquette.MolTuningCell
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Accounting state for a whole family of matchings. Only the free cells have independent words. -/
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

def Session (P : Tuning) (G : RouteMap V E) (L : Seating V J ρ) (F : V → ℕ → Tag J)
    (A T : Finset V) (I : Finset E) (Q : Sq (Fock ρ × Bool)) (t : ℝ)
    (C : Batch E (Fock ρ)) (b : ℝ) (s : V → Seen (Tag J)) :=
  ∃ (Y : CM (Fock ρ)) (X : Finset E → V → Sq (Room J)) (a : V → ℝ),
    Here (plate L) T Y ∧
    Real.exp T.card * spent Q Y ≤ b ∧
    (∀ W ⊆ I, Within L A (X W)) ∧
    (∀ W ⊆ I, C W = join L A (fun v => X W v * P.startD (F v)) Y) ∧
    (∀ v ∈ A, ∀ W ⊆ I, P.path t (F v) (s v) (X W v) (a v)) ∧
    ∀ v ∈ A, ∀ U ⊆ I, ∀ W ⊆ I, (∀ e ∈ I, v ∈ G.ends e → (e ∈ U ↔ e ∈ W)) →
      X U v = X W v

omit [DecidableEq V] in
theorem start_within (P : Tuning) (L : Seating V J ρ) (F : V → ℕ → Tag J) (A : Finset V) :
    Within L A (fun v => P.startD (F v)) := fun _ _ => P.start_here ..

theorem terminal_cost (Q : Sq (κ × Bool)) (Y : CM κ) [Nonempty κ]
    (hn : 2 * ‖Q‖ ≤ (a:ℝ)) (hc : Real.exp a * spent Q Y ≤ b) :
    ‖Y.trace‖ ≤ b * Fintype.card κ := by
  rw [mul_comm b]
  exact (complex_trace _).trans (mul_le_mul_of_nonneg_left ((sRev Q Y).trans
    ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn) (norm_nonneg _)).trans hc)) (by positivity))

variable [Nonempty J]
omit [DecidableEq E] [DecidableEq O] in
theorem Regular.terminal (hP : Regular P J O δ R σ) (hf : ∀ v, Fresh (F v) P.p)
    (hd : Disjoint A T) (hn : 2 * ‖Q‖ ≤ T.card) (G : RouteMap V E) (L : Seating V J ρ) (I : Finset E) :
    Endpoint (Session P G L F A T I Q) I G.ends A δ (boxFee^256) (boxFee^P.p)
      (Fintype.card (Fock ρ)) := by
  rintro C b s _ ⟨Y,X,a,hy,hb,hx,he,hp,ht⟩
  refine ⟨Y.trace,fun W v => P.read (F v) (X W v),terminal_cost Q Y hn hb,⟨?_,?_,?_⟩,?_⟩
  · intro v hv W hw
    dsimp only
    rw [Tuning.read,Complex.norm_real,Real.norm_eq_abs]
    exact (hP.ticket (hf v)).large hP.setting hP.length hP.many.thin hP.accurate (hp _ hv _ hw)
  · intro v hv U hu W hw
    dsimp only
    rw [Tuning.read,Tuning.read,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (hP.ticket (hf v)).two hP.setting hP.length hP.accurate hP.many (hp _ hv _ hu) (hp _ hv _ hw)
  · intro v hv U hu W hw hk
    dsimp only
    rw [ht v hv U hu W hw hk]
  intro W hw
  rw [he W hw,join,((hx W hw).mul (start_within P L F A)).peel hy.away hd]
  simp only [P.read_eq]

end Cellar.Wire
end Mol
end Plaquette
