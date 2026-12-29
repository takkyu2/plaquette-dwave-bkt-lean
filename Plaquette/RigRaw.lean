module

public import Plaquette.RigRatio
public import Plaquette.CableEndgame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All raw activity hypotheses from the finite microscopic preparation. -/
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

include hP in
theorem enough_labels : P.p ≤ Fintype.card (Copy m) := by
  have ht : (P.p:ℝ) ≤ Fintype.card (Tag (Label m)) := by
    have hr := hP.many
    have hl := hr.many.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hr.thin)
    linarith
  exact_mod_cast ht

include hP hr hm in
theorem raw (hs : Prepared (Label m) (ShiftSet q) ε X₀ P.p δ R₀)
    (hx : P.linkX (ShiftSet q) = Fintype.card (Fin (r+1)) * (2*a₀^2))
    (hu : P.linkX (ShiftSet q) ≤ X₀) (hne : x ≠ y) (i j : Copy m) :
    Cable.Raw (hub P r m q) P.β a₀ ε (scaleD P) (corner r i) (corner r j) x y := by
  obtain ⟨f,hf,hf'⟩ := Crown.reserve (J:=Label m) i (enough_labels hP)
  obtain ⟨g,hg,hg'⟩ := Crown.reserve (J:=Label m) j (enough_labels hP)
  let H : Point n r → ℕ → Copy m := fun v => if v.1 = y then g else f
  have hh (v : Point n r) : Fresh (H v) P.p := by
    dsimp [H]; split <;> assumption
  have h₁ : H (joint r x) 0 = i := by simp [H,joint,hne,hf]
  have h₂ : H (joint r y) 0 = j := by simp [H,joint,hg]
  refine ⟨activity hr hm (fun _ => f) P,activity hr hm H P,common hr P n m q,
    activity_inputs hr P _ _ _,activity_inputs hr P _ _ _,
    Primal.symmetric hr hm (physical n r m) P f,
    activity_agrees hr P _ _ _ ?_,hs.control (layout n hr) (offsets hm) (installAll n r m)
      hP (fun _ => hf') hx hu,
    hs.control (layout n hr) (offsets hm) (installAll n r m) hP hh hx hu,
    fun _ h => target_loop hr hm hP (fun _ => f) h,?_⟩
  · intro v hv
    exact ite_eq_right fun e => hv (by simp [Coarse.Background.faultsOf,hne,e])
  intro z h
  simpa only [h₁,h₂] using target_pair hr hm hP H hne h

end Track
end Plaquette
