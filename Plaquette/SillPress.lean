module

public import Plaquette.SillRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Canonical pressure comparison at a fixed electron count, with the full Hermitian deformation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo Square
namespace Alcove
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Net
variable {u : ℕ} {w a : LinkField n} {t : Bond n → ℝ}
  {c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)}

theorem pressure (h : Matches l U d) (hb : Mild β (contact r m q g lam 0))
    (hc : c = model r m q U d g lam (crossAt l)) (hn : Enough c β n)
    (hw : ∀ e, ‖actual w a e‖ ≤ 32768)
    (hf : ∀ e, Across (doubled n r m) e (changeEdge c w a e) (t e * available m q g lam))
    (ht : ∀ e, 0 ≤ t e) (ht' : ∀ e, t e ≤ 1)
    (hk : valid (Modes n r m) (some u)) (hu : Band n r m u) :
    let X := (doubled n r m).op (H c n)
    let Y := X + ∑ e, changeEdge c w a e
    (exp (cut u ((-β) • Y))).trace ≤ Real.exp ((∑ e, t e)*(1/4)) *
      (exp (cut u ((-β) • X))).trace := by
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  intro X Y
  let φ := doubled n r m
  let B := changeEdge c w a
  have hx : X.IsSymm := op_symm φ (H_symm c n)
  have hy : Y.IsSymm := hx.add (change_symm ..)
  have hc' : Crystal φ l U d β (contact r m q g lam 0) Y := by
    subst c
    let V := fun e => physical φ q U d g lam (crossAt l) e + B e
    refine assemble h hb (V:=V) (corrected φ _ _ _ hf ht') ?_ ?_
    · intro x z e
      exact (outside φ l x z q U d g lam (crossAt l) e).add (varying l x z _ _ _ _ _ _ _ _ _)
    unfold V
    rw [sum_add_distrib,← add_assoc,← physical_eq]
  obtain ⟨hm,hd⟩ := regularity (w:=w) (a:=a) (Z:=(-β) • Y) hn hw rfl
  have hz := hm u
  rw [slice_cut] at hz
  have hp : 0 < weights φ ((-β) • Y) u := by
    rw [weights,show φ = doubled n r m from rfl,slice_cut]
    exact cut_pos hz (hy.smul _) hk
  have he := bounded hc' hy hm hd hu hp
  have hs : State ((-β) • Y) (slice φ u) := ⟨hy.smul _,slice_proj _ _,hm _,hp⟩
  have hi := toll hc' hs he (B:=B) (H:=X) rfl ht hf rfl
  refine at_end hz (hy.smul _) (hx.smul _) hk ?_
  rw [← slice_cut]
  exact hi

end Alcove
end Plaquette
