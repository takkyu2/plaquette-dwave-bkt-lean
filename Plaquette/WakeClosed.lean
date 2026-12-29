module

public import Plaquette.WakeBoard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Volume-uniform slope control throughout the canonical torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Square Alcove
set_option synthInstance.maxSize 4096
variable {r m q u : ℕ} {U d g lam μ β : ℝ} {l : Local.Levels}
    {c : Cell (Orb r m) (Inside r m q) (Channel m q)}

theorem canonical (hl : Local.Matches l U d) (hb : Mild β (contact r m q g lam 0))
    (hc : c = model r m q U d g lam (crossAt l)) (hn : Enough c β n)
    (hk : valid (Modes n r m) (some u)) (hu : Band n r m u) :
    Quiet c n (some u) β := by
  let : Nonempty (RealIndex n r m) := ⟨∅,Or.inl rfl⟩
  let : Nonempty (Bank.At (Modes n r m) u) := sector_nonempty hk
  intro θ w a x s hp h
  rw [compressed,compressed]
  let φ := doubled n r m
  let Y := board c w (θ+a)
  let B := fun e => changeEdge c w (θ+a) e - changeEdge c 1 θ e
  have hy : Y.IsSymm := board_symm ..
  have hx := board_symm c 1 θ
  have hc' : Alcove.Crystal φ l U d β (contact r m q g lam 0) Y := by
    refine assemble hl hb (corrected φ _ _ _ (t:=fun _ => 1)
      (fun e => h.entire hp e hc) (fun _ => le_rfl)) ?_ (assembled hc _ _)
    intro i z e
    subst c
    exact (Alcove.outside φ l i z q U d g lam (crossAt l) e).add (varying l i z _ _ _ _ _ _ _ _ _)
  obtain ⟨hm,hd⟩ := regularity (Z:=(-β) • Y) hn (h.actual hp) rfl
  have hz := hm u
  rw [slice_cut] at hz
  have hi : 0 < weights φ ((-β) • Y) u := by
    rw [weights,show φ = doubled n r m from rfl,slice_cut]
    exact cut_pos hz (hy.smul _) hk
  have he := bounded hc' hy hm hd hu hi
  have hs : State ((-β) • Y) (slice φ u) := ⟨hy.smul _,slice_proj _ _,hm _,hi⟩
  have ht := toll hc' hs he (B:=B) (t:=fun e => loss x s e / 32768) (board_eq c w (θ+a) θ)
    (fun e => (scaled_loss x s e).1) (fun e => h.difference hp e hc) rfl
  refine at_end hz (hy.smul _) (hx.smul _) hk ?_
  rw [← slice_cut]
  exact ht.trans (by linarith [total_loss x s])

end Wake
end Plaquette
