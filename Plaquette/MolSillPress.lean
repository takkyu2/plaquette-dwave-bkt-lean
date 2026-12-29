module

public import Plaquette.MolAlcoveToll
public import Plaquette.MolSillRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Sector pressure for a molecular Hamiltonian under the full complex edge perturbation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
open Mol.Track Mol.Seam Plaquette.Track
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m : ℕ}
    {l : Levels} {U d β g b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Mol.Cellar.Wire
open Square (changeEdge twoWay)
variable {P : Tuning} {c : ℝ} {x y : Site n}

open Net
open Plaquette.Alcove (actual cut cut_pos at_end)
open Square (change_symm)
variable {u : ℕ} {w a : LinkField n} {t : Bond n → ℝ}

theorem pressure (h : Cheap P r m c) (h₀ : P.γ = 0)
    (htm : startTime r m ≤ β) (hb : β*P.g^2 ≤ hotScale r m)
    (hn : Enough (hub P r m c) β n)
    (hw : ∀ e, ‖actual w a e‖ ≤ 32768)
    (hf : ∀ e, Incident e (changeEdge (hub P r m c) w a e) (t e * (P.g*(enlarged m/2))))
    (ht : ∀ e, 0 ≤ t e) (ht' : ∀ e, t e ≤ 1)
    (hk : valid (Modes n r m) (some u)) (hu : Band n r m u) :
    let X := (doubled n r m).op (H (hub P r m c) n)
    let Y := X + ∑ e, changeEdge (hub P r m c) w a e
    (exp (cut u ((-β) • Y))).trace ≤ Real.exp ((∑ e, t e)*(1/4)) *
      (exp (cut u ((-β) • X))).trace := by
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  intro X Y
  let φ := doubled n r m
  let B := changeEdge (hub P r m c) w a
  have hx : X.IsSymm := by unfold X; rw [IsSymm,← Amplify.adj,(H_symm _ _).eq]
  have hy : Y.IsSymm := hx.add (change_symm ..)
  have hc' := real_sector h h₀ (mild htm hb) hf ht'
  obtain ⟨hm,hd⟩ := regularity (w:=w) (a:=a) (Z:=(-β) • Y) hn hw rfl
  have hz := hm u
  rw [slice_cut] at hz
  have hp : 0 < weights φ ((-β) • Y) u := by
    rw [weights,show φ = doubled n r m from rfl,slice_cut]
    exact cut_pos hz (hy.smul _) hk
  have he := bounded hc' hy hm hd hu hp
  have hs : State ((-β) • Y) (slice φ u) := ⟨hy.smul _,slice_proj _ _,hm _,hp⟩
  have hi := toll hc' hs he (B:=B) (H:=X) rfl h.pos htm hb ht hf
  refine at_end hz (hy.smul _) (hx.smul _) hk ?_
  rw [← slice_cut]
  exact hi


end Alcove
end Mol
end Plaquette
