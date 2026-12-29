module

public import Plaquette.MolWakeEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Uniformity in the two independently twisted directions at fixed particle number. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Net Filter Topology
open Plaquette.Wake
open Mol.Track Mol.Seam Mol.Cellar.Wire
open Mol.Alcove (Band Indices Enough regularity slice_cut bounded real_sector mild toll enough_boxes)
open Plaquette.Alcove (mean State slice weights slice_proj cut cut_pos cut_basic cut_change at_end)
open Square (changeEdge change_symm real_delta total_loss scaled_loss)
namespace Still
set_option synthInstance.maxSize 4096
variable {n r m u : ℕ} {P : Tuning} {c β : ℝ}
    {θ w a : LinkField n} {x : Site n} {s : Finset (Bond n)}
    {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)}

theorem canonical (hv : Cheap P r m c) (h₀ : P.γ = 0)
    (htm : startTime r m ≤ β) (hb : β*P.g^2 ≤ hotScale r m)
    (hn : Enough (hub P r m c) β n)
    (hk : valid (Modes n r m) (some u)) (hu : Band n r m u) :
    Quiet (hub P r m c) n (some u) β := by
  let : Nonempty (RealIndex n r m) := ⟨∅,Or.inl rfl⟩
  let : Nonempty (Bank.At (Modes n r m) u) := sector_nonempty hk
  intro θ w a x s hp h
  rw [compressed,compressed]
  let G := hub P r m c
  let φ := doubled n r m
  let Y := board G w (θ+a)
  let B := fun e => changeEdge G w (θ+a) e - changeEdge G 1 θ e
  have hy : Y.IsSymm := board_symm ..
  have hx := board_symm G 1 θ
  have hc' := real_sector hv h₀ (mild htm hb) (t:=fun _ => 1)
    (entire hv h hp) (fun _ => le_rfl)
  obtain ⟨hm,hd⟩ := regularity (Z:=(-β) • Y) hn (h.actual hp) rfl
  have hz := hm u
  rw [slice_cut] at hz
  have hi : 0 < weights φ ((-β) • Y) u := by
    rw [weights,show φ = doubled n r m from rfl,slice_cut]
    exact cut_pos hz (hy.smul _) hk
  have he := bounded hc' hy hm hd hu hi
  have hs : State ((-β) • Y) (slice φ u) := ⟨hy.smul _,slice_proj _ _,hm _,hi⟩
  have ht := toll hc' hs he (B:=B) (t:=fun e => loss x s e / 32768) (board_eq G w (θ+a) θ)
    hv.pos htm hb
    (fun e => (scaled_loss x s e).1) (difference hv h hp)
  refine at_end hz (hy.smul _) (hx.smul _) hk ?_
  rw [← slice_cut]
  exact ht.trans (by linarith [total_loss x s])


end Still
end Mol
end Plaquette
