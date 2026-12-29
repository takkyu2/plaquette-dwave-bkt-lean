module

public import Plaquette.MolTrackMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Track both endpoints, including the last segment on reversed edges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Coarse Seed.Pool Seed.Coat Polymer
variable {π₀ : Picture n}

namespace Primal
variable (T : Primal π₀)

theorem rev_cast (i : Fin r) : i.castSucc.rev = i.rev.succ := by
  ext; simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]; omega
theorem rev_succ (i : Fin r) : i.succ.rev = i.rev.castSucc := by
  ext; simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]; omega

theorem start_v (p : Leg n r) :
    T.vertex r (start p) =
      if T.rev p.1 then finish (T.path r p) else start (T.path r p) := by
  rcases p with ⟨e,i⟩
  cases i using Fin.cases with
  | zero =>
    change T.points r (start (e,0)) = _
    cases h : T.rev e <;> simp [path,redirect,h,at_joint,T.depart]
  | succ k =>
    change T.points r (start (e,k.succ)) = _
    cases h : T.rev e <;> simp [path,redirect,h,at_middle,rev_succ]

theorem finish_v (p : Leg n r) :
    T.vertex r (finish p) =
      if T.rev p.1 then start (T.path r p) else finish (T.path r p) := by
  rcases p with ⟨e,i⟩
  cases i using Fin.lastCases with
  | last =>
    change T.points r (finish (e,Fin.last r)) = _
    cases h : T.rev e <;> simp [path,redirect,h,at_joint,T.toTip]
  | cast k =>
    change T.points r (finish (e,k.castSucc)) = _
    cases h : T.rev e <;> simp [path,redirect,h,at_middle,rev_cast]

theorem pass_support (D : Finset (Leg n r)) :
    (layout n hr).support ((T.path r).finsetCongr D) =
      (T.vertex r).finsetCongr ((layout n hr).support D) := by
  ext v
  obtain ⟨u,rfl⟩ := (T.vertex r).surjective v
  simp only [pass_mem,RouteMap.support,sites,mem_biUnion,pass_some]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  have ha := T.start_v p
  have hb := T.finish_v p
  cases he : T.rev p.1 <;> simp [he] at ha hb <;>
    simp only [RouteMap.ends,layout,mem_insert,mem_singleton,← ha,← hb,Equiv.apply_eq_iff_eq]
  exact or_comm

theorem pass_strip (A : Part n) :
    Cable.strip (Fin (r+1)) (carry π₀ A) =
      (T.path r).finsetCongr (Cable.strip (Fin (r+1)) A) := by
  ext p
  obtain ⟨e,rfl⟩ := (T.path r).surjective p
  rw [pass_mem,Cable.mem_strip,Cable.mem_strip]
  exact pass_mem (onBond π₀) e.1 A

end Primal

end Track
end Mol
end Plaquette
