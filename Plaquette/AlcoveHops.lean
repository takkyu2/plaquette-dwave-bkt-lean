module

public import Plaquette.AlcoveNeutral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Single-electron hops connecting two distinct squares are neutral after low-space compression. -/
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

open Neutral
variable (f : Amplify (Space n r m) τ) (l : Levels) (x : Site n) (z : Face r m)

theorem hit {i : Modes n r m} (hi : i ∉ Set.range (place x z)) (u : Local.Orb) :
    Neutral (place x z) f l (f.op (hop order i (place x z u))) := by
  intro a b
  rw [ambient,AlgHom.comp_apply,← map_mul,← map_mul,high_hit _ _ _ hi,map_zero]
  exact Commute.zero_left _

theorem separate_hop {y w : Site n} {p s : Face r m} (he : (y,p) ≠ (w,s))
    (i k : Local.Orb) :
    Neutral (place x z) f l (f.op (hop order (place y p i) (place w s k))) := by
  by_cases ha : (w,s) = (x,z)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    exact hit f l _ _ (separate he _) _
  by_cases hb : (y,p) = (x,z)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
    have hh := (hit f l y p (separate ha k) i).tr
    rw [← f.adj,hop,transpose_mul,transpose_transpose] at hh
    exact hh
  exact Neutral.central (fun A => (Wedge.off_commute (place x z)
    (separate hb _) (separate ha _) A).map f.op)

def origin (x : Site n) (u : Square.Orb r m) : Site n × Face r m := (x,u.1,u.2.1)

theorem bridge {y w : Site n} (a : Link (Square.Orb r m))
    (he : origin w a.2.1 ≠ origin y a.1) :
    Neutral (place x z) f l (f.op (move y w a)) := by
  rw [move,map_smul,map_sum]
  refine Neutral.smul (Neutral.sum fun t _ => ?_) _
  have hh := separate_hop f l x z (y:=w) (w:=y) (p:=(a.2.1.1,a.2.1.2.1))
    (s:=(a.1.1,a.1.2.1)) he (slot a.2.1.2.2 t) (slot a.1.2.2 t)
  rw [place_eq,place_eq] at hh
  exact hh

end Alcove
end Plaquette
