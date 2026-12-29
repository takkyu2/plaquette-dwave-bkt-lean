module

public import Plaquette.AlcoveHops
public import Plaquette.Polydisc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Compression of all weak terms in the physical and deformed Hamiltonians. -/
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

variable (f : Amplify (Space n r m) τ) (l : Levels) (x : Site n) (z : Face r m)

theorem inner (q : ℕ) (g lam : ℝ) :
    Neutral (place x z) f l (f.op (links r m q g lam x)) := by
  rw [links,map_sum]
  refine Neutral.sum fun a _ => ?_
  have ht : origin x (extra g lam a).2.1 ≠ origin x (extra g lam a).1 := by
    rcases a with (⟨u,i,j,v⟩|⟨b,i,⟨s,t⟩,a,j,v⟩)
    · simp [origin,extra,inside]
    cases s <;> simp [origin,extra,inside,wire,mate]
  have he := bridge f l x z _ ht
  rw [both,map_add,f.adj]
  exact he.add he.tr

theorem outer (q : ℕ) (U d g lam μ : ℝ) (e : Bond n) :
    Neutral (place x z) f l (f.op (Plaquette.transfer (model r m q U d g lam μ) e)) := by
  rw [Plaquette.transfer,map_sum]
  refine Neutral.sum fun i _ => bridge f l x z _ ?_
  exact fun he => tip_ne e (congrArg Prod.fst he)

theorem outside (q : ℕ) (U d g lam μ : ℝ) (e : Bond n) :
    Neutral (place x z) f l (physical f q U d g lam μ e) := by
  have he := outer f l x z q U d g lam μ e
  rw [physical,both,map_add,f.adj]
  exact he.add he.tr

theorem phasor (q : ℕ) (U d g lam μ : ℝ) (e : Bond n) (a : ℂ) :
    Neutral (place x z) (doubled n r m) l
      (dbl (a • liftR (block none (Plaquette.transfer (model r m q U d g lam μ) e)))) := by
  have he := (outer (doubled n r m) l x z q U d g lam μ e).factor
    (scalar_complex n r m a).central
  rwa [doubled_op,multiply_left] at he

theorem varying (q : ℕ) (U d g lam μ : ℝ) (w a : LinkField n) (e : Bond n) :
    Neutral (place x z) (doubled n r m) l (changeEdge (model r m q U d g lam μ) w a e) := by
  rw [changeEdge,twoWay,dbl_transpose]
  exact ((phasor l x z q U d g lam μ e _).add (phasor l x z q U d g lam μ e _).tr).even

end Alcove
end Plaquette
