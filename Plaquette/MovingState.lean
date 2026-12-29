module

public import Plaquette.MovingTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local continuity of each full state without a global assumption about ratios. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


structure Tracks (S : Set ℝ) (j : ℕ) (v : ℝ → State n) : Prop where
  moves : Walks S j (fun x => (v x).F)
  cont : ContinuousOn (fun x => (v x).t) S

theorem Tracks.mono {S T : Set ℝ} {v : ℝ → State n} (a : Tracks S j v) (h : T ⊆ S) :
    Tracks T j v := ⟨a.moves.mono h,a.cont.mono h⟩

theorem State.Live.solvent {s h b r ρ M : ℝ} {v : State n} (g : v.Live s h j r M)
    (c : Setup n s h j k b r ρ) (hs : enough b r 1 (capacity M v.t)) :
    Solvent j k v.F v.t := by
  obtain ⟨q,a⟩ := g.good
  have hd : (v.t:ℂ) = 0 ∨ dial j ≤ 1 :=
    g.ready.imp_left (fun hz => by rw [hz,Complex.ofReal_zero])
  have hr := c.grant a g.sym.even hd
  exact fun E he => (hr.room c.wide c.heavy (c.input a hd).double).nozero hs he

theorem Tracks.advance {S : Set ℝ} {v : ℝ → State n} (a : Tracks S j v)
    (hn : ∀ x ∈ S, Solvent j k (v x).F (v x).t) :
    Tracks S k (fun x => (v x).advance j k) :=
  ⟨a.moves.remainder a.cont hn, (a.moves.delta k).add a.cont⟩

end Coarse
end Plaquette
