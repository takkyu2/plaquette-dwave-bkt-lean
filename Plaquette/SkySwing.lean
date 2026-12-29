module

public import Plaquette.SkyCloud
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The analytic trajectories rejoin the tuned real trajectory at the disk center. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

variable {η : ℝ} {w : ℂ → Batch n}

variable (u₀ : Setup n s h j k b r ρ)
    (hc : Cloud s h j r M R v w) (hs : enough b r 1 (capacity M v.t))
    (g : v.Live s h j r M) (hp : 0 < η) (hl : η ≤ 1)
    (hu : grow b*ρ*M + quadRate r b * capacity M v.t ^ 2 +
      multiplierCost*(2*(axisCost h*M)*η) ≤ N)

include u₀ hc hs g hp hl hu

theorem Cloud.advance :
    Cloud s h k r N (R*η) (v.advance j k) (following j k v w) := by
  have ht := g.sym.isotropic k u₀.wide.patch g.good.support
  refine ⟨mul_pos hc.radius hp,?_,?_,?_⟩
  · rw [following,hc.center,frozen_zero ht];rfl
  · have hn : ∀ z ∈ disk R, Solvent j k (w z) v.t := by
      intro z hz
      have he := (hc.atPoint z hz).solvent u₀ hs
      dsimp only [withBatch] at he
      exact he
    exact (hc.path.freeze (k:=k) (t:=v.t) hn (↑(changeT j k v.F))).mono (shrink hc.radius hl)
  intro z hz
  have hd : ‖delta j k (w z)-↑(changeT j k v.F)‖ ≤ 2*(axisCost h*M)*η := by
    have hd₀ : ∀ z ∈ disk R, ‖delta j k (w z)‖ ≤ axisCost h * M := by
      intro z hz
      have he := (hc.atPoint z hz).control u₀
      dsimp only [withBatch] at he
      exact he
    have hm := swing (M:=axisCost h*M) (hc.path.delta k) hd₀
      hc.radius hl hz
    rwa [hc.center,at_zero ht] at hm
  exact (hc.atPoint _ (shrink hc.radius hl hz)).advance (z:=↑(changeT j k v.F)) (η:=η) u₀ hs hu hd (v.advance j k).t


end Coarse.Sky
end Plaquette
