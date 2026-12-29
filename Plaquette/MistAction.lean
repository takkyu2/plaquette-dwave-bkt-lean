module

public import Plaquette.MistWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Extension of the unmarked alphabet and of the agreement off the marked sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mist
open scoped Classical
open Test Filter Topology Polymer Harmonic Coarse Coarse.Sky Coarse.Choices Coarse.Background Seed
open Height hiding flat
variable {n j k d m : ℕ} {x y : Site n} {a s r b ε t L : ℝ} {w w₀ : Winding}
  {α : Type} {E A : Finset α} {H : Contact α} {X : α → Label n} {W : α → Word n}
  {e : α → ℕ} {c u : α → ℂ} {f g : ℝ → α → ℂ} {F G : ℂ → α → ℂ} {z : ℂ}

open Pool Circuit
variable {C : Circuit n α} {π₀ : Picture n} {p q : ℝ → α → ℝ} {b₀ : α → ℝ}
  {σ : Equiv.Perm α} {i l : ℕ} {D : Coarse.Background n}

variable (h : Path C r a p F)
include h

theorem Path.ready (hl : C.Localized) (ha : Big a) (ht : t ∈ Theta.interval a) (i j : ℕ) :
    let P := C.mix a i j (p 0)
    Family r a (Theta.root a t) P.gate P.label P.list P.value P.degree
      (fun z => (joined C a i j (F z)).wt t) :=
  ⟨merge_smooth h.smooth a t i j,fun _ hz => lift_cost hl ha ht (h.cost _ hz) i j⟩

theorem Path.sym (he : Even C p r) (hz : z ∈ disk r) (s t : ℝ) (i j : ℕ) :
    let P := joined C a i j (F z)
    Spatial 0 (feed s 0 0 P.gate P.label P.list P.value (P.wt t)) := by
  have ha (π₀ : Picture n) (hp : Respects π₀) (hc : Acts C p r π₀) (ht : ∀ z, π₀.value z = z) :=
    (Pool.full_act hp (h.act hc ht hz s t) a i j).named.choose_spec.all
  exact ⟨fun o => ha _ rfl (he.1 o) (fun _ => rfl), ha _ rfl he.2.1 (fun _ => rfl),
    ha _ rfl he.2.2.1 (fun _ => rfl),ha _ rfl he.2.2.2 (fun _ => rfl)⟩

theorem Path.same (hg : Path C r a q G) (hc : ∀ y, |y| < r → C.Agrees D (p y) (q y))
    (hz : z ∈ disk r) (t : ℝ) (i j : ℕ) :
    let P := C.mix a i j (p 0)
    SameOff D P.label P.list ((joined C a i j (F z)).wt t) ((joined C a i j (G z)).wt t) := by
  dsimp only
  rintro (u|v|x) hi hr
  · rfl
  · rfl
  have hx : x ∈ C.list := by simpa [mix,fullSet,Pool.join,pool] using hi
  let f := fun t : ℝ => (p t x:ℂ)
  have he : Air.Ext r f (fun y => G y x) := by
    refine ⟨hg.smooth x hx,fun y hy => ?_⟩
    dsimp only [f];rw [hg.line _ hy]; exact congrArg Complex.ofReal (hc y hy x hx hr)
  have he' : Air.Ext r f (fun y => F y x) := by
    refine ⟨h.smooth x hx,fun y hy => ?_⟩
    dsimp only [f];rw [h.line _ hy]
  exact he.unique he' h.pos hz


end Mist
end Plaquette
