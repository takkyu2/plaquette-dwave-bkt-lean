module

public import Plaquette.MistPrice
public import Plaquette.BellFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Complex weights in the same finite current alphabet. The local budget uses absolute values. -/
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

def tint (C : Circuit n α) (c : α → ℂ) : Pool n α :=
  {C.pool 0 with wt := fun _ => c}

def joined (C : Circuit n α) (a : ℝ) (i j : ℕ) (c : α → ℂ) :=
  fullSet a i j (tint C c)

theorem tint_real (C : Circuit n α) (f : α → ℝ) :
    tint C (fun i => (f i:ℂ)) = C.pool f := rfl

theorem safe (h : C.Localized) (ha : Big a) (hx : t ∈ Theta.interval a)
    (hf : C.Budget a (fun i => ‖c i‖)) :
    (tint C c).Safe a (Theta.root a t) t spare := by
  have hh := h.safe ha hx hf
  have he : (tint C c).rated a (Theta.root a t) t =
      (C.pool fun i => ‖c i‖).rated a (Theta.root a t) t := by
    funext i
    simp only [Pool.rated,tint,pool,raisePrice,Seed.price,
      Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact ⟨hh.layout,hh.distinct,hh.rank,by rw [he];exact hh.budget⟩

theorem lift_cost (h : C.Localized) (ha : Big a) (hx : t ∈ Theta.interval a)
    (hf : C.Budget a (fun i => ‖c i‖)) (i j : ℕ) :
    (joined C a i j c).Ready a (Theta.root a t) t :=
  ready ha hx (safe h ha hx hf) (fun _ _ => rfl) i j

theorem merge_smooth (h : Smooth r C.list F) (a t : ℝ) (i j : ℕ) :
    Smooth r (C.mix a i j 0).list (fun z => (joined C a i j (F z)).wt t) := by
  rintro (u|v|x) hi
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  exact h x (by simpa [mix,fullSet,Pool.join,pool] using hi)

theorem tint_action (h : C.Reindexes b₀ π₀ σ) (he : ∀ z, π₀.value z = z)
    (hc : ∀ i ∈ C.list, c (σ i) = c i) (s t : ℝ) :
    (tint C c).HasAction π₀ s t := by
  refine ⟨σ,h.allowed,h.site,h.gate,fun _ _ => rfl,?_,?_,h.wire⟩
  · intro i hi
    rw [he]
    exact hc i hi
  intro i hi
  exact (congrArg (fun I => key s (I,0)) (h.wire _ hi)).trans (turn_stamp π₀ _ _)


end Mist
end Plaquette
