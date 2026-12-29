module

public import Plaquette.RestrictCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The four allocation bounds follow from the homogeneous norm and elementary scale inequalities. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}

variable {ρ : ℝ} (c : Setup n s h j k b r ρ)

include c

theorem Setup.alloc (a : Rates s h j r F q M) (hx : X ∈ labels n j)
    (ho : valid j X o) (t : ℂ) :
    Good s h k {o} (Coarse.alloc j k F t X o) (q X + pointPrice j t X) := by
  have hq := a.good X hx
  have h₁ : Good s h k {o} (project (roll j k (F X)) o) (q X) := by
    refine ⟨(project_on _ _).mono (Subset.refl _) (room_three _),?_⟩
    apply (hq.cost.project_le c.wide.toZoom c.pos c.small (small_of_tiles ho.1 ho.2)).mono
    exact mul_le_of_le_one_left hq.cost.nonneg c.tiny
  refine h₁.add ?_
  by_cases hX : ∃ v, X = {v}
  · obtain ⟨v,rfl⟩ := hX
    have ht := mem_singleton.mp ho.2
    subst v
    simp only [stripe,pointPrice,pointRate,single_value]
    exact (mode_bound _ c.pos.le c.small c.wide.fits (Or.inr c.wide.dial_le) o).mono
      (mode_decr c.wide.scale_lt.le _)
  simpa [stripe,pointPrice,pointRate,single_nil _ hX] using Good.zero s h k {o}

theorem Setup.input (a : Rates s h j r F q M) (hd : t = 0 ∨ dial j ≤ 1) :
    Rates s h j r (family j F t) (q+pointPrice j t) (M+multiplierCost*‖t‖) :=
  a.add (stripe_rates _ _ c.pos.le c.small c.fit hd)

theorem Setup.grant (a : Rates s h j r F q M) (he : EvenAt j F) (hd : t = 0 ∨ dial j ≤ 1) :
    Grant s h j k (basic j k F t) (q+pointPrice j t) (quota (q+pointPrice j t)) := by
  have e := c.input a hd
  refine ⟨e.good,fun X hx => ?_,fun X hx => ?_,fun X hx o ho => (c.alloc a hx ho t).scale _⟩
  · rw [basic_left k F t hx]
    apply (c.save a he hx).mono
    have h₀ := ((stripe_rates s r c.pos.le c.small c.fit hd).good X hx).cost.nonneg
    apply le_trans _ (le_add_of_nonneg_right h₀)
    rw [shrinkRate]; split
    · exact mul_le_of_le_one_left (a.good X hx).cost.nonneg c.weak
    exact le_rfl
  have g := e.good X hx
  rw [Plan.cash]
  split
  · exact (g.heat c.wide.scale_lt.le).cost.fixed_value c.pos.le
  simpa using g.cost.nonneg

end Coarse
end Plaquette
