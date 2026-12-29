module

public import Plaquette.SetupStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Zero extension to new labels does not enlarge the restricted local mass. -/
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


theorem restrict_sum (j k : ℕ) (q : Label n → ℝ) (r : ℝ) (hj : j ≤ k) (o : Site n) :
    ∑ X ∈ around (labels n k) id (spanR k) o, paidRate k r id (restrictTo j q) X =
    ∑ X ∈ around (labels n j) id (spanR k) o, paidRate k r id q X := by
  have he : around (labels n j) id (spanR k) o ⊆ around (labels n k) id (spanR k) o :=
    filter_subset_filter _ (fun X hx =>
      mem_labels.mpr (link_mono (mem_labels.mp hx) (reach_le hj)))
  rw [← sum_subset he]
  · exact sum_congr rfl fun X hx => by simp [paidRate,restrictTo,(mem_around.mp hx).1]
  intro X hx hn
  have hv : X ∉ labels n j := fun h => hn (mem_around.mpr ⟨h,(mem_around.mp hx).2⟩)
  simp [paidRate,restrictTo,hv]

theorem extend_rates (hj : j ≤ k) (hr : 1 ≤ r)
    (a : ∀ X ∈ labels n j, Good s h k X (F X) (q X))
    (l : LocalSum k (labels n j) id (paidRate k r id q) M) :
    Rates s h k r (restrictTo j F) (restrictTo j q) M := by
  have hp : ∀ X ∈ labels n k, Good s h k X (restrictTo j F X) (restrictTo j q X) := by
    intro X _
    simp only [restrictTo]
    split
    · exact a X (by assumption)
    exact Good.zero ..
  refine ⟨hp,l.base,fun X hx =>
    mul_nonneg (charge_pos hr _ _).le (hp X hx).cost.nonneg,fun o => ?_⟩
  rw [restrict_sum _ _ _ _ hj]
  exact l.bound o
variable {ρ : ℝ} (c : Setup n s h j k b r ρ)

include c

theorem Setup.linear (a : Sized s h j r F M) (he : EvenAt j F) (t : ℂ) :
    Sized s h k r (restrictTo j ((basic j k F t).left j k)) (grow b*ρ*M) := by
  obtain ⟨q,g⟩ := a
  have hp : ∀ X ∈ labels n j,
      Good s h k X ((basic j k F t).left j k X) (shrinkRate j ρ q X) := by
    intro X hx; rw [basic_left k F t hx]; exact c.save g he hx
  rw [mul_right_comm,mul_comm _ ρ]
  exact (extend_rates c.wide.scale_lt.le c.one hp
    (((g.pay.zoom c.wide.toZoom).scale c.gain.le).lower
      (fun X hx => mul_nonneg (charge_pos c.one _ _).le (hp X hx).cost.nonneg)
      (fun X hx => c.shrink_paid hx (g.good X hx).cost.nonneg))).sized

end Coarse
end Plaquette
