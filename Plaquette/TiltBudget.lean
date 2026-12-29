module

public import Plaquette.AllocOld
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Old-scale costs of all the shifted allocations and the common reference scalar. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

variable {ρ : ℝ} {q : Label n → ℝ}
    (c : Setup n s h j k b r ρ)
    (g : Rates s h j r v.F q M) (hd : v.t = 0 ∨ dial j ≤ 1)

def totalFee (j : ℕ) (t : ℝ) (q : Label n → ℝ) := q+pointPrice j t
def globalFee (M t : ℝ) := M + multiplierCost*|t|

include c g hd

theorem Setup.reference_fee :
    Rates s h j r (v.raw j) (totalFee j v.t q) (globalFee M v.t) := by
  rw [globalFee,← Real.norm_eq_abs,← Complex.norm_real]
  exact c.input g (hd.imp_left fun he => by rw [he,Complex.ofReal_zero])

theorem Setup.reserve (hx : X ∈ labels n j) (ho : valid j X o) :
    Good s h j {o} (Coarse.alloc j k v.F v.t X o) (allocCost h * totalFee j v.t q X) := by
  have h₁ := old_project (g.good X hx) c.wide.toZoom c.pos c.small
    (small_of_tiles ho.1 ho.2)
  have h₂ : Good s h j {o} (stripe k v.t X) (pointPrice j v.t X) := by
    by_cases hh : ∃ y, X = {y}
    · obtain ⟨y,rfl⟩ := hh
      have hv := mem_singleton.mp ho.2
      subst y
      simp only [stripe,pointPrice,pointRate,single_value]
      exact old_marginal s c.pos.le c.small c.fit
        (hd.imp_left fun he => by rw [he,Complex.ofReal_zero]) k o
    simpa only [stripe,pointPrice,pointRate,single_nil _ hh] using Good.zero s h j {o}
  rw [totalFee,Pi.add_apply,mul_add]
  exact h₁.add (h₂.mono (le_mul_of_one_le_left h₂.cost.nonneg (alloc_one _)))

theorem Setup.shift_alloc (a : D.CanLift s h j) (hx : X ∈ labels n j)
    (ho : valid j X o) (G : Batch n) :
    Good s (h/2) k {o} ((D.tilted s h j k v G).give X o)
      (‖share X‖*(allocCost h * totalFee j v.t q X)) := by
  have hu := c.reserve g hd hx ho
  by_cases hr : D.remote j X
  · simp only [Background.tilted,hr,ite_true,Background.reference,basic,map_smul]
    have hh := (a.gives hx ho.1 hr).2.smaller (singleton_subset_iff.mpr ho.2)
    exact ((hu.shift c.pos.le hh).delay c.wide.scale_lt.le).scale _
  simp only [Background.tilted,hr,ite_false]
  exact (Good.zero ..).mono (mul_nonneg (norm_nonneg _) hu.cost.nonneg)

end Coarse
end Plaquette
