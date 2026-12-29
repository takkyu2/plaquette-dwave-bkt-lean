module

public import Plaquette.InitialGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The entire initial comparison condition follows from equality of scalar weights at the remote input sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}

def SameOff (D : Coarse.Background n) (L : α → Label n) (E : Finset α) (c u : α → ℂ) :=
  ∀ i ∈ E, D.remote 0 (L i) → u i = c i

theorem Layout.matching (g : Layout H L E W) (a : SameOff D L E c u) (s : ℝ) :
    D.Matches s 0 (feed s 0 0 H L E W c) (feed s D.field D.offset H L E W u) := by
  intro X _ hr ψ hx
  unfold feed press
  rw [map_sum]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨hb,rfl⟩ := mem_filter.mp ha
  have ht := (mem_zones.mp hb).1
  have he : term H u A = term H c A := by
    have h₁ : ∏ i ∈ A, u i = ∏ i ∈ A, c i :=
      prod_congr rfl fun i hi => a i (ht hi)
        (fun x hu => hr x (into_region L hi hu))
    rw [term,term,h₁]
  rw [block,block,he,map_smul,shift_letter (g.localSum ht) hx]

end Seed
end Plaquette
