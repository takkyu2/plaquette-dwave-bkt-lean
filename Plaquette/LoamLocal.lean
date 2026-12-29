module

public import Plaquette.LoamLeft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Propagation of local agreement with one common origin through an exact comparison step. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}

variable {E : Background n} {F : Batch n}
    (a : D.CanLift s h j) (a' : E.CanLift s h j)
    (c : Budget s h j k (D.tilted s h j k v G))
    (c' : Budget s h j k (E.tilted s h j k v F))
    (p : Patch s h t ε j k D E o d)
    (he : 0 ≤ ε) (hu : ε ≤ 1) (hh : 0 ≤ h)
    (hj : j ≤ k) (hm : 1 ≤ M)


include a a' c c' p he hu hh hj hm in
theorem wrap (hG : Nearby s h t ε j G F o d M) :
    Wrapped s (h/4) t ε j k (D.tilted s h j k v G) (E.tilted s h j k v F)
      o d (feeStep d M) := by
  have hl := feeStep_ge d hm
  have hw := hm.trans hl
  constructor <;> rintro ⟨X,_|x⟩ hx
  · obtain ⟨hx,hs,_⟩ := mem_filter.mp hx
    exact (hG X (mem_slots.mp hx) hs).mono he hl
  · exact (Link.zero ..).mono he (zero_le_one.trans hw)
  · obtain ⟨hx,hs,_⟩ := mem_filter.mp hx
    have hj' := mem_slots.mp hx
    exact remains a a' c c' p he hu hh hj hm hj' hs (hG X hj' hs)
  · obtain ⟨hx,hs,_⟩ := mem_filter.mp hx
    by_cases h₀ : valid j X x
    · simp only [place,ite_eq_left h₀,Plan.output,retain]
      exact (offers a a' c c' p he hu hh (mem_slots.mp hx) hs x).mono he hw
    simp only [Plan.output,retain,funded,ite_eq_right h₀]
    exact (Link.zero ..).mono he (zero_le_one.trans hw)
  · obtain ⟨hx,hs,_⟩ := mem_filter.mp hx
    have hj' := mem_slots.mp hx
    exact (coins c p he hh hj hm hj' hs (hG X hj' hs)).mono he hl
  exact Dual.zero he (zero_le_one.trans hw)

def updateCost (d : ℕ) (M : ℝ) := 1 + nextPrice d (feeStep d M)

theorem updateCost_ge (d : ℕ) (hm : 1 ≤ M) : 1 ≤ updateCost d M := by
  have hp := zero_le_one.trans (hm.trans (feeStep_ge d hm))
  unfold updateCost nextPrice highPrice termPrice feePiece priceQ price
  exact le_add_of_nonneg_right (by positivity)

include a a' c c' he hu hh hj hm in
theorem nearby_step (hp : Patch s h t ε j k D E o (d+spanR j))
    (hG : Nearby s h t ε j G F o (d+spanR j) M) :
    Nearby s h t ε k ((D.tilted s h j k v G).next j k)
      ((E.tilted s h j k v F).next j k) o d (updateCost (d+spanR j) M) := by
  intro X _ hx
  exact (compare_step c.inverses c'.inverses he (hm.trans (feeStep_ge _ hm)) hj
    (wrap a a' c c' hp he hu hh hj hm hG) hx).mono he (le_add_of_nonneg_left zero_le_one)

end Loam
end Coarse
end Plaquette
