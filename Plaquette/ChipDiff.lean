module

public import Plaquette.ChipPool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Remove one matching edge at a time. The terminal weight depends only on the quality of the two local comparisons. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F : Finset E → Finset V → ℂ} {C L c R ξ δ ε : ℝ} {k : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {B H : ℝ} {p : ℕ}

variable {s : V → Seen J} {Y : Finset V} {f : Finset E → V → ℂ}

def Restrained (I : Finset E) (ends : E → Finset V) (Y : Finset V)
    (f : Finset E → V → ℂ) (s : V → Seen J) (δ H B : ℝ) : Prop :=
  (∀ v ∈ Y, ∀ U ⊆ I, ‖f U v‖ ≤ B) ∧
  (∀ v ∈ Y, ∀ U ⊆ I, ∀ W ⊆ I, ‖f U v - f W v‖ ≤ 2 * B * risk δ H (s v)) ∧
  ∀ v ∈ Y, ∀ U ⊆ I, ∀ W ⊆ I, (∀ e ∈ I, v ∈ ends e → (e ∈ U ↔ e ∈ W)) →
    f U v = f W v

omit [DecidableEq V] [DecidableEq J] [Fintype J] in
theorem Restrained.shrink (h : Restrained I ends Y f s δ H B)
    (hi : D ⊆ I) (hy : T ⊆ Y) : Restrained D ends T f s δ H B := by
  refine ⟨fun v hv U hu => h.1 v (hy hv) U (hu.trans hi),
    fun v hv U hu W hw => h.2.1 v (hy hv) U (hu.trans hi) W (hw.trans hi),?_⟩
  intro v hv U hu W hw he
  apply h.2.2 v (hy hv) U (hu.trans hi) W (hw.trans hi)
  intro e hi hv
  by_cases hd : e ∈ D
  · exact he e hd hv
  simp [mt (@hu e) hd,mt (@hw e) hd]

omit [DecidableEq E] [DecidableEq J] in
theorem Restrained.pair (h : Restrained I ends Y f s δ H B)
    (hR : Rates J p δ H) (hb : 0 ≤ B)
    {e : E} (he : e ∈ I) (hh : (ends e).card = 2) (hy : ends e ⊆ Y) :
    ‖(∏ v ∈ ends e, f {e} v) - (∏ v ∈ ends e, f ∅ v)‖ ≤
      stake (ends e) δ H s * (2*B)^2 := by
  obtain ⟨v,w,hne,heq⟩ := card_eq_two.mp hh
  have hv : v ∈ Y := hy (by simp [heq])
  have hw : w ∈ Y := hy (by simp [heq])
  have hi := singleton_subset_iff.mpr he
  have hu := empty_subset I
  simp only [stake,heq,prod_pair hne,sum_pair hne]
  rw [show f {e} v * f {e} w - f ∅ v * f ∅ w =
    (f {e} v - f ∅ v) * f {e} w + f ∅ v * (f {e} w - f ∅ w) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hv' := hR.pos.le.trans (hR.risk_le (s v)).1
  have hw' := hR.pos.le.trans (hR.risk_le (s w)).1
  refine (add_le_add (mul_le_mul (h.2.1 v hv _ hi _ hu) (h.1 w hw _ hi)
    (norm_nonneg _) (by positivity)) (mul_le_mul (h.1 v hv _ hu)
    (h.2.1 w hw _ hi _ hu) (norm_nonneg _) hb)).trans ?_
  linarith only [show 0 ≤ (risk δ H (s v)+risk δ H (s w))*B^2 by positivity]

theorem Picked.separate (h : Picked A ends T I) (hs : Sparse A ends)
    {e f : E} (he : e ∈ I) (hf : f ∈ I) (hne : e ≠ f) :
    Disjoint (ends e) (ends f) := by
  by_contra hd
  exact disjoint_left.mp (h.2.2.1 e he f hf hne)
    (mem_star.mpr ⟨h.1 hf,hd⟩) (star_self hs (h.1 hf))

end Beads
end Plaquette
