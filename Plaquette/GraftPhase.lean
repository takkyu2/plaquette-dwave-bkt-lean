module

public import Plaquette.ArborLift
public import Plaquette.LineTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Extension of Laurent frequencies by zero on unused edges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Graft
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Cellar Cellar.Wire Beads
open Harmonic Seed.Coat Arbor
open scoped Matrix.Norms.L2Operator Classical
variable {E D V W ι ρ κ ν J O : Type}

variable (p : E ↪ D)

def insertFreq (j : Freq E) : Freq D := Function.extend p j 0

theorem insert_at (j : Freq E) (i : E) : insertFreq p j (p i) = j i :=
  p.injective.extend_apply j 0 i

theorem insert_out (j : Freq E) {i : D} (h : i ∉ Set.range p) : insertFreq p j i = 0 := by
  unfold insertFreq Function.extend
  rw [dite_eq_right (show ¬∃ q, p q = i from h)]
  rfl

theorem insert_inj : Function.Injective (insertFreq p) := by
  intro j k he
  funext e
  rw [← insert_at p j e,he,insert_at]

theorem insert_local {u : Freq D} {A : Finset E} (hu : On (A.map p) u) :
    insertFreq p (u ∘ p) = u := by
  funext e
  by_cases h : e ∈ Set.range p
  · obtain ⟨i,rfl⟩ := h
    exact insert_at p _ _
  rw [insert_out p _ h]
  exact (hu e (fun he => h (by obtain ⟨i,_,hi⟩ := mem_map.mp he;exact ⟨i,hi⟩))).symm

variable [Fintype E] [Fintype D]
theorem phase_at (j : Freq E) (z : D → ℂ) :
    phase (insertFreq p j) z = phase j (z ∘ p) := by
  rw [phase,← sum_subset (subset_univ (univ.map p)) (fun e _ he => by
    rw [insert_out p j (fun h => he (by obtain ⟨q,rfl⟩ := h;exact mem_map.mpr ⟨q,mem_univ _,rfl⟩))]
    simp),sum_map,phase]
  simp only [insert_at,Function.comp_apply]

theorem extend_coeff {U : (E → ℂ) → ℂ} {H : (D → ℂ) → ℂ}
    {b : Freq E → ℂ} {c : Freq D → ℂ} (hb : Laurent U b) (hc : Laurent H c)
    (he : ∀ z, H z = U (z ∘ p)) (j : Freq E) : c (insertFreq p j) = b j := by
  let f := Function.extend (insertFreq p) b 0
  have hf (j : Freq E) : f (insertFreq p j) = b j := (insert_inj p).extend_apply _ _ _
  have hv : Laurent H f := by
    intro z
    rw [he z]
    refine ((insert_inj p).hasSum_iff (f:=fun w => Complex.exp (phase w z) * f w) ?_).mp ?_
    · intro i hi
      have hu : f i = 0 := by
        unfold f Function.extend
        rw [dite_eq_right (show ¬∃ q, insertFreq p q = i from hi)]
        rfl
      simp [hu]
    simpa only [Function.comp_def,phase_at,hf] using hb (z ∘ p)
  exact (congrFun (hc.unique hv) _).trans (hf j)

end Graft
end Plaquette
