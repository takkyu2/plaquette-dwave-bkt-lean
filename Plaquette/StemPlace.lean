module

public import Plaquette.StemEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pulling back a straight marked path does not require the placement to preserve edges outside the patch. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

variable (k : Placement d n) {w : Mark d}

theorem local_step {e f : Bond d} (he : e ∈ patch d) (hf : f ∈ patch d) (b : Bool) :
    k.edge f = next b (k.edge e) ↔ f = next b e := by
  rw [next_eq,next_eq]
  refine and_congr Iff.rfl ?_
  cases b
  · change k.site f.1 = tip (k.site e.1,e.2) ↔ f.1 = tip e
    rw [← k.step _ he,k.site.injective.eq_iff]
  change tip (k.site f.1,f.2) = k.site e.1 ↔ tip f = e.1
  rw [← k.step _ hf,k.site.injective.eq_iff]

def place : Mark d ↪ Mark n := change k.edge (fun _ => false) (fun _ => false)

theorem pull_ray (h : place k w ∈ available D k.area) (hi : i ≤ D) :
    ray w i ∈ patch d ∧ ray (place k w) i = k.edge (ray w i) := by
  have hh := contained.mp (active.mp h)
  induction i with
  | zero =>
    have ha : k.edge w.1 ∈ (patch d).map k.edge := hh 0 hi
    exact ⟨(Finset.mem_map' _).mp ha,rfl⟩
  | succ i ih =>
    obtain ⟨he,ha⟩ := ih (by omega)
    obtain ⟨f,hf,hb⟩ := mem_map.mp (hh (i+1) hi)
    have hc : f = ray w (i+1) := by
      rw [ray]
      apply (local_step k he hf _).mp
      rw [hb,ray,ha]
      change next (false ^^ w.2.1) _ = _
      simp
    exact ⟨hc ▸ hf,by rw [← hc,hb]⟩

theorem push_ray (h : w ∈ available D (patch d)) (hi : i ≤ D) :
    ray (place k w) i = k.edge (ray w i) := by
  have hh := contained.mp (active.mp h)
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : k.edge (ray w (i+1)) = next w.2.1 (k.edge (ray w i)) :=
      (local_step k (hh i (by omega)) (hh (i+1) hi) _).mpr rfl
    rw [he,ray,ih (by omega)]
    change next (false ^^ w.2.1) _ = _
    simp

theorem place_active (D : ℕ) :
    available D k.area = (available D (patch d)).map (place k) := by
  refine change_active (fun e he => ?_) (fun p => ?_)
  · obtain ⟨f,_,rfl⟩ := mem_map.mp he
    exact mem_map.mpr ⟨f,mem_univ _,rfl⟩
  constructor
  · exact fun h => active.mpr (contained.mpr fun _ hi => (pull_ray k h hi).1)
  intro hp
  change place k p ∈ _
  exact active.mpr (contained.mpr fun i hi =>
    mem_map.mpr ⟨ray p i,contained.mp (active.mp hp) _ hi,(push_ray k hp hi).symm⟩)

end Stem
end Plaquette
