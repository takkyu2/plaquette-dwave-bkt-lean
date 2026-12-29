module

public import Plaquette.ArborGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Open currents in a patch are independent of its placement in the ambient torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

variable {d : ℕ}
namespace Placement

def pull (p : Placement d n) (j : Current n) : Current d := j ∘ p.edge

def push (p : Placement d n) (u : Current d) : Current n :=
  Function.extend p.edge u 0

theorem pull_push (p : Placement d n) (u : Current d) : p.pull (p.push u) = u := by
  funext e
  exact p.edge.injective.extend_apply u 0 e

theorem push_out (p : Placement d n) (u : Current d) (h : e ∉ Set.range p.edge) :
    p.push u e = 0 := by
  unfold push Function.extend
  rw [dite_eq_right (show ¬∃ q, p.edge q = e from h)]
  rfl

theorem push_pull (p : Placement d n) (hj : On p.area j) : p.push (p.pull j) = j := by
  funext e
  by_cases h : e ∈ Set.range p.edge
  · obtain ⟨q,rfl⟩ := h
    exact congrFun (p.pull_push (p.pull j)) q
  rw [p.push_out _ h]
  exact (hj e (fun he => h (by obtain ⟨a,_,ha⟩ := mem_map.mp he;exact ⟨a,ha⟩))).symm

theorem pull_on (p : Placement d n) (hj : On p.area j) : On (patch d) (p.pull j) := by
  intro e he
  apply hj (p.edge e)
  intro h
  obtain ⟨q,hq,heq⟩ := mem_map.mp h
  exact he ((p.edge.injective heq) ▸ hq)

theorem pull_box (p : Placement d n) (hj : j ∈ box p.area N) : p.pull j ∈ box (patch d) N :=
  mem_box.mpr ⟨p.pull_on (mem_box.mp hj).1,fun _ => (mem_box.mp hj).2 _⟩

theorem push_box (p : Placement d n) {u : Current d} (hu : u ∈ box (patch d) N) :
    p.push u ∈ box p.area N := by
  rw [mem_box]
  constructor
  · intro e he
    by_cases h : e ∈ Set.range p.edge
    · obtain ⟨q,rfl⟩ := h
      exact (congrFun (p.pull_push u) q).trans
        ((mem_box.mp hu).1 q (fun h => he (mem_map.mpr ⟨q,h,rfl⟩)))
    exact p.push_out u h
  intro e
  by_cases h : e ∈ Set.range p.edge
  · obtain ⟨q,rfl⟩ := h
    rw [show p.push u (p.edge q) = _ from congrFun (p.pull_push u) q]
    exact (mem_box.mp hu).2 _
  simp [p.push_out u h]

theorem flow (p : Placement d n) (hj : On p.area j) (f : Angular.Field n) :
    outflow j f = outflow (p.pull j) (f ∘ p.site) := by
  simp only [outflow]
  rw [← sum_subset (subset_univ p.area) (fun e _ he => by rw [hj e he];simp),
    ← sum_subset (subset_univ (patch d)) (fun e _ he => by rw [p.pull_on hj e he];simp),
    area,sum_map]
  refine sum_congr rfl fun e he => ?_
  simp only [Function.comp_apply,p.step e he]
  rfl

theorem conservation (p : Placement d n) (hj : On p.area j) :
    closed j ↔ closed (p.pull j) := by
  refine ⟨fun h f => ?_,fun h f => (p.flow hj _).trans (h _)⟩
  have he : (Function.extend p.site f 0) ∘ p.site = f :=
    funext fun x => p.site.injective.extend_apply f _ x
  rw [← he,← p.flow hj,h]

end Placement

def Consistent (F : Errors d) (G : Errors n) :=
  ∀ (p : Placement d n) (j : Current n), On p.area j → G p.area j = F (patch d) (p.pull j)

theorem Consistent.open_eq {G : Errors d} (h : Consistent G F) (p : Placement d n) (N : ℕ) :
    openSum F N p.area = openSum G N (patch d) := by
  refine sum_bij' (fun j _ => p.pull j) (fun k _ => p.push k) (fun _ hj => p.pull_box hj)
    (fun _ hk => p.push_box hk) (fun _ hj => p.push_pull (mem_box.mp hj).1)
    (fun _ _ => p.pull_push _) ?_
  intro j hj
  have hu := (mem_box.mp hj).1
  simp only [p.conservation hu,h p _ hu]

end Arbor
end Plaquette
