module

public import Plaquette.ElbowPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Two-arm labels and currents restrict consistently to every open patch. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

variable (k : Placement d n) {w : Mark d} {W : Group d} {m : Stem.Mark d}

theorem place_active (l : Form) :
    available l k.area = (available l (patch d)).map (place k) := by
  ext p
  constructor
  · intro hp
    have hh := active.mp hp
    rw [Stem.place_active,Stem.place_active] at hh
    obtain ⟨w,hw,h₁⟩ := Finset.mem_map.mp hh.1
    obtain ⟨m,hm,h₂⟩ := Finset.mem_map.mp hh.2
    let q : Mark d := (w,p.2)
    have he : place k q = p := Prod.ext h₁ rfl
    have h₃ := (other_equiv (w:=q) (l:=l) k hw hm).mp (by rw [he];exact h₂)
    exact Finset.mem_map.mpr ⟨q,active.mpr ⟨hw,h₃ ▸ hm⟩,he⟩
  rintro hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨h₁,h₂⟩ := active.mp hw
  rw [active,Stem.place_active,Stem.place_active]
  exact ⟨Finset.mem_map.mpr ⟨_,h₁,rfl⟩,Finset.mem_map.mpr ⟨_,h₂,(other_equiv k h₁ h₂).mpr rfl⟩⟩

theorem pull_jump (hw : w ∈ available l (patch d)) (e : Bond d) :
    jump l (place k w) (k.edge e) = jump l w e := by
  obtain ⟨h₁,h₂⟩ := active.mp hw
  rw [jump,jump,Pi.add_apply,Pi.add_apply,← (other_equiv k h₁ h₂).mpr rfl,
    Stem.pull_jump k h₂,show (place k w).1 = Stem.place k w.1 from rfl,Stem.pull_jump k h₁]

theorem pull_shift (hw : W ⊆ available l (patch d)) (j : Current n) :
    k.pull (j + shift l (W.map (place k))) = k.pull j + shift l W := by
  funext e
  simp only [Placement.pull,Function.comp_apply,Pi.add_apply,shift,sum_map,Stem.sum_at]
  exact congrArg (_ + ·) (sum_congr rfl fun p hp => pull_jump k (hw hp) e)

theorem push_marks (hw : W ⊆ available l (patch d)) :
    marks l (W.map (place k)) = (marks l W).map k.site := by
  ext x
  simp only [marks,mem_image,Finset.mem_map]
  constructor
  · rintro ⟨p,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨first l q,⟨q,hq,rfl⟩,(place_terminal k (active.mp (hw hq)).1).symm⟩
  rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
  exact ⟨_,⟨q,hq,rfl⟩,place_terminal k (active.mp (hw hq)).1⟩

def Coherent (G : Family d) (F : Family n) :=
  ∀ k : Placement d n, ∀ X : Finset (Site d), ∀ j, On k.area j →
    F (X.map k.site) k.area j = G X (patch d) (k.pull j)

theorem consistent {G : Family d} (hc : Coherent G F) (l : Form) (t : ℝ) :
    Consistent (addPaths l G t) (addPaths l F t) := by
  intro k j hj
  refine reindex _ (place_active k l) ?_
  intro W hw
  have hm : W.map (place k) ⊆ available l k.area := by
    rw [place_active]
    exact map_subset_map.mpr hw
  rw [push_marks k hw,hc _ _ _ (move_on hj hm),pull_shift k hw]

end Elbow
end Plaquette
