module

public import Plaquette.ElbowSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Recover each ray and its starting point on an embedded open patch. -/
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

def place : Mark d ↪ Mark n := link (Stem.place k)

theorem place_view (m : Stem.Mark d) : Stem.place k m = (k.edge m.1,m.2) := by
  obtain ⟨e,b,c⟩ := m
  change (k.edge e,false ^^ b,false ^^ c) = _
  simp

theorem place_pole (hm : m ∈ Stem.available D (patch d)) :
    pole (Stem.place k m) = k.site (pole m) := by
  rw [place_view,pole,pole,apply_ite k.site,k.step _ (Stem.active.mp hm (Stem.anchor ..))]
  rfl

theorem place_terminal (hm : m ∈ Stem.available D (patch d)) :
    terminal D (Stem.place k m) = k.site (terminal D m) := by
  rw [tip_eq,tip_eq,Stem.push_ray k hm le_rfl,place_view,apply_ite k.site,
    k.step _ (Stem.contained.mp (Stem.active.mp hm) _ le_rfl)]
  rfl

theorem other_equiv (hw : w.1 ∈ Stem.available l.left (patch d))
    (hm : m ∈ Stem.available l.right (patch d)) :
    Stem.place k m = other l (place k w) ↔ m = other l w := by
  have ho : pole (Stem.place k m) = pole (other l (place k w)) ↔ pole m = pole (other l w) := by
    rw [place_pole k hm,other,other,root,root]
    change k.site (pole m) = pole (Stem.place k w.1) ↔ _
    rw [place_pole k hw,k.site.injective.eq_iff]
  have hr : (Stem.place k m).2 = m.2 := by rw [place_view]
  have hs : (other l (place k w)).2 = (other l w).2 := by
    change (other l (Stem.place k w.1,w.2)).2 = _
    rw [place_view];rfl
  have hd : (other l (place k w)).1.2 = (other l w).1.2 := rfl
  have he {z : ℕ} (p q : Stem.Mark z) :
      p = q ↔ pole p = pole q ∧ p.1.2 = q.1.2 ∧ p.2 = q.2 := by
    refine ⟨by rintro rfl;exact ⟨rfl,rfl,rfl⟩,?_⟩
    rintro ⟨h₁,h₂,h₃⟩
    rw [← recover p,sign,h₁,h₂,h₃]
    exact recover q
  rw [he,he m,ho,hr,hs,hd]
  rfl

end Elbow
end Plaquette
