module

public import Plaquette.CoarseHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All nonempty connected subsets of the torus at a given scale. Connectivity passes through a union of touching connected sets. -/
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


def pixel (n d : ℕ) : Contact (Site n) where
  hit x y := R (x-y) ≤ d
  self _ := by simp [R_zero]
  symm {x y} he := by rw [reverse_dist]; exact he

def labels (n j : ℕ) := zones (pixel n (reach j)) univ

@[simp] theorem mem_labels : X ∈ labels n j ↔ Linked (pixel n (reach j)) X := by
  simp [labels]

theorem one_label (j : ℕ) (x : Site n) : ({x}:Label n) ∈ labels n j :=
  mem_labels.mpr (Linked.single _ _)

theorem link_mono (h : Linked (pixel n a) X) (ha : a ≤ d) : Linked (pixel n d) X :=
  ⟨h.1,fun _ hx _ hy => (h.2 _ hx _ hy).lift (f:=id) (fun _ hx => hx)
    fun _ hu _ hv he => .step hu hv (le_trans he ha)⟩

theorem link_span (h : ∀ x ∈ A, Linked (pixel n d) (Y₀ x)) (hp : Polymer.Link (graph d Y₀) A x y)
    {u v : Site n} (hu : u ∈ Y₀ x) (hv : v ∈ Y₀ y) :
    Polymer.Link (pixel n d) (region Y₀ A) u v := by
  induction hp generalizing u v with
  | @step i t hi ht he =>
    obtain ⟨p,hp,q,hq,hd⟩ := (band_edge (h i hi).1).mp he
    have ha := into_region Y₀ hi
    have hb := into_region Y₀ ht
    exact (((h i hi).2 _ hu _ hp).sub ha).join
      ((Polymer.Link.step (G:=pixel n d) (ha hp) (hb hq) hd).join (((h t ht).2 _ hq _ hv).sub hb))
  | join p _ ih ik =>
    obtain ⟨z,hz⟩ := (h _ p.right).1
    exact (ih hu hz).join (ik hz hv)

theorem link_region (h : ∀ x ∈ A, Linked (pixel n d) (Y₀ x)) (ha : Linked (graph d Y₀) A) :
    Linked (pixel n d) (region Y₀ A) := by
  refine ⟨region_some ha.1 (fun _ hx => (h _ hx).1),fun u hu v hv => ?_⟩
  obtain ⟨x,hx,hu⟩ := mem_region.mp hu
  obtain ⟨y,hy,hv⟩ := mem_region.mp hv
  exact link_span h (ha.2 x hx y hy) hu hv

theorem reach_le (hj : j ≤ k) : reach j ≤ reach k :=
  Nat.mul_le_mul_left _ (span_mono hj)

end Coarse
end Plaquette
