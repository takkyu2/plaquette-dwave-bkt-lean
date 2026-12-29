module

public import Plaquette.GlenShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Close the initial patch conditions from equality of coefficients off the moved sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Glen
open Harmonic Canopy Background Loam

variable {n j k l d r L N : ℕ} {X Y : Label n} {o x y z : Site n} {F G : Batch n}
    {s h a t ε δ : ℝ} {D H : Background n} {u v : Winding} {b : Bool}

open Seed

variable {α : Type} {A : Finset α} {Q : Contact α} {P : α → Label n}
    {W : α → Word n} {c f : α → ℂ}

theorem shifted (g : Layout Q P A W) (ha : SameOff (apartFrom x y) P A c f)
    (hr : (apartFrom x y).remote 0 X) {ψ : Face n}
    (hx : (Loam.drift D H).lifted s 0 X ψ) :
    feed s D.field D.offset Q P A W c X =
      shiftBy ψ (feed s H.field H.offset Q P A W f X) := by
  unfold feed press
  rw [map_sum]
  refine sum_congr rfl fun B hb => ?_
  obtain ⟨hb',rfl⟩ := mem_filter.mp hb
  have ht := (mem_zones.mp hb').1
  have he : Polymer.term Q f B = Polymer.term Q c B := by
    have h₁ : ∏ i ∈ B, f i = ∏ i ∈ B, c i :=
      prod_congr rfl fun i hi => ha i (ht hi)
        (fun x hu => hr x (into_region P hi hu))
    rw [Polymer.term,Polymer.term,h₁]
  unfold Seed.block
  rw [he,map_smul,relative_letter (g.localSum ht) hx]

def unit (s h : ℝ) (G : Batch n) := ∀ X ∈ labels n 0, Test.Bound s (h/2) 0 X (G X) 1

def source (s : ℝ) (D : Background n) (Q : Contact α) (P : α → Label n)
    (A : Finset α) (W : α → Word n) (c : α → ℂ) := feed s D.field D.offset Q P A W c

theorem share (w : Zoomed a h ε N l)
    (ha : 0 < a) (hs : a ≤ s) (hh : 0 ≤ h) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hx : distance N l < R (o-x)) (hy : distance N l < R (o-y))
    (hu : shortBand n (l+1) u) (hv : shortBand n (l+1) v)
    (g : Layout Q P A W) (hf : SameOff (apartFrom x y) P A c f)
    (hc : unit s h (source s (line b o x u) Q P A W c))
    (hd : unit s h (source s (line b o y v) Q P A W f)) :
    Briar.Shares s h ε (line b o x u) (line b o y v)
      (source s (line b o x u) Q P A W c) (source s (line b o y v) Q P A W f) o N := by
  have h₀ {j k d : ℕ} (hj : j ≤ N) (hk : k ≤ N) (hd : d ≤ N) :=
    w.patch ha hs hh he hx hy hu hv b hj hk hd
  refine ⟨ε,_,he,le_rfl,he',?_,fun _ hj _ hk _ hd => h₀ hj hk hd⟩
  intro X hX hY
  obtain ⟨ψ,hψ,hl⟩ := (h₀ (Nat.zero_le _) (Nat.zero_le _) le_rfl).relative
  exact moved hψ he he' hh (hc X hX) (hd X hX)
    (shifted g hf (inside hx hy hY) (within hl hY))

end Glen
end Coarse
end Plaquette
