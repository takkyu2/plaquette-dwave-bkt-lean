module

public import Plaquette.AlderDet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A real-space determinant estimate in terms of the actual winding coefficients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Harmonic Coarse Coarse.Background Seed.Coat Seed.Circuit Filter Topology Seed.Reed
open Height hiding flat

variable {n j k l d r L N m : ℕ} {o x y : Site n} {s a t z ε δ E : ℝ}
    {u v : Winding} {F H : Errors n} {U : Bool → Bool → Errors n}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding}


open Horizon PairLimit
variable {α p M B : ℝ} {f : Bool → Bool → Winding → ℝ} {V : Bool → Bool → ℝ}

structure SetOfFour (a : ℝ) (N l : ℕ) (F : Errors n) (X₀ Y₀ : Bool → Site n)
    (U : Bool → Bool → Errors n) : Prop where
  apart : Canopy.distant (Firth.floor N l) X₀ Y₀
  fair : ∀ i j, Fair a (X₀ i) (Y₀ j) F (U i j)
  rows : ∀ i, off (Y₀ i) (Y₀ (!i)) (U i i) (U i (!i))
  cols : ∀ i, off (X₀ i) (X₀ (!i)) (U i i) (U (!i) i)

def weight (K : ℝ) (x y : Site n) (V : ℝ) := gain K x y * V / Horizon.mass K x y

theorem physical (g : Valid a E t z k N l F)
    (h : SetOfFour a N l F X₀ Y₀ U) (ha : 0 < α)
    (ht : 0 < t) (ht' : t ≤ 1/100) (hc : Prepared p M α t n)
    (hK : 1344000 ≤ Theta.root a z ^ 2) (hM : Theta.root a z ^ 2 ≤ M)
    (hb : |1-B*exactSum a F 0 0 0| ≤ leak p n)
    (hm : ∀ i j w, |f i j (twice w) - α*(B*exactSum a (U i j) (X₀ i) (Y₀ j) w)| ≤ leak p n)
    (hf : ∀ i j w, |f i j w| ≤ scalePrice p * Real.exp (-2*Harmonic.size w))
    (ho : ∀ i j, ∀ w ∉ Set.range twice, |f i j w| ≤ leak p n)
    (hs : ∀ i j, HasSum (f i j) (V i j)) :
    |det (fun i j => weight (Theta.root a z^2) (X₀ i) (Y₀ j) (V i j))| ≤ 41*α^2*t := by
  let W := fun i j => amp a z F (U i j) (X₀ i) (Y₀ j)
  refine error (W:=W) ?_ ha ht' ?_
  · intro i j
    have hn := h.apart i j
    have hr := h.fair i j
    obtain ⟨h₁,h₂⟩ := base g hr hn
    have hw : W i j ≤ 2 := h₂.trans (by norm_num)
    have hp : 0 ≤ W i j := le_trans (by norm_num) h₁
    exact ⟨h₁,h₂,normalized ht.le ha.le hc hK (mul_nonneg ha.le hp)
      ((mul_le_mul_of_nonneg_left hw ha.le).trans_eq (mul_comm ..))
      (Alder.mass g hr hn ha.le ht.le hb (hm i j) hK hM (hf i j) (ho i j)) (hs i j)⟩
  have hl : Links a k N l F X₀ Y₀ (fun _ _ => 0) U :=
    ⟨h.apart,(fun _ _ => g.window.short _ (free n)),(fun _ _ => g.window.narrow _ (free n)),
      (fun i j => (h.fair i j).2.2.2.1),(fun i j => (h.fair i j).2.2.2.2.1),
      (fun i j => (h.fair i j).2.2.2.2.2),h.rows,h.cols⟩
  exact four g.check g.present hl

end Alder
end Plaquette
