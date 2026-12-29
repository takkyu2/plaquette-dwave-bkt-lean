module

public import Plaquette.MistFinite
public import Plaquette.BellFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Remove the mode and width cutoffs on a common holomorphic disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mist
open scoped Classical
open Test Filter Topology Polymer Harmonic Coarse Coarse.Sky Coarse.Choices Coarse.Background Seed
open Height hiding flat
variable {n j k d m : ℕ} {x y : Site n} {a s r b ε t L : ℝ} {w w₀ : Winding}
  {α : Type} {E A : Finset α} {H : Contact α} {X : α → Label n} {W : α → Word n}
  {e : α → ℕ} {c u : α → ℂ} {f g : ℝ → α → ℂ} {F G : ℂ → α → ℂ} {z : ℂ}

open Pool Circuit
variable {C : Circuit n α} {π₀ : Picture n} {p q : ℝ → α → ℝ} {b₀ : α → ℝ}
  {σ : Equiv.Perm α} {i l : ℕ} {D : Coarse.Background n}

variable [DecidableEq α] (hl : C.Localized) (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m w₀ (Choices.tiny a) (other a) ε) (he : ε ≤ 1/100)
    (hf : Path C r a p F) (hg : Path C r a q G) (hs : Even C p r)
    (hc : ∀ y₀, |y₀| < r → C.Agrees (wireData x y w) (p y₀) (q y₀))
    (hw : shortBand n (levels d m) w) (hxy : x=y ∨ 13440000 ≤ R (x-y))

include hl ha hb he hf hg hs hc hw hxy

theorem stack (i : ℕ) :
    ∃ t ∈ Theta.interval a, Air.Pair (window n a r) (limitCost n) 2
      (fun v => C.stack a i t (p v) 0 0 0)
      (fun v => C.stack a i t (q v) x y w) := by
  obtain ⟨t,u,e,ht,he',hk⟩ := Circuit.pick (finite hl ha hb he hf hg hs hc hw hxy i)
  have h := Air.Pair.pass (window_pos ha.big hf.pos n) hk
    (fun v _ => ht.first ha.big he' C (p v) i 0 0)
    (fun v _ => ht.first ha.big he' C (q v) i (Height.field x y w) (Height.offset x y w))
  obtain ⟨c,_,hu⟩ := Circuit.undo (α:=α) (i:=i) n ha.big ht.target
  have hr := ha.big.pos.trans_le (Theta.Width.root_mem ha.big ht.target).1
  have hp : ‖c * pay a t x y w‖ ≤ ‖c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (weight_le (by positivity) _)
  refine ⟨t,ht.target,(h.scale c _ hp).congr (fun v _ => ?_) (fun v _ => (hu C _ x y w).symm)⟩
  rw [hu,pay_zero,mul_one,(nothing _).1,(nothing _).2]

theorem fixed {V : α → Current n} (hv : C.Gives V) :
    Air.Pair (window n a r) (limitCost n) 2
      (fun v => (C.sums a V (p v) 0 0 0:ℂ))
      (fun v => (C.sums a V (q v) x y w:ℂ)) := by
  obtain ⟨t,u,e,ht,he',hk⟩ := Circuit.pick (Mist.stack hl ha hb he hf hg hs hc hw hxy)
  exact Air.Pair.pass (window_pos ha.big hf.pos n) hk
    (fun v _ => hv.converge ht ha.big he' (p v) 0 0 0)
    (fun v _ => hv.converge ht ha.big he' (q v) x y w)

end Mist
end Plaquette
