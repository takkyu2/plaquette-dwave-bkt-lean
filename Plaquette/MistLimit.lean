module

public import Plaquette.MistTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Holomorphic comparison after removal of all current and inverse cutoffs. -/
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

open Pool Circuit Coat
variable {p q : ℝ → Errors n} {P Q : ℂ → Coat.Part n → Current n → ℂ}
    {π₀ : Picture n} {N i : ℕ}

theorem reach_disk (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m w₀ (Choices.tiny a) (other a) ε)
    (hr : 0 < r) : Sky.window n a r ≤ r := by
  have h₁ := window_safe ha hb.2.1 hr
  have h₂ := mul_le_of_le_one_right (mul_pos hr (zpow_pos ha.big.pos (-50:ℤ))).le
    (pow_le_one₀ (zpow_pos ha.big.pos (-10:ℤ)).le ((ha.big.power (-10)).le_one (by decide)) (n:=m))
  exact h₁.trans (h₂.trans (mul_le_of_le_one_right hr.le ((ha.big.power (-50)).le_one (by decide))))

theorem exact_compare (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m w₀ (Choices.tiny a) (other a) ε) (he : ε ≤ 1/100)
    (hf : Line r a p P) (hg : Line r a q Q) (hs : ∀ t, |t| < r → Symm (p t))
    (hc : ∀ t, |t| < r → Common x y (p t) (q t))
    (hw : shortBand n (levels d m) w) (hxy : x=y ∨ 13440000 ≤ R (x-y)) :
    Air.Pair (Sky.window n a r) (limitCost n) 2
      (fun v => (exactSum a (p v) 0 0 0:ℂ))
      (fun v => (exactSum a (q v) x y w:ℂ)) := by
  have hv := reach_disk ha hb hf.pos
  have hu := window_pos ha.big hf.pos n
  refine Air.Pair.pass (p:=fun N v => (partialSum a N (p v) 0 0 0:ℂ))
    (q:=fun N v => (partialSum a N (q v) x y w:ℂ)) hu ?_
    (fun v h => Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hf.real (h.trans_le hv)).take ha.big 0 0 0))
    (fun v h => Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hg.real (h.trans_le hv)).take ha.big x y w))
  intro N
  refine Air.Pair.pass (p:=fun i v => (setup a N i (p v) 0 0 0:ℂ))
    (q:=fun i v => (setup a N i (q v) x y w:ℂ)) hu ?_
    (fun v h => Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hf.data _ (h.trans_le hv)).take ha.big N 0 0 0))
    (fun v h => Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hg.data _ (h.trans_le hv)).take ha.big N x y w))
  intro i
  exact Mist.fixed (V:=load) (localized n N (Theta.breadth i)) ha hb he
    (hf.path ha.big N i) (hg.path ha.big N i) (path_even hs _ _ _ _)
    (fun t ht => (hc t ht).agrees _ _ _ _) hw hxy (fun _ _ => rfl)

end Mist
end Plaquette
