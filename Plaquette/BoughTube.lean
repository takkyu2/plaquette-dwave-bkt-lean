module

public import Plaquette.BoughFamily
public import Plaquette.RainStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Obtain the pressure hypotheses from the microscopic symmetries and a holomorphic activity estimate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

open Seed.Coat Coarse.Choices Veil Harmonic
variable {p : ℝ → Errors n}

def Tube (a R : ℝ) (p : ℝ → Errors n) :=
  (∀ t : ℝ, |t| < R → Inputs (p t) ∧ Angular.EvenAt (p t) ∧ Cable.Symmetric (p t)) ∧
  ∃ U, Mist.Line R a (fun t => Cable.coat a (p t)) U

theorem Tube.cost (h : Tube a R p) (ht : |t| < R) : Costed a (p t) := by
  obtain ⟨_,hu⟩ := h.2
  exact ⟨(h.1 _ ht).1,hu.real ht,(h.1 _ ht).2.1⟩

theorem near_zero (n : ℕ) : Horizon.near n (twice 0) := by
  rw [Horizon.near,show twice 0=0 by ext;simp [twice]]
  simp [Harmonic.size]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem Tube.real (h : Tube a R p) (hs : Track.Rain.Stage n a) :
    window n a R ≤ R ∧
    Air.Pair (window n a R) (Mist.limitCost n) 2
      (fun u => (bulk a (p u):ℂ)) (fun u => (bulk a (p u):ℂ)) := by
  obtain ⟨U,hU⟩ := h.2
  obtain ⟨d,k,ε,w₀,h₁,h₂,he,hw⟩ := hs
  exact ⟨Mist.reach_disk h₁ h₂ hU.pos,
    Fog.transfer h₁ h₂ he hU hU (fun t ht => (h.1 t ht).2.2.coat_symm _)
      (fun _ _ => Cable.Agrees.coat_common (fun _ _ _ _ => rfl) _)
      (hw 0 (near_zero _)) (Or.inl rfl)⟩

theorem tube_price (n : ℕ) : Mist.limitCost n ≤ Real.exp (10*(side n:ℝ)^2) := by
  rw [Mist.limitCost,wall,Real.exp_le_exp]
  have hh : 1 ≤ (side n:ℝ) := by exact_mod_cast (show 1 ≤ side n by unfold side;omega)
  linarith [one_le_pow₀ hh (n:=2)]

theorem Tube.sample (h : Tube a R p) (ha : Big a) (hr : 0 < R) (hs : Track.Rain.Stage n a) :
    let g := fun t => pressure a (p t)
    HasDerivAt g (deriv g 0) 0 ∧ Sample (window n a R) 10 (deriv g 0) g := by
  intro g
  obtain ⟨hl,hp⟩ := h.real hs
  obtain ⟨q,hq,he⟩ := pair_sample (window_pos ha hr n) (pow_pos (side_positive _) _)
    (by norm_num : (0:ℝ) < 10)
    (fun _ ht => (h.cost (ht.trans_le hl)).bulk_pos ha) (tube_price n) hp
  rw [show deriv g 0 = q from hq.deriv]
  exact ⟨hq,he⟩

end Bough
end Plaquette
