module

public import Plaquette.CableFix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reduction of the starting activity estimates to (E2) before any chains are combined. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads Harmonic Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Part n} {u v : Current n}

variable {I : Type} [Fintype I] [DecidableEq I] {x₀ y₀ : Site n}

def control (a ε : ℝ) (I : Type) [Fintype I] [DecidableEq I] (F : Errors n) :=
  ∀ u : Current n, ∃ f : Finset (Bond n × I) → ℂ,
    (∀ D, f (strip I D) = slice F u D) ∧
    ∀ S, ‖fine (fun e => ↑(Circle.segment (Fintype.card I * (2*a^2)) (u e))) f S‖ ≤
      ∏ p ∈ S, toll ε (u p.1)

theorem coat_price (ha : Big a) (hab : a ≤ b) (hc : ChainFits b (Fintype.card I))
    (hf : control a (tolerance b I) I F) (A : Part n) (u : Current n) :
    |coat a F A u| ≤ ∏ e ∈ A, 3*toll (reserve b) (u e) := by
  have hh : Big b := ha.trans hab
  have hp := reserve_pos hh
  obtain ⟨f,hf₁,hf₂⟩ := hf u
  let G (e : Bond n) := (↑(Circle.segment (Fintype.card I * (2*a^2)) (u e)):ℂ)
  let M (e : Bond n) := (↑(pairBase a (u e)):ℂ)
  rw [← Real.norm_eq_abs,← Complex.norm_real,coat_eq,← funext hf₁]
  refine cost (G:=G) (B:=M) (w:=fun e => toll (reserve b) (u e))
    (fun e => ?_) (fun _ => toll_nn hp.le _) (fun _ => toll_le hp.le (min_le_left ..) _)
    (fun e => ?_) (fun S _ => ?_)
  · unfold G
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact Circle.segment_bound (by positivity) _
  · unfold G M
    rw [← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hc _ ha hab _
  simpa only [G,toll,tolerance,mul_assoc] using hf₂ S

theorem coat_budget (ha : Big a) (hab : a ≤ b) (hc : ChainFits b (Fintype.card I))
    (hf : control a (tolerance b I) I F) : Seed.Coat.budget a (coat a F) :=
  budget ha (reserve_pos (show Big b from ha.trans hab)).le (reserve_fit ha hab)
    (coat_price ha hab hc hf)

theorem coat_fair (ha : Big a) (hab : a ≤ b) (hc : ChainFits b (Fintype.card I))
    (hf : control a (tolerance b I) I F) (hg : control a (tolerance b I) I H)
    (hf' : Inputs F) (hg' : Inputs H) (hs : Symmetric F) (h : Agrees x₀ y₀ F H) :
    Fair a x₀ y₀ (coat a F) (coat a H) :=
  ⟨coat_input a hf',coat_budget ha hab hc hf,hs.coat_symm a,coat_input a hg',
    coat_budget ha hab hc hg,h.coat_common a⟩

theorem draws (a : ℝ) (F : Errors n) {L : ℝ} {f : Current n → ℝ}
    (h : ∀ j, Source x₀ y₀ j → f j = L * F univ j) :
    Odd.Draw a L x₀ y₀ (coat a F) f := by
  intro j hj
  rw [coat_recover,h _ hj]

end Cable
end Plaquette
