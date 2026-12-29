module

public import Plaquette.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Coefficient bounds from values on imaginary translates. A finite family of frequencies is cancelled by averaging pairs of translates. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


variable {I X : Type} [AddZeroClass X]

/-- A trigonometric sum controlled on the full imaginary slice. -/
def Capped (χ : I → X → ℂ) (a : I → ℂ) (M : ℝ) : Prop :=
  Summable a ∧ ∀ x, ‖∑' i, χ i x * a i‖ ≤ M

structure Characters (χ : I → X → ℂ) : Prop where
  add : ∀ i x y, χ i (x+y) = χ i x * χ i y
  unit : ∀ i x, ‖χ i x‖ = 1
  start : ∀ i, χ i 0 = 1

variable {χ : I → X → ℂ} {a : I → ℂ} {M : ℝ}

omit [AddZeroClass X] in
theorem summable_twist (h : ∀ i x, ‖χ i x‖ = 1) (ha : Summable a) (x : X) :
    Summable fun i => χ i x * a i := by
  apply Summable.of_norm
  simpa only [norm_mul,h,one_mul] using
    (show Summable fun i => ‖χ i x‖ * ‖a i‖ from by simpa [h] using ha.norm)

theorem half_step (h : Characters χ) (hb : Capped χ a M) (u : X) :
    Capped χ (fun i => (a i + χ i u * a i)/2) M := by
  have hd := summable_twist h.unit hb.1
  refine ⟨(hb.1.add (hd u)).div_const _,fun x => ?_⟩
  have he (i : I) : χ i x * ((a i + χ i u * a i)/2) =
      (χ i x * a i + χ i (x+u) * a i)/2 := by rw [h.add]; ring
  simp only [he]
  rw [tsum_div_const,(hd x).tsum_add (hd (x+u)),norm_div]
  have hh := (norm_add_le ..).trans (add_le_add (hb.2 x) (hb.2 (x+u)))
  norm_num
  linarith

theorem kill_finite (h : Characters χ) (hb : Capped χ a M) (k : I)
    (hk : ∀ x, χ k x = 1) (hs : ∀ i, i ≠ k → ∃ u, χ i u = -1) (s : Finset I) :
    ∃ b, Capped χ b M ∧ b k = a k ∧ (∀ i ∈ s, i ≠ k → b i = 0) ∧ ∀ i, ‖b i‖ ≤ ‖a i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a,hb,rfl,by simp,fun _ => le_rfl⟩
  | @insert i s _ ih =>
    obtain ⟨b,hh,h₁,h₂,h₃⟩ := ih
    by_cases hi : i = k
    · exact ⟨b,hh,h₁,fun j hj hjk => h₂ j ((mem_insert.mp hj).resolve_left
        (fun he => hjk (he.trans hi))) hjk,h₃⟩
    obtain ⟨u,hu⟩ := hs i hi
    refine ⟨_,half_step h hh u,by rw [hk,h₁]; ring,?_,?_⟩
    · intro j hj hjk
      rcases mem_insert.mp hj with rfl | hj
      · rw [hu]; ring
      simp [h₂ j hj hjk]
    intro j
    rw [norm_div]
    have hw := norm_add_le (b j) (χ j u * b j)
    rw [norm_mul,h.unit] at hw
    norm_num
    linarith [h₃ j]

end Harmonic
end Plaquette
