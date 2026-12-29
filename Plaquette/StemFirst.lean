module

public import Plaquette.StemTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exactly the one-path terms survive the derivative at zero field. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

theorem monomial (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^k*x) (if k = 1 then x else 0) 0 := by
  have hh := ((hasDerivAt_id' (0:ℝ)).pow k).mul_const x
  match k with
  | 0 => simpa using hh
  | 1 => simpa using hh
  | k+2 => simpa using hh

theorem subset_linear {α : Type} (A : Finset α) (f : Finset α → ℝ) :
    ∑ P ∈ A.powerset, (if P.card = 1 then f P else 0) = ∑ p ∈ A, f {p} := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun p _ => {p}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),card_singleton _⟩
  · intro p _ q _ he
    exact singleton_injective he
  intro P hP
  obtain ⟨h,h₁⟩ := mem_filter.mp hP
  obtain ⟨p,rfl⟩ := card_eq_one.mp h₁
  exact ⟨p,singleton_subset_iff.mp (mem_powerset.mp h),rfl⟩

theorem first (G : Group n → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ P ∈ (univ : Group n).powerset, t^P.card * G P)
      (∑ p, G {p}) 0 := by
  rw [← subset_linear]
  exact HasDerivAt.fun_sum (fun _ _ => monomial ..)

theorem bulk_first (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b)
    (hs : Summable (F univ)) (D : ℕ) :
    HasDerivAt (fun t => bulk a (addPaths D F t)) (∑ p, offset F (jump D p)) 0 := by
  have hh := first (fun P => offset F (shift D P))
  simp only [show ∀ p : Mark n, shift D {p} = jump D p by intro p;simp [shift]] at hh
  refine hh.congr_of_eventuallyEq ?_
  have hp := radius_pos (ha.trans (show a ≤ b by linarith [ha.pos])) D
  filter_upwards [Bough.abs_small hp] with t ht
  exact as_poly hs ha ((hf.tube ha hb D).cost ht)

theorem signal_eq (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b)
    (hs : Summable (F univ)) (D : ℕ) :
    signal a D F =
      (∑ p, offset F (jump D p) / bulk a F) / (side n:ℝ)^2 := by
  have hp : bulk a (addPaths D F 0) ≠ 0 := by rw [no_paths];exact ((hf.cost ha hb).bulk_pos ha).ne'
  have hd := ((bulk_first hf ha hb hs D).log hp).div_const ((side n:ℝ)^2)
  simpa only [signal,pressure,no_paths,← sum_div] using hd.deriv

end Stem
end Plaquette
