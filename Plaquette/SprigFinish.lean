module

public import Plaquette.SprigBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The error from the last scale and the errors of a finite initial sequence. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}


variable {u w : ℕ → ℂ} {a b : ℂ}

theorem finish (he : 0 ≤ ε)
    (hu : ∀ i < m, ‖u i‖ ≤ Real.exp (2*(1/2:ℝ)^i))
    (hw : ∀ i < m, ‖w i‖ ≤ Real.exp (2*(1/2:ℝ)^i))
    (hg : ∀ i < m, ‖u i-w i‖ ≤ ε*(3/4:ℝ)^i)
    (ha : ‖a-1‖ ≤ 20*ε) (hb : ‖b-1‖ ≤ 20*ε) :
    ‖(∏ i ∈ range m, u i)*a - (∏ i ∈ range m, w i)*b‖ ≤ 44*Real.exp 4*ε := by
  have ht := product_gap hu hw hg
  have hq : gapAt ε m ≤ 4*ε := sub_le_self _ (by positivity)
  have hh := ht.trans (mul_le_mul (sum_cap m) hq
    (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans ht) (Real.exp_pos _)) (by positivity))
  rw [show ∀ x y : ℂ, x*a-y*b = (x-y)+(x*(a-1)-y*(b-1)) from by intros;ring]
  refine (norm_add_le ..).trans ?_
  refine (add_le_add hh (norm_sub_le ..)).trans ?_
  rw [norm_mul,norm_mul]
  linarith only [mul_le_mul ((major hu).trans (sum_cap _)) ha (norm_nonneg _) (Real.exp_pos 4).le,
    mul_le_mul ((major hw).trans (sum_cap _)) hb (norm_nonneg _) (Real.exp_pos 4).le]

theorem combine {z : ℂ} {V : Bool → Bool → ℂ} {f : Bool → Bool → ℕ → ℂ}
    (he : 0 ≤ ε) (he' : ε ≤ 1/100) (ht : E ≤ ε)
    (hv : ∀ a b, ‖V a b-1‖ ≤ 2*E) (hz : ‖z-1‖ ≤ 2*E)
    (hs : ∀ a b, ∀ i < m, small i (f a b i))
    (hg : ∀ i < m, ‖Canopy.cycle (fun a b => f a b i)‖ ≤ ε*(3/4:ℝ)^i) :
    ‖Canopy.cycle (fun a b => (∏ i ∈ range m, f a b i)*(V a b/z))‖ ≤ 44*Real.exp 4*ε := by
  have hv' (a b : Bool) : ‖V a b/z-1‖ ≤ 5*ε :=
    (quotient (hv a b) hz (ht.trans he')).trans (by linarith)
  have h (a b c d : Bool) : ‖(V a b/z)*(V c d/z)-1‖ ≤ 20*ε :=
    (near_times (hv' a b) (hv' c d) (by linarith)).trans (by linarith)
  rw [Canopy.cycle,mul_mul_mul_comm,mul_mul_mul_comm (∏ i ∈ range m, f false true i),
    ← prod_mul_distrib,← prod_mul_distrib]
  exact finish he (fun i hi => times_two (hs false false i hi) (hs true true i hi))
    (fun i hi => times_two (hs false true i hi) (hs true false i hi))
    hg (h ..) (h ..)

end Sprig
end Coarse
end Plaquette
