module

public import Plaquette.TwoClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Exact rearrangement of the normalized source into pairs of microscopic insertions. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror Local
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


variable {N : ℕ}


variable {M : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem interleave (F : X → Y → X → Y → ℝ) :
    (∑ x, ∑ u, ∑ y, ∑ v, F x u y v) = ∑ x, ∑ y, ∑ u, ∑ v, F x u y v :=
  sum_congr rfl fun _ _ => sum_comm

theorem split_product (F : X × Y → X × Y → ℝ) :
    (∑ x, ∑ y, F x y) = ∑ a, ∑ b, ∑ u, ∑ v, F (a,u) (b,v) := by
  simp only [Fintype.sum_prod_type]
  exact interleave _

abbrev Voices (N : ℕ) := Fin N × Bool × Bool

def regroup (p : X × Fin M) (u : Voices N) : Index X M N := (p.1,p.2,u)

theorem by_site (F : Index X M N → ℝ) :
    (∑ i, F i) = ∑ p, ∑ u, F (regroup p u) := by
  simp only [regroup,Fintype.sum_prod_type]

theorem by_both (F : Index X M N → Index X M N → ℝ) :
    (∑ i, ∑ j, F i j) = ∑ p, ∑ r, ∑ u : Fin N, ∑ v : Fin N,
      ∑ q, ∑ k, ∑ t, ∑ l, F (regroup p (u,q,k)) (regroup r (v,t,l)) := by
  rw [by_site]
  simp only [by_site (M := M) (N := N) (X := X)]
  rw [interleave]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  rw [split_product]
  simp only [Fintype.sum_prod_type]

def squareWeight (M : ℕ) (f : X → ℝ) (p : X × Fin M) := f p.1 / M

theorem norm_factors (x y z w : ℝ) (q t : Bool) (M N : ℕ) :
    x*polarity q*(y*polarity t)*w/(z*gain M N^2) =
      x/M * (y/M) * (tint q * tint t * w / z / (N:ℝ)^2) := by
  simp only [tint,gain,div_eq_mul_inv,mul_inv,← inv_pow]
  ring

theorem expanded_readings (H : Op ι) (β : ℝ) (τ : X → Fin M → Orb → ι)
    (N : ℕ) (f : X → ℝ) :
    irForm H β τ N f = ∑ p, ∑ r, squareWeight M f p * squareWeight M f r *
      timeMean N (fun u v => readings H β u v
        (pinpoint (τ p.1 p.2)) (pinpoint (τ r.1 r.2))) := by
  rw [irForm,physical,unscaled,by_both]
  simp only [Finset.sum_div,Finset.mul_sum,timeMean,readings]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun q _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun t _ => sum_congr rfl fun l _ => ?_
  simp only [regroup,weigh,squareWeight]
  exact norm_factors _ _ _ _ q t M N


end Surface
end Plaquette
