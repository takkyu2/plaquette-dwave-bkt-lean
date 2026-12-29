module

public import Plaquette.CompassSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! An extensive five-cell inequality with each physical edge counted once. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

variable {V D : Type} [Fintype V] [Fintype D] [Nonempty D]

namespace Compass
variable (G : Compass V D) (M : V → Tile κ) (μ : Sq κ →ₗ[ℝ] ℝ)

def readings : Charges ℝ :=
  ⟨∑ x, aVal μ (M x), ∑ x, zVal μ (M x),
   G.nearby (fun x y => bVal μ (M x) (M y) false),
   G.nearby (fun x y => qVal μ (M x) (M y) false),
   G.nearby (fun x y => bVal μ (M x) (M y) true),
   G.nearby (fun x y => qVal μ (M x) (M y) true),
   ∑ x, aVal μ (M x), ∑ x, zVal μ (M x), Fintype.card V⟩

def combine (f : D → V → Charges ℝ) : Charges ℝ :=
  ⟨mean fun a x => (f a x).a,mean fun a x => (f a x).z,
    mean fun a x => (f a x).b,mean fun a x => (f a x).q,
    mean fun a x => (f a x).t,mean fun a x => (f a x).p,
    mean fun a x => (f a x).k,mean fun a x => (f a x).h,
    mean fun a x => (f a x).f⟩

omit [Nonempty D] in
theorem combine_balance (j v w l : ℝ) (f : D → V → Charges ℝ) :
    balance j v w l (combine f) = mean (fun a x => balance j v w l (f a x)) := by
  simp only [balance,energy,first,second,combine,mean,sum_add_distrib,sum_sub_distrib,
    ← sum_div,← mul_sum]
  ring

def localData (a : D) (x : V) := stats (marginal (sample G M a x) μ)

variable {M μ} (h : Distinct (flatMap M)) (q : Law μ)
include h q

omit [Fintype V] [Fintype D] [Nonempty D] in
theorem data_eq (a : D) (x : V) :
    G.localData M μ a x =
      ⟨aVal μ (M x),zVal μ (M x),
       G.around (fun x y => bVal μ (M x) (M y) false) a x,
       G.around (fun x y => qVal μ (M x) (M y) false) a x,
       G.around (fun x y => bVal μ (M x) (M y) true) a x,
       G.around (fun x y => qVal μ (M x) (M y) true) a x,
       G.around (fun _ y => aVal μ (M y)) a x,
       G.around (fun _ y => zVal μ (M y)) a x,1⟩ := by
  have d := separated_sample h G a x
  have hb (t : Bool) : across (marginal (sample G M a x) μ) t =
      fun i => bVal μ (M x) (M (visit G.T G.r a x i)) t :=
    funext fun i => read_across d i t
  have hv (t : Bool) : vertical (marginal (sample G M a x) μ) t =
      fun i => qVal μ (M x) (M (visit G.T G.r a x i)) t :=
    funext fun i => read_vertical d i t
  simp only [localData,stats,read_band d q,read_square d q,hb,hv,marginal_one d q]
  rfl

theorem total_eq : combine (G.localData M μ) = G.readings M μ := by
  simp only [combine,data_eq G h q,mean_const,mean_around G _ (mirrored_b h μ _),
    mean_around G _ (mirrored_q h μ _),mean_neighbours,sum_const,nsmul_eq_mul,
    card_univ,mul_one,readings]

theorem budget {j v w l : ℝ}
    (hj : 0.004 ≤ j ∧ j ≤ 0.051) (hv : 1.10 ≤ v ∧ v ≤ 1.25)
    (hw : 0.01 ≤ w ∧ w ≤ 0.11) (hl : 0.62 ≤ l ∧ l ≤ 0.625) :
    0 ≤ balance j v w l (G.readings M μ) := by
  rw [← total_eq G h q,combine_balance,mean]
  exact div_nonneg (sum_nonneg fun a _ => sum_nonneg fun x _ =>
    five_cells (marginal_ok (separated_sample h G a x) q) hj hv hw hl) (by positivity)

end Compass

end Stellar
end Plaquette
