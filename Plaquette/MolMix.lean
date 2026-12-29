module

public import Plaquette.MolVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The two orientations give three different positive costs in the square completion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

structure Range (t : ℝ) (q : Mix) (w r γ : ℝ) : Prop extends RingPoint t w r γ where
  cap : t ≤ 140

theorem ranges (q : Mix) {b : ℝ} (hb : 1 ≤ b) (hu : b ≤ 2) (hg : |γ| ≤ 201/500) :
    ∃ w r, Range (b*q.J) q w r γ := by
  obtain ⟨w,r,h⟩ := ring_exists (show 38 ≤ b*q.J by nlinarith [q.scale.1]) hg
  exact ⟨w,r,h,by nlinarith [q.scale.2,q.pos]⟩

variable {q : Mix}
theorem Range.lt (h : Range t q w r γ) : r < 1/2 :=
  by nlinarith [h.right,h.left,h.circle,sq_nonneg γ]

def transverseCost (t : ℝ) (q : Mix) := t*(1+q.j)/8
def totalCost (t : ℝ) (q : Mix) := t*(1+q.v)/4
def staggerCost (t : ℝ) (q : Mix) := t*(1-q.w)/4

theorem Range.costs (h : Range t q w r γ) :
    1/10 ≤ transverseCost t q ∧ transverseCost t q ≤ 400 ∧
    1/10 ≤ totalCost t q ∧ totalCost t q ≤ 400 ∧
    1/10 ≤ staggerCost t q ∧ staggerCost t q ≤ 400 := by
  unfold transverseCost totalCost staggerCost
  have a := h.high
  have b := h.cap
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [q.pair.1,a]
  · nlinarith only [q.pair.2,a,b]
  · nlinarith only [q.length.1,a]
  · nlinarith only [q.length.2,a,b]
  · nlinarith only [q.stagger.2,a]
  · nlinarith only [q.stagger.1,a,b]

variable (J)
def tilt (t : ℝ) (q : Mix) (γ : ℝ) :=
  transverseCost t q • (square (liftDiff J) + square (liftDiff J)ᵀ) +
    totalCost t q • square (axSum J γ) + staggerCost t q • square (axDiff J)

def oven (t : ℝ) (q : Mix) (γ : ℝ) := engine J t (t*q.v) γ + pop J •
  ((t*(1-q.j)/8) • (square (liftDiff J) + square (liftDiff J)ᵀ) -
    (t*(q.v-q.w)/4) • square (axDiff J))

theorem oven_sym (t : ℝ) (q : Mix) (γ : ℝ) : (oven J t q γ).IsSymm := by
  have k := (engine_sym J t (t*q.v) γ).eq
  simp only [oven,IsSymm,transpose_add,transpose_smul,transpose_sub,k,square,transpose_mul,
    transpose_transpose]

theorem oven_shift (t : ℝ) (q : Mix) (γ : ℝ) :
    oven J t q γ = pop J • ((t/2) • (modelLength J false + modelLength J true) -
      tilt J t q γ) := by
  have u := transverse J t (t*q.v) γ
  have e : cross (group J false up) (group J true up) (group J false axial)
      (group J true axial) t (t*q.v) γ =
      (t/2) • (modelLength J false + modelLength J true) - extra J t (t*q.v) γ := by
    rw [←u,sub_sub_cancel]
  rw [oven,engine,e]
  simp only [extra,penalty,tilt,transverseCost,totalCost,staggerCost,liftDiff,axSum,axDiff]
  module

def drift (t : ℝ) (q : Mix) (w γ : ℝ) :=
  tilt J t q γ + (1/4:ℝ) • (square (away J false w) + square (away J true w))

theorem roof_diff [Nonempty J] (t : ℝ) (q : Mix) (w γ : ℝ) :
    roof J t w - oven J t q γ = pop J • drift J t q w γ := by
  rw [roof,twin,zone_group,zone_group,oven_shift,drift]
  module

end Twins
end Crown
end Plaquette
