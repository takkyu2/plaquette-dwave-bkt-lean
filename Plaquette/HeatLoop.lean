module

public import Plaquette.TraceCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Norm control on a cyclic product with two windows and the original partition function. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


def loopTrace (H : Sq κ) (β l r : ℝ) (X Y : Sq κ) :=
  (heat H l * X * heat H r * Y).trace / partition H β

def bracketed (H : Sq κ) (t : ℝ) (X : Sq κ) := heat H t * X * heat H t

variable {H X Y A B : Sq κ} {β l r t s a b c d : ℝ}

theorem shift_loop (H X Y : Sq κ) (β l r t : ℝ) :
    loopTrace H β l r (bracketed H t X) (bracketed H t Y) =
      loopTrace H β (l+2*t) (r+2*t) X Y := by
  rw [loopTrace,loopTrace,bracketed,bracketed,
    show l+2*t = t+l+t by ring,show r+2*t = t+r+t by ring]
  simp only [heat_add,← Matrix.mul_assoc]
  rw [trace_mul_comm _ (heat H t)]
  simp only [← Matrix.mul_assoc]

variable [Nonempty κ]

theorem loop_bound (h : H.IsSymm) (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : l+t+r+s=β)
    (hx : Estimate H t a X) (hy : Estimate H s b Y) :
    |loopTrace H β l r X Y| ≤ a*b := by
  have he := (((Estimate.free H hl).times hx).times (Estimate.free H hr)).times hy
  rw [hb,one_mul,mul_one] at he
  exact he.trace_ratio h

theorem loop_diff (h : H.IsSymm) (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : l+t+r+s=β)
    (hu : Estimate H t a (X-A)) (hv : Estimate H s b (Y-B))
    (ha : Estimate H t c A) (hy : Estimate H s d Y) :
    |loopTrace H β l r X Y - loopTrace H β l r A B| ≤ a*d+c*b := by
  have he : loopTrace H β l r X Y - loopTrace H β l r A B =
      loopTrace H β l r (X-A) Y + loopTrace H β l r A (Y-B) := by
    simp only [loopTrace,mul_sub,sub_mul,trace_sub,sub_div]
    abel
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (loop_bound h hl hr hb hu hy)
    (loop_bound h hl hr hb ha hv))

theorem Estimate.bracket (hx : Estimate H t a X) {u : ℝ} (hu : 0 ≤ u) :
    Estimate H (u+t+u) a (bracketed H u X) := by
  have he := ((Estimate.free H hu).times hx).times (Estimate.free H hu)
  rwa [one_mul,mul_one] at he

theorem pair_bound (h : H.IsSymm) (ht : 0 ≤ t) (hb : t ≤ β)
    (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) : |pair H β t X Y| ≤ a*b :=
  loop_bound h (sub_nonneg.mpr hb) ht (by ring) (Estimate.insert _ hx) (Estimate.insert _ hy)

theorem pair_diff (h : H.IsSymm) (ht : 0 ≤ t) (hb : t ≤ β)
    (hu : ‖X-A‖ ≤ a) (hv : ‖Y-B‖ ≤ b) (ha : ‖A‖ ≤ c) (hy : ‖Y‖ ≤ d) :
    |pair H β t X Y - pair H β t A B| ≤ a*d+c*b :=
  loop_diff h (sub_nonneg.mpr hb) ht (by ring) (Estimate.insert _ hu) (Estimate.insert _ hv)
    (Estimate.insert _ ha) (Estimate.insert _ hy)

omit [Nonempty κ] in
theorem pair_symm (h : H.IsSymm) (hx : Xᵀ = X) (hy : Yᵀ = Y) (β t : ℝ) :
    pair H β t X Y = pair H β t Y X := by
  rw [pair,pair,← trace_transpose]
  simp only [transpose_mul,heat_tr,h.eq,hx,hy,← Matrix.mul_assoc]
  rw [trace_mul_comm _ (heat H (β-t))]
  simp only [← Matrix.mul_assoc]


end Time

end Lattice
end Plaquette
