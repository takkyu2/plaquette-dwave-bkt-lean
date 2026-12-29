module

public import Plaquette.LightZero
public import Plaquette.HeatBand
public import Plaquette.WeightedTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Averaged finite clock inequalities in exchange units for each real Fourier test. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

open Matrix Tensor Plaquette.Lattice Plaquette.Lattice.Time Plaquette.Lattice.Time.Band Surface
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {β α : ℝ}

def amount (H : Sq κ) (β α : ℝ) (N : ℕ) (B : Sq κ) :=
  α * (∑ u : Fin (N+1), Band.row H β B u) / (N+1)

theorem mean_le {x : ℝ} {f : Fin (N+1) → ℝ} (h : ∀ i, x ≤ f i) :
    x ≤ (∑ i, f i)/((N:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    using (sum_le_sum (s:=univ) fun i _ => h i)

theorem scale_row {C D Q r v : ℝ} (ha : 0 < α) (hv : 0 < v)
    (he : r = 1/(2*0.62*v*α)) (hr : 4*r*C ≤ r^2*D + Q) :
    (8*0.62)*v*C ≤ D/α + (4*0.62^2)*v^2*(α*Q) := by
  subst r
  field_simp at hr ⊢
  linarith only [hr]

variable [Nonempty κ] {H A B : Sq κ} (h : H.IsSymm) (hr : Fits β N)
  (ha : 0 < α) (ht : Aᵀ = A) (hs : Bᵀ = B)
include h hr ha ht hs

theorem mean_row {v : ℝ} (hv : 0 < v) :
    (8*0.62)*v*fluctuating H β B A ≤
      state H β (double H A) / α + (4*0.62^2)*v^2*amount H β α N B := by
  let r := 1/(2*0.62*v*α)
  have he := mean_le (f:=fun u : Fin (N+1) => Band.row H β B u)
    (fun u => sub_le_iff_le_add'.mpr (row_ineq h hr ht hs u r))
  rw [amount,mul_div_assoc]
  exact scale_row ha hv (r:=r) rfl (sub_le_iff_le_add'.mp he)

omit hr ha in
theorem mixed_center (β : ℝ) :
    Time.pair H β (β/2) B A ≤
      1000000*Time.pair H β (β/2) B B + 0.000001*Time.pair H β (β/2) A A := by
  rw [both_modes h ht hs,both_modes h hs hs,both_modes h ht ht,← mul_div_assoc,
    ← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (positive h _).le
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hK : 0 ≤ Band.K β (level h i) (level h j) (β/2) := by unfold Band.K coeff; positivity
  generalize Band.K β (level h i) (level h j) (β/2) = z at *
  generalize fourier h B i j = x;generalize fourier h A i j = y
  linarith only [mul_nonneg hK (sq_nonneg (1000*x-0.001*y)),
    mul_nonneg hK (sq_nonneg x),mul_nonneg hK (sq_nonneg y)]

theorem mean_center :
    80*N*α * Time.pair H β (β/2) B A ≤
      1000000 * amount H β α N B + 0.000001*(80*N*α)*state H β (A*A) := by
    have hb : 0 ≤ β := by linarith only [hr.wide]
    have hc := mean_le (N:=N) (fun u => center_ineq h hs β u)
    have he := mixed_center h ht hs β
    have ht' := time_upper h (show 0 ≤ β/2 by positivity) (show β/2 ≤ β by linarith only [hb]) ht
    rw [amount,mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hc ha.le,
      mul_le_mul_of_nonneg_left he (show 0 ≤ 80*N*α by positivity),
      mul_le_mul_of_nonneg_left ht' (show 0 ≤ 80*N*α by positivity)]

omit h hr ha ht hs [Nonempty κ] in
theorem mix_two (H : Sq κ) (β t : ℝ) (w : Grid n d → ℝ) (A B : Grid n d → Sq κ) :
    Time.pair H β t (mix w B) (mix w A) = formOf (fun i j => Time.pair H β t (B i) (A j)) w := by
  simp only [mix,Time.pair,formOf,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Light
end Crystal
end Plaquette
