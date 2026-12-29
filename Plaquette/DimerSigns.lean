module

public import Plaquette.DimerMoment
public import Plaquette.Glide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Uniform and staggered tests certify the signs needed to majorize the two spectral coefficients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)

variable [Nonempty κ] [NeZero n] (F : A.net.Transfer) {g β : ℝ}
  (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β)
  (hc : 1 ≤ β*g^2) (s : Commute (F.total g) A.net.tally)
include hg hi hb hc s

theorem signed_cost {v : Grid n d → ℝ} {k : ℝ} (hv : ∀ x, v x * v x = 1)
    (hm : ∀ (a : Fin n) x, v x * v (Crystal.step a x) = k) :
    -(10^(-18:ℤ)*Fintype.card (Grid n d)) ≤
      A.cost0 (F.avg g β) + k*A.cost1 (F.avg g β) := by
  have hp : Isotropic (fun _ : Unit => (1:ℝ)) (fun _ => v) 1 k :=
    ⟨fun x => by simp [sq,hv],fun a x => by simp [hm]⟩
  have hx (x : Grid n d) : |v x| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs,sq,hv,Real.sqrt_one]
  have he := A.isotropic_error F hg hi hb hc s hp (fun _ => hx)
    (fun _ => zero_le_one) (by norm_num)
  simp only [Fintype.sum_unique,one_mul] at he
  linarith only [(abs_le.mp he).2,A.moment_nn F hg hb v]

theorem signs :
    -(10^(-18:ℤ)*Fintype.card (Grid n d)) ≤ A.cost0 (F.avg g β) + A.cost1 (F.avg g β) ∧
    -(10^(-18:ℤ)*Fintype.card (Grid n d)) ≤ A.cost0 (F.avg g β) - A.cost1 (F.avg g β) := by
  constructor
  · simpa only [one_mul] using A.signed_cost F hg hi hb hc s (v:=fun _ => 1) (k:=1)
      (by simp) (by simp)
  · simpa only [neg_one_mul,sub_eq_add_neg] using A.signed_cost F hg hi hb hc s (v:=paint) (k:= -1)
      (fun x => symbol_sq _ _) (fun a x => by rw [sym_tone,mul_neg,paint,symbol_sq])

theorem majorize {T : Type} [Fintype T] {w : T → ℝ} {f : T → Grid n d → ℝ} {h k : ℝ}
    (p : Isotropic w f h k) (hf : ∀ t x, |f t x| ≤ 1)
    (hw : ∀ t, 0 ≤ w t) (hc' : ∑ t, w t ≤ 4)
    (hp : h+k ≤ 1.212) (hm : h-k ≤ 0.450) :
    (∑ t, w t * A.moment F g β (f t)) ≤
      0.831*A.cost0 (F.avg g β) + 0.381*A.cost1 (F.avg g β) +
        10^(-16:ℤ)*Fintype.card (Grid n d) := by
  have he := (abs_le.mp (A.isotropic_error F hg hi hb hc s p hf hw hc')).2
  obtain ⟨ha,hd⟩ := A.signs F hg hi hb hc s
  have nh : 0 ≤ h := by rw [← p.self 0]; exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hv : 0 ≤ 10^(-18:ℤ)*(Fintype.card (Grid n d):ℝ) := by positivity
  rw [show (10:ℝ)^(-16:ℤ) = 100 * 10^(-18:ℤ) by norm_num]
  rw [mul_assoc (100:ℝ)]
  generalize (10:ℝ)^(-18:ℤ)*(Fintype.card (Grid n d):ℝ) = ε at he ha hd hv ⊢
  linarith only [he,hv,mul_nonneg nh hv,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hm)]


end ArrayData

end Dimer
end Mol
end Plaquette
