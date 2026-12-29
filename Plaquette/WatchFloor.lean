module

public import Plaquette.WatchStatic
public import Plaquette.PlaneCov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Nonnegative separated blocks and a small uniform lower error for the quadratic form. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


variable (w : Window N m δ β)
include w


variable [Nonempty κ] (A : ArrayData κ n d) (F : A.net.Transfer)

theorem clock_floor (hg : 0 < g) (hi : g ≤ 1/10^1000) (hb : 0 < β)
    {v : Grid n d → ℝ} (hv : Time.mass v ≤ 2) :
    -((β*g^2)⁻¹) ≤ formOf (Light.full (A.readings (F.total g) β δ m N)) v := by
  have hn := w.npos
  have he (i j : Fin N) :
      (if i = j then -4*(4*(m:ℝ))^6 else 0) ≤ formOf (A.readings (F.total g) β δ m N i j) v := by
    split
    · have ht := combine_uniform (A := A.readings (F.total g) β δ m N i j) (B := 0)
        (fun x y => by simpa using watch_bound w.inside A F g i j x y) v
      rw [show formOf (0 : Grid n d → Grid n d → ℝ) v = 0 by simp [formOf],sub_zero,abs_le] at ht
      linarith only [ht.1,mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by unfold Time.mass; positivity) hv 2) (by positivity : 0 ≤ (4*(m:ℝ))^6)]
    next hh =>
      rw [← A.read_form (F.total_sym g) β w.mesh i j hh]
      exact time_lower ((F.total_sym g).smul _) (mix_tr v (A.exposure_sym F g m δ)) _ _
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j
  simp only [sum_ite_eq,ite_true,mem_univ,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at ht
  have hp : formOf (Light.full (A.readings (F.total g) β δ m N)) v =
      (∑ i : Fin N, ∑ j : Fin N, formOf (A.readings (F.total g) β δ m N i j) v) / (N:ℝ)^2 := by
    simp only [formOf,Light.full,timeMean,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
    rw [two_sums]
  rw [hp,le_div_iff₀ (by positivity)]
  refine le_trans ?_ ht
  field_simp
  linarith only [w.contact hg hi,hn]

open Crystal.Layer

theorem reflected (S : Solid n) (hd : 0 < d) (he : Even d) (hg : 0 < g) :
    Reflections (Q S hd g β δ N m) := by
  have hk : Regular (Q S hd g β δ N m) :=
    regular_pull _ (π:=id) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨hk,?_,?_⟩
  · intro a b f v h
    simp only [Q,← measure_eq S hd,reflect S a b hd he hg w.mesh w.le f v h.1 h.2]
  intro a b f v h
  have hp := cost S a b hd he hg w.mesh w.le w.many h.panel
  rw [hk.neg] at hp
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,mul_zero] at hp
  rw [cov]
  linarith only [hp]

end Fold


end Dimer
end Mol
end Plaquette
