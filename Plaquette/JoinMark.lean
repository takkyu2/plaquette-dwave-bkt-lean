module

public import Plaquette.TwinPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Parity strings for left, right and simultaneous tags on a fixed suffix. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


variable (P : Sq κ) (s t : Fock ι) {r : ℝ} {X Y : Fock ι → Sq κ}

theorem putL {i : ι} (hi : i ∈ s) (A B : Sq κ)
    (hx : Grade P (X (s.erase i)) (r * (-1)^(s.erase i).card)) :
    screw P s t (r • ((A * X (s.erase i)) ⊗ₖ (B * Y t))) =
      ((A*P) ⊗ₖ B) * screw P (s.erase i) t (X (s.erase i) ⊗ₖ Y t) := by
  have he := screw_L (s.erase i) t (notMem_erase i s) (edge_grade hx (Y t))
  rw [insert_erase hi] at he
  rw [mul_kronecker_mul,← Matrix.mul_smul,screw_left,he,← Matrix.mul_assoc,
    ← mul_kronecker_mul,mul_one]

theorem putR {j : ι} (hj : j ∈ t) (A B : Sq κ)
    (hx : Grade P (X s) (r * (-1)^s.card)) :
    screw P s t (r • ((A * X s) ⊗ₖ (B * Y (t.erase j)))) =
      ((-1:ℝ)^s.card) • (((A*P) ⊗ₖ B) * screw P s (t.erase j) (X s ⊗ₖ Y (t.erase j))) := by
  have he := screw_R s (t.erase j) (notMem_erase j t) (edge_grade hx (Y (t.erase j)))
  rw [insert_erase hj] at he
  rw [mul_kronecker_mul,← Matrix.mul_smul,screw_left,he,Matrix.mul_smul,← Matrix.mul_assoc,
    ← mul_kronecker_mul,mul_one]

theorem putBoth (hp : P*P = 1) {i j : ι} (hi : i ∈ s) (hj : j ∈ t) (A B : Sq κ) :
    screw P s t ((A * X (s.erase i)) ⊗ₖ (B * Y (t.erase j))) =
      ((-1:ℝ)^(s.erase i).card) • ((A ⊗ₖ B) *
        screw P (s.erase i) (t.erase j) (X (s.erase i) ⊗ₖ Y (t.erase j))) := by
  have he := screw_both (s.erase i) (t.erase j) hp (notMem_erase i s) (notMem_erase j t)
    (X (s.erase i) ⊗ₖ Y (t.erase j))
  rw [insert_erase hj,insert_erase hi] at he
  rw [mul_kronecker_mul,screw_left,he,Matrix.mul_smul]

variable (o : ι → ℕ) (A B : ι → α → Sq κ) (u : α) (M : Sq κ)

theorem allL (hx : ∀ p, Grade P (X p) (r * (-1)^p.card)) :
    screw P s t (r • (Slice.marks o A u X s ⊗ₖ (M * Y t))) =
      ∑ i ∈ s, signAt o i s • (((A i u * P) ⊗ₖ M) *
        screw P (s.erase i) t (X (s.erase i) ⊗ₖ Y t)) := by
  rw [Slice.marks,sum_kron,Finset.smul_sum,screw_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_kronecker,smul_comm r,screw_scale,putL P s t hi _ _ (hx _)]

theorem allR (hx : Grade P (X s) (r * (-1)^s.card)) :
    screw P s t (r • ((M * X s) ⊗ₖ Slice.marks o B u Y t)) =
      ∑ j ∈ t, signAt o j t • (((-1:ℝ)^s.card) • (((M*P) ⊗ₖ B j u) *
        screw P s (t.erase j) (X s ⊗ₖ Y (t.erase j)))) := by
  rw [Slice.marks,kron_sum,Finset.smul_sum,screw_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [kronecker_smul,smul_comm r,screw_scale,putR P s t hj _ _ hx]

theorem allBoth (hp : P*P = 1) :
    screw P s t (Slice.marks o A u X s ⊗ₖ Slice.marks o B u Y t) =
      ∑ i ∈ s, ∑ j ∈ t, signAt o i s • (signAt o j t • (((-1:ℝ)^(s.erase i).card) •
        ((A i u ⊗ₖ B j u) *
          screw P (s.erase i) (t.erase j) (X (s.erase i) ⊗ₖ Y (t.erase j))))) := by
  rw [Slice.marks,Slice.marks,sum_kron,screw_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [kron_sum,screw_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [smul_kronecker,kronecker_smul,screw_scale,screw_scale,putBoth P s t hp hi hj]

end Surface
end Plaquette
