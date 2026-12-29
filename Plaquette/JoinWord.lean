module

public import Plaquette.StageParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Move the parity strings to the end of each partial word. The two exchange signs have different origins. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


variable (P : Sq κ) (s t : Fock ι)

def screw (X : Sq (κ × κ)) := turn s • (X * (P ⊗ₖ (1:Sq κ))^(s.card+t.card))

omit [DecidableEq ι] in
theorem screw_left (X Y : Sq (κ × κ)) :
    screw P s t (X*Y) = X * screw P s t Y := by
  rw [screw,screw,Matrix.mul_assoc,Matrix.mul_smul]

omit [DecidableEq ι] in
theorem screw_add (X Y : Sq (κ × κ)) :
    screw P s t (X+Y) = screw P s t X + screw P s t Y := by
  rw [screw,screw,screw,add_mul,smul_add]

omit [DecidableEq ι] in
theorem screw_sum {γ : Type} (u : Finset γ) (X : γ → Sq (κ × κ)) :
    screw P s t (∑ i ∈ u, X i) = ∑ i ∈ u, screw P s t (X i) := by
  simp only [screw,Finset.sum_mul,Finset.smul_sum]

omit [DecidableEq ι] in
theorem screw_scale (X : Sq (κ × κ)) (r : ℝ) :
    screw P s t (r • X) = r • screw P s t X := by
  rw [screw,screw,Matrix.smul_mul,smul_comm]

variable {P}

theorem edge_grade {X : Sq κ} {r : ℝ} (h : Grade P X r) (Y : Sq κ) :
    Grade (P ⊗ₖ (1:Sq κ)) (X ⊗ₖ Y) r := by
  unfold Grade at *
  rw [← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,h,smul_kronecker]

theorem edge_sq (h : P*P = 1) :
    (P ⊗ₖ (1:Sq κ)) * (P ⊗ₖ (1:Sq κ)) = 1 := by
  rw [← mul_kronecker_mul,h,mul_one,one_kronecker_one]

omit [DecidableEq ι] in
theorem pull_string {Z : Sq (κ × κ)} {r : ℝ}
    (hz : Grade (P ⊗ₖ (1:Sq κ)) Z (r * (-1)^s.card)) :
    (P ⊗ₖ (1:Sq κ)) * screw P s t Z =
      (turn s * (r * (-1)^s.card)) • (Z * (P ⊗ₖ (1:Sq κ))^(s.card+t.card+1)) := by
  rw [screw,Matrix.mul_smul,← Matrix.mul_assoc,hz,Matrix.smul_mul,smul_smul,Matrix.mul_assoc,
    ← pow_succ']

theorem screw_L {Z : Sq (κ × κ)} {r : ℝ} {i : ι} (hi : i ∉ s)
    (hz : Grade (P ⊗ₖ (1:Sq κ)) Z (r * (-1)^s.card)) :
    screw P (insert i s) t (r • Z) = (P ⊗ₖ (1:Sq κ)) * screw P s t Z := by
  rw [screw_scale,screw,turn_insert hi,card_insert_of_notMem hi,Nat.add_right_comm,
    smul_smul,pull_string s t hz]
  congr 1; ring

theorem screw_R {Z : Sq (κ × κ)} {r : ℝ} {j : ι} (hj : j ∉ t)
    (hz : Grade (P ⊗ₖ (1:Sq κ)) Z (r * (-1)^s.card)) :
    screw P s (insert j t) (r • Z) = ((-1:ℝ)^s.card) • ((P ⊗ₖ (1:Sq κ)) * screw P s t Z) := by
  rw [screw_scale,screw,card_insert_of_notMem hj,← Nat.add_assoc,smul_smul,pull_string s t hz,
    smul_smul]
  rw [show (-1:ℝ)^s.card * (turn s * (r * (-1)^s.card)) =
    r * turn s * ((-1)^s.card * (-1)^s.card) by ring,← mul_pow]
  simp

theorem screw_both (h : P*P = 1) {i j : ι} (hi : i ∉ s) (hj : j ∉ t) (Z : Sq (κ × κ)) :
    screw P (insert i s) (insert j t) Z = ((-1:ℝ)^s.card) • screw P s t Z := by
  rw [screw,screw,turn_insert hi,card_insert_of_notMem hi,card_insert_of_notMem hj,
    show s.card+1+(t.card+1)=s.card+t.card+2 by omega,pow_add,pow_two,edge_sq h,mul_one,
    smul_smul]

end Surface
end Plaquette
