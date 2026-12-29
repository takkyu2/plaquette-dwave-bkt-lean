module

public import Plaquette.TagCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Product bounds for the insertion weights of an arbitrary set of distinct labels. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


omit [Fintype ι] in
theorem product_growth (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s : Fock ι) :
    (∏ i ∈ s, p i) + (∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j) ≤ ∏ i ∈ s, (p i + q i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha]
    have he : (∑ i ∈ s, q i * ∏ j ∈ (insert a s).erase i, p j) =
        p a * (∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hh : a ≠ i := ne_of_mem_of_not_mem hi ha |>.symm
      rw [erase_insert_of_ne hh,prod_insert (by simp [ha])]
      ring
    rw [he]
    have h0 : 0 ≤ ∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j :=
      sum_nonneg fun i _ => mul_nonneg (hq i) (prod_nonneg fun j _ => hp j)
    linarith only [mul_le_mul_of_nonneg_left ih (add_nonneg (hp a) (hq a)),mul_nonneg (hq a) h0]

def Envelope (H : Sq κ) (t : ℝ) (p : ι → ℝ) (Y : Table κ ι) :=
  ∀ s, Estimate H t (∏ i ∈ s, p i) (Y s)

variable {H : Sq κ} {p q : ι → ℝ} {t w r : ℝ} {Y : Table κ ι}

theorem Envelope.step (h : Envelope H t p Y) (hp : ∀ i, 0 ≤ p i) (o : ι → ℕ)
    {F : ι → Sq κ} (hf : ∀ i, Estimate H 0 (q i) (F i)) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    Envelope H (r*w+t) (fun i => p i+r*q i) (snapStep ((-w) • H) o F r Y) := by
  intro s
  rw [snap_eq,smul_smul,mul_neg,← heat]
  have he (d : Fock ι) := (Estimate.free H (mul_nonneg hr hw)).times (h d)
  simp only [one_mul] at he
  have hh (i : ι) : Estimate H (r*w+t) (q i * ∏ j ∈ s.erase i, p j)
      (signAt o i s • (F i * (heat H (r*w) * Y (s.erase i)))) := by
    have hu := ((hf i).times (he (s.erase i))).smul (signAt o i s)
    rwa [zero_add,sign_abs,one_mul] at hu
  refine ((he s).plus ((Estimate.many (d := s) (fun i _ => hh i)).smul r)).mono ?_
  rw [abs_of_nonneg hr,Finset.mul_sum]
  simp only [← mul_assoc]
  exact product_growth p (fun i => r*q i) hp (fun i => mul_nonneg hr (hf i).nonneg) s

theorem Envelope.nsteps (h : Envelope H t p Y) (hp : ∀ i, 0 ≤ p i) (o : ι → ℕ)
    {F : ι → Sq κ} (hf : ∀ i, Estimate H 0 (q i) (F i)) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (n : ℕ) :
    Envelope H (n*(r*w)+t) (fun i => p i+n*(r*q i)) ((snapStep ((-w) • H) o F r ^ n) Y) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ']
    have ht := ih.step (fun i => add_nonneg (hp i) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hr (hf i).nonneg))) o hf hw hr
    have he : (fun i => p i + (↑(n+1:ℕ):ℝ)*(r*q i)) =
        (fun i => p i + n*(r*q i) + r*q i) := by
      funext i; push_cast; ring
    rw [he,show (↑(n+1:ℕ):ℝ)*(r*w)+t = r*w+(n*(r*w)+t) by push_cast; ring]
    exact ht

end Surface
end Plaquette
