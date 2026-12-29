module

public import Plaquette.Strobing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A uniform trace bound for coincident blocks, with up to four external odd factors. -/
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


open scoped Matrix.Norms.L2Operator in
abbrev BoundedTag (A : Sq κ) := ‖A‖ ≤ 2

def scan (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (w r : ℝ) (n : ℕ) :=
  (snapStep ((-w) • H) o F r ^ n) (origin κ ι)

theorem scan_cons (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (w r : ℝ) (n : ℕ) (s : Fock ι) :
    scan H o F w r (n+1) s =
      heat H (r*w) * scan H o F w r n s +
      r • ∑ i ∈ s, signAt o i s • (F i * (heat H (r*w) * scan H o F w r n (s.erase i))) := by
  conv_lhs => rw [scan,pow_succ']
  change snapStep ((-w) • H) o F r (scan H o F w r n) s = _
  rw [snap_eq,smul_smul,mul_neg,heat]

omit [Nonempty κ] in
theorem scan_start (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (w r : ℝ) (s : Fock ι) :
    scan H o F w r 0 s = if s = ∅ then 1 else 0 := by simp [scan,origin]

theorem scan_control (H : Sq κ) {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    (F : Fin 4 → Sq κ) (h : ∀ i, BoundedTag (F i)) (n : ℕ) (s : Fock (Fin 4)) :
    Estimate H (n*(r*w)) (Real.exp (n*(8*r))) (scan H Fin.val F w r n s) := by
  induction n generalizing s with
  | zero =>
    rw [scan_start,Nat.cast_zero,zero_mul,zero_mul,Real.exp_zero]
    split
    · simpa only [heat_zero] using (Estimate.free H (le_rfl : (0:ℝ) ≤ 0))
    · exact (Estimate.zero H 0).mono zero_le_one
  | succ n ih =>
    have he (p : Fock (Fin 4)) := (Estimate.free H (mul_nonneg hr hw)).times (ih p)
    simp only [one_mul] at he
    have ht (i : Fin 4) :
        Estimate H (r*w+n*(r*w)) (2*Real.exp (n*(8*r))) (signAt Fin.val i s •
          (F i * (heat H (r*w) * scan H Fin.val F w r n (s.erase i)))) := by
      have hh := ((Estimate.insert H (h i)).times (he (s.erase i))).smul (signAt Fin.val i s)
      rwa [zero_add,sign_abs,one_mul] at hh
    have hh := (he s).plus ((Estimate.many (d := s) (fun i _ => ht i)).smul r)
    rw [scan_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * (r*w))]
    apply hh.mono
    rw [sum_const,nsmul_eq_mul,abs_of_nonneg hr,add_mul,one_mul,Real.exp_add]
    have hs : (s.card:ℝ) ≤ 4 := by exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin _)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hr)
      (Real.exp_pos (n*(8*r))).le
    linarith only [hm,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (8*r))
      (Real.exp_pos (n*(8*r))).le]

theorem scan_limit (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (w : ℝ) (s : Fock ι) :
    Tendsto (fun n => scan H o F w (dt n) n s) atTop
      (𝓝 (integrate (driving ((-w) • H) o F) (origin κ ι) s)) :=
  (snap_limit ((-w) • H) o F (origin κ ι)).apply_nhds s

theorem four_bound (H : Sq κ) {w : ℝ} (hw : 0 ≤ w)
    (F : Fin 4 → Sq κ) (h : ∀ i, BoundedTag (F i)) (s : Fock (Fin 4)) :
    Estimate H w (Real.exp 8) (integrate (driving ((-w) • H) Fin.val F) (origin κ _) s) := by
  apply Estimate.closed (c := fun _ => Real.exp 8) _ tendsto_const_nhds
    (scan_limit H Fin.val F w s)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hh := scan_control H hw (show 0 ≤ dt n by unfold dt; positivity) F h n s
  rwa [← mul_assoc,mul_comm 8,← mul_assoc (n:ℝ),dt,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),
    one_mul,one_mul] at hh

end Surface
end Plaquette
