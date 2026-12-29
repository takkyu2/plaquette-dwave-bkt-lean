module

public import Plaquette.AlcoveAcross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! The local Cauchy cost is at most a quarter of the normalized variation in each bond. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo Square
namespace Alcove
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

variable [Nonempty τ] (h : Crystal f l U d β b Y) (hs : State ((-β) • Y) (slice f j))
  (ht : Crest.Cheap (weights f ((-β) • Y)) j)
include h hs ht

theorem touch {e : Bond n} {B : Sq τ} {a c : ℝ} (hB : Across f e B c)
    (ha : 0 ≤ a) (hc : c ≤ a * b) :
    β * |mean ((-β) • Y) (slice f j) B| ≤ a * (1/4) := by
  let K := (-β) • Y
  let R := fun z => ambient (place e.1 z) f (high l)
  let w := fun z => Real.sqrt (mean K (slice f j) (R z))
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image univ w univ_nonempty
  have hi := test hB hs (l:=l) (Real.sqrt_nonneg (mean K (slice f j) (R z))) (fun i => hz i (mem_univ _))
  have hp := positive hs (ambient_high (place e.1 z) f l).nonneg
  obtain ⟨W,hw,hd,_⟩ := h.near e.1 z
  have hβ := h.mild.nn
  have hu := (h.mild.small hp (escape _ _ h.ground hs ht hβ hw h.nn hd)).2
  refine (mul_le_mul_of_nonneg_left hi hβ).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu ha)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) (Real.sqrt_nonneg _)) hβ).trans_eq
      (by ring)

theorem toll {B : Bond n → Sq τ} {t : Bond n → ℝ} {H : Sq τ}
    (hy : Y = H + ∑ e, B e) (ht₀ : ∀ e, 0 ≤ t e)
    (hf : ∀ e, Across f e (B e) (t e * available m q g lam))
    (hb : contact r m q g lam 0 = b) :
    mean ((-β) • Y) (slice f j) ((-β) • Y - (-β) • H) ≤ (∑ e, t e)*(1/4) := by
  let ω := mean ((-β) • Y) (slice f j)
  have he : (-β) • Y - (-β) • H = (-β) • ∑ e, B e := by rw [hy,smul_add,add_sub_cancel_left]
  rw [he,map_smul,map_sum,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun e _ => ?_
  have hu := touch h hs ht (hf e) (ht₀ e)
    (mul_le_mul_of_nonneg_left (((upper_budget _ _ _ _).trans (contact_le _ _ _ _ _ _)).trans_eq hb) (ht₀ e))
  exact (show -β * ω (B e) ≤ β * |ω (B e)| by
    rw [neg_mul,← mul_neg];exact mul_le_mul_of_nonneg_left (neg_le_abs _) h.mild.nn).trans hu

end Alcove
end Plaquette
