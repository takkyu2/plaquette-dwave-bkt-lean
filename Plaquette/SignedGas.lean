module

public import Plaquette.VortexGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absolute convergence and sector transformation for a signed summable family of perturbing currents. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic
variable {K : ℝ}

theorem sector_summable (hk : 0 < K) (x y : Site n) (w : Winding) (A : Flow n) :
    Summable fun j : Sector x y w => sectorPrice K A j.val := by
  apply (reindex x y w).summable_iff.mp
  refine (rough_sum hk (realJ (wire x y w)-A)).congr fun k => ?_
  change _ = sectorPrice K A (wire x y w+cycleJ k)
  rw [sectorPrice,realJ_add,cycle_act,rough,add_sub_right_comm]

theorem sector_pos (K : ℝ) (x y : Site n) (w : Winding) (A : Flow n) :
    (∑' j : Sector x y w, ‖sectorPrice K A j.val‖) =
      ‖∑' j : Sector x y w, sectorPrice K A j.val‖ := by
  have he (j : Current n) : sectorPrice K A j = (↑‖sectorPrice K A j‖:ℂ) := by
    rw [sectorPrice,weight_norm,Complex.ofReal_exp,realWeight]
  conv_rhs => arg 1; arg 1; ext j; rw [he]
  rw [← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact tsum_nonneg fun _ => norm_nonneg _

theorem sector_uniform (hk : 0 < K) (n : ℕ) :
    ∃ c : ℝ, ∀ (x y : Site n) (w : Winding) (A : Flow n),
      (∑' j : Sector x y w, ‖sectorPrice K A j.val‖) ≤ c := by
  obtain ⟨c,hc,he⟩ := gaussian_sector n hk
  refine ⟨c*(∑' m : NeutralZ n, envelope K m),fun x y w A => ?_⟩
  rw [sector_pos,he,mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,
    ← tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hs := ((planeGas_sum hk (field x y w) (offset x y w) A).mul_left
    (realWeight K (field x y w))).norm
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (uniform_planeGas hk (realJ (wire x y w)) A) (envelope_sum hk n))

variable {I : Type} {a : I → ℂ}

theorem summable_table {J : Type} (ha : Summable a) {f : I → J → ℂ}
    (hf : ∀ i, Summable (f i)) {c : ℝ} (hc : ∀ i, (∑' t, ‖f i t‖) ≤ c) :
    Summable fun p : I × J => a p.1*f p.1 p.2 := by
  apply summable_norm_iff.mp
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun i => ((hf i).mul_left (a i)).norm,?_⟩
  apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) _
    (ha.norm.mul_right c)
  intro i
  simp_rw [norm_mul]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)

theorem signed_table (hk : 0 < K) (ha : Summable a) (x y : Site n) (w : Winding)
    (A : I → Flow n) : Summable fun p : I × Sector x y w => a p.1*sectorPrice K (A p.1) p.2.val := by
  obtain ⟨c,h⟩ := sector_uniform hk n
  exact summable_table ha (c:=c) (f:=fun i (j : Sector x y w) => sectorPrice K (A i) j.val)
    (fun i => sector_summable hk x y w (A i)) (fun i => h x y w (A i))

theorem paired_table (hk : 0 < K) (ha : Summable a) (J : Flow n)
    (A : I → Flow n) : Summable fun p : I × NeutralZ n =>
      a p.1*(realWeight K (free J) * planeGas K (free J) (lift J) (A p.1) p.2) := by
  apply summable_table ha (f:=fun i m =>
    realWeight K (free J) * planeGas K (free J) (lift J) (A i) m) _
      (c:=∑' m : NeutralZ n, envelope K m)
  · intro i
    exact (((planeGas_sum hk _ _ (A i)).mul_left _).norm).tsum_le_tsum
      (uniform_planeGas hk J (A i)) (envelope_sum hk n)
  exact fun i => (planeGas_sum hk _ _ (A i)).mul_left _


theorem poisson_signed (n : ℕ) (hk : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type} {a : I → ℂ}, Summable a →
      ∀ (x y : Site n) (w : Winding) (A : I → Flow n),
        (∑' p : I × Sector x y w, a p.1*sectorPrice K (A p.1) p.2.val) =
          (c:ℂ) * realWeight K (field x y w) *
          ∑' p : I × NeutralZ n, a p.1 * planeGas K (field x y w) (offset x y w) (A p.1) p.2 := by
  obtain ⟨c,hc,h⟩ := gaussian_sector n hk
  refine ⟨c,hc,fun {I a} ha x y w A => ?_⟩
  have hw : realWeight K (field x y w) ≠ 0 := Complex.exp_ne_zero _
  have hs : Summable (fun p : I × NeutralZ n =>
      a p.1 * planeGas K (field x y w) (offset x y w) (A p.1) p.2) := by
    refine ((paired_table hk ha (realJ (wire x y w)) A).mul_left
      (realWeight K (field x y w))⁻¹).congr fun p => ?_
    change _⁻¹ * (a p.1 * (realWeight K (field x y w) * _)) = _
    rw [mul_left_comm,inv_mul_cancel_left₀ hw]
    rfl
  rw [(signed_table hk ha x y w A).tsum_prod,hs.tsum_prod,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  dsimp only
  rw [tsum_mul_left,tsum_mul_left,h,mul_left_comm]

end Height
end Plaquette
