module

public import Plaquette.LumenPhysics
public import Plaquette.DawnLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! An arbitrary copy label or a normalized pair average has the same torus coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open SpinWave
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  {G : Cell P I E} {v : Copy m → Fin 4 → P} {k : ℕ → Option ℕ} {β c K α p M : ℝ}
  {W : Kernel (Option (Copy m × Copy m))} {b : Copy m → ℝ}

variable {Y : ℕ → Cell P I E} {a : ℝ} {X T : (n : ℕ) → Site n}

theorem uniform_mean {r : ℕ → ℝ}
    (h : ∀ i j, Tendsto (fun n => r n * corr G (k n) β (v i) (v j) (X n) (T n)) atTop (𝓝 a)) :
    TendstoUniformly (fun n i => r n * values G v k β n i (X n) (T n)) (fun _ => a) atTop := by
  have ht (i) : Tendsto (fun n => r n * values G v k β n i (X n) (T n)) atTop (𝓝 a) := by
    cases i with
    | some p => exact h p.1 p.2
    | none =>
      have hu := (tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ =>
        h i j))).const_mul ((Fintype.card (Copy m):ℝ)⁻¹ ^ 2)
      have hp : 0 < (Fintype.card (Copy m):ℝ) := by rw [card_copy];positivity
      have he : (Fintype.card (Copy m):ℝ)⁻¹ ^ 2 * ∑ _i : Copy m, ∑ _j : Copy m, a = a := by
        simp only [sum_const,card_univ,nsmul_eq_mul]
        field_simp
      rw [he] at hu
      refine hu.congr fun n => ?_
      simp only [values,Option.elim_none,avgCorr_eq,← Finset.mul_sum]
      ring
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  refine eventually_all.mpr fun i => ?_
  filter_upwards [Metric.tendsto_nhds.mp (ht i) ε he] with n hn
  exact (dist_comm ..).trans_lt hn

theorem diagonal_leads
    (h : ∀ x y : ℕ → Point, Tendsto (fun n => radius (x n) (y n)) atTop atTop →
      TendstoUniformly (fun n i => (euclid (x n) (y n))^SpinWave.eta K * W i (x n) (y n))
        (fun _ => a) atTop) (i : Copy m) : Alder.Leads K (entries W i i) a := by
  intro x y hf
  refine ((h x y hf).tendsto_at (some (i,i))).congr' ?_
  filter_upwards [hf.apart] with n hn
  rw [Alder.scaled,Alder.scale_eq hn]
  rfl

end Result
end Plaquette
