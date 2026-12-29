module

public import Plaquette.LumenSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Canonical projection errors are negligible under the physical winding renormalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

variable {u v κ Q : ℕ → ℝ} {Y : ℕ → Cell O I B} {φ : ℕ → ℕ}

variable {q s : ℕ → ℝ} {a : ℝ} {X W : (n : ℕ) → Site n}

variable {A : ArrayOf Z} {k : ℕ → Option ℕ}

open Brook

theorem log_scale (n : ℕ) : ell n ≤ 100*Brook.scale n := by
  rw [ell,← scale_side n,Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (Brook.scale_pos n)).trans
    (sub_le_self _ zero_le_one)) (by norm_num)

theorem loss_scale (p : ℝ) :
    Tendsto (fun n => Brook.scale n * River.loss p n) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x:=River.price p)).div_atTop scale_infty).congr fun n => ?_
  have hh := Brook.scale_pos n
  rw [River.loss]
  field_simp

theorem loss_fades (p : ℝ) : Fades (River.loss p) := by
  have h := (loss_scale p).const_mul 100
  rw [mul_zero] at h
  refine ⟨(tendsto_const_nhds (x:=River.price p)).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp scale_infty),?_,fun n => (River.loss_pos p n).le⟩
  refine squeeze_zero (fun n => mul_nonneg (ell_nn n) (River.loss_pos p n).le) (fun n => ?_) h
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (log_scale _) (River.loss_pos ..).le

theorem small_product (p : ℝ) :
    Tendsto (fun n => Brook.scale n * River.error p n) atTop (𝓝 0) := by
  simpa only [River.error,mul_assoc,zero_mul] using (loss_scale p).mul_const River.all

theorem modest (hK : 134400000 < K) (hq : Tendsto q atTop (𝓝 (bead K))) :
    ∀ᶠ n in atTop, ∀ x y : Site n, renorm (q n) x y ≤ Brook.scale n := by
  have he := (hq.log (Real.exp_pos _).ne').neg
  rw [bead,Real.log_exp,neg_div,neg_neg] at he
  have hs : 1/(2*K) < 1/(2*134400000) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  filter_upwards [he.eventually (ge_mem_nhds hs)] with n hn x y
  rw [renorm,Brook.scale,Real.rpow_def_of_pos (Flux.side_pos n),Real.exp_le_exp]
  obtain ⟨hr,hu⟩ := toll_charge x y
  exact (mul_le_mul_of_nonneg_right hn hr).trans (by unfold ell at hu; linarith)

end Lumen
end Plaquette
