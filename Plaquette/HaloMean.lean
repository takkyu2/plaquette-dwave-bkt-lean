module

public import Plaquette.HaloMeasured
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The same continuously varying amplitude governs individual and averaged pairs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open SpinWave
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
    {G : ℝ → Cell P I E} {v : Copy m → Fin 4 → P} {β c : ℝ} {K a : ℝ → ℝ} {S : Set ℝ}
    {W : ℝ → Kernel (Option (Copy m × Copy m))} {s : ℝ} {u : ℕ → ℝ}
    {X Y : ℕ → Point} {i j : Copy m}

theorem distant_mean (hβ : 0 < β) (h : UniformPhase G v β K S) (hc : Spans G v β S)
    (hw : AtAll G v β K a W S) (hs : s ∈ S)
    (hu : ∀ n, u n ∈ S) (ht : Tendsto u atTop (𝓝 s)) (hf : Alder.far X Y)
    (z : Option (Copy m × Copy m)) :
    Tendsto (fun d => Alder.scale (K (u d)) (X d) (Y d) * W (u d) z (X d) (Y d))
      atTop (𝓝 (a s)) := by
  have hc' := distant_pair hβ h hc hw hs hu ht hf
  cases z with
  | some p => exact hc' p.1 p.2
  | none =>
    have hv := (tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ
      (fun j _ => hc' i j))).const_mul ((Fintype.card (Copy m):ℝ)⁻¹ ^ 2)
    have hp : 0 < (Fintype.card (Copy m):ℝ) := by rw [card_copy];positivity
    have he : (Fintype.card (Copy m):ℝ)⁻¹ ^ 2 * ∑ _i : Copy m, ∑ _j : Copy m, a s = a s := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      field_simp
    rw [he] at hv
    refine hv.congr' ?_
    filter_upwards [hf.apart] with n hn
    simp only [canonical_average (hw _ (hu n)).limit hn,← Finset.mul_sum]
    ring

theorem distant (hβ : 0 < β) (h : UniformPhase G v β K S) (hc : Spans G v β S)
    (hw : AtAll G v β K a W S) (hs : s ∈ S)
    (hu : ∀ n, u n ∈ S) (ht : Tendsto u atTop (𝓝 s)) (hf : Alder.far X Y)
    (z : Option (Copy m × Copy m)) :
    Tendsto (fun d => euclid (X d) (Y d) ^ SpinWave.eta (K (u d)) * W (u d) z (X d) (Y d))
      atTop (𝓝 (a s)) := by
  refine (distant_mean hβ h hc hw hs hu ht hf z).congr' ?_
  filter_upwards [hf.apart] with d hd
  rw [Alder.scale_eq hd]
  rfl

end Result
end Plaquette
