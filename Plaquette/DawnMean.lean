module

public import Plaquette.DawnSpec
public import Plaquette.DawnFactor
public import Plaquette.ElbowSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The leading term of the average is the square of the mean endpoint factor. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
def coefficient {m : ℕ} (b : Copy m → ℝ) (a : Option (Copy m × Copy m)) :=
  a.elim (((∑ i, b i)/(Fintype.card (Copy m):ℝ))^2) (fun p => b p.1 * b p.2)
end SpinWave

namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open SpinWave
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  {G : Cell P I E} {v : Copy m → Fin 4 → P} {k : ℕ → Option ℕ} {β c K α p M : ℝ}
  {W : Kernel (Option (Copy m × Copy m))} {b : Copy m → ℝ}

def entries (W : Kernel (Option (Copy m × Copy m))) : Alder.ArrayOf (Copy m) :=
  fun i j => W (some (i,j))

theorem canonical_average (h : SpinWave.Local (values G v k β) id W)
    {x y : Point} (hx : x ≠ y) :
    W none x y = (Fintype.card (Copy m):ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, entries W i j x y := by
  have hu := on_average (Y:=fun x y i j => entries W i j x y)
    (G:=G) (k:=k) (v:=v) (β:=β) (fun x y he i j => h x y he (some (i,j)))
  exact tendsto_nhds_unique (h _ _ hx none) (hu _ _ hx none)

theorem average_leads (h : SpinWave.Local (values G v k β) id W)
    (ht : ∀ i j, Alder.Leads K (entries W i j) (b i * b j)) (a) :
    Alder.Leads K (W a) (SpinWave.coefficient b a) := by
  cases a with
  | some p => exact ht p.1 p.2
  | none =>
    intro x y hd
    have hv := (tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ
      (fun j _ => ht i j _ _ hd))).const_mul ((Fintype.card (Copy m):ℝ)⁻¹ ^ 2)
    have he : SpinWave.coefficient b none =
        (Fintype.card (Copy m):ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, b i * b j := by
      rw [SpinWave.coefficient,Option.elim_none]
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      ring
    rw [he]
    refine hv.congr' ?_
    filter_upwards [hd.apart] with n hn
    simp only [Alder.scaled,canonical_average h hn,← Finset.mul_sum]
    ring

end Result
end Plaquette
