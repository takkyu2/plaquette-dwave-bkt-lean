module

public import Plaquette.DawnMean
public import Plaquette.IrisCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Transitivity on the diagonal fixes every entry of the positive rank-one coefficient. -/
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

theorem same_entry (h : SpinWave.Local (values G v (fun _ => none) β) id W)
    (hs : Iris.EqualDiagonal G v β) {x y : Point} (hx : x ≠ y) (i j : Copy m) :
    entries W i i x y = entries W j j x y :=
  tendsto_nhds_unique_of_eventuallyEq (h x y hx (some (i,i))) (h x y hx (some (j,j)))
    (Eventually.of_forall fun n => hs n _ _ i j)

theorem equal_factor (h : SpinWave.Local (values G v (fun _ => none) β) id W)
    (hs : Iris.EqualDiagonal G v β) (hb : ∀ i, 0 < b i)
    (ht : ∀ i j, Alder.Leads K (entries W i j) (b i * b j)) (i j : Copy m) : b i = b j := by
  have he : b i * b i = b j * b j := by
    refine tendsto_nhds_unique_of_eventuallyEq (ht i i _ _ Alder.along_axis)
      (ht j j _ _ Alder.along_axis) ?_
    filter_upwards [Alder.along_axis.apart] with n hn
    rw [Alder.scaled,Alder.scaled,same_entry h hs hn i j]
  have hz : (b i - b j) * (b i + b j) = 0 := by linarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (add_pos (hb i) (hb j)).ne')

theorem common_leader (h : SpinWave.Local (values G v (fun _ => none) β) id W)
    (hs : Iris.EqualDiagonal G v β) (hp : Alder.PositiveFactors K (entries W)) :
    ∃ a : ℝ, 0 < a ∧ ∀ z, Alder.Leads K (W z) a := by
  obtain ⟨b,hb,ht⟩ := hp
  let j : Copy m := (false,0)
  have hc : b = fun _ => b j := funext fun i => equal_factor h hs hb ht i j
  refine ⟨b j * b j,mul_pos (hb j) (hb j),?_⟩
  intro z
  have he := average_leads h ht z
  rw [hc] at he
  cases z with
  | some q => exact he
  | none =>
    have hn : (Fintype.card (Copy m):ℝ) ≠ 0 := by
      have hn' : Nonempty (Copy m) := ⟨j⟩
      exact (Nat.cast_pos.mpr (Fintype.card_pos (α:=Copy m))).ne'
    simpa only [SpinWave.coefficient,Option.elim_none,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_div_cancel_left₀ _ hn,sq] using he

end Result
end Plaquette
