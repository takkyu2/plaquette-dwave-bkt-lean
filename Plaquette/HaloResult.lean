module

public import Plaquette.HaloLaw
public import Plaquette.HaloMean
public import Plaquette.HaloExtend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Compactness of the field interval yields a continuous coefficient and uniform convergence. -/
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

theorem envelope (hβ : 0 < β) (hc : 1344000 ≤ c) {l r : ℝ}
    (h : UniformPhase G v β K (Set.Icc l r))
    (hV : Spans G v β (Set.Icc l r))
    (hm : ∀ s ∈ Set.Icc l r, Macroscopic (G s) v (fun _ => none) β c (K s)) :
    Envelope G v β K (Set.Icc l r) := by
  choose! W a hw using fun s hs => one_field hc (hm s hs)
  have hW : AtAll G v β K a W (Set.Icc l r) := hw
  have hh (X Y : ℕ → Point) (hf : Alder.far X Y) (z) :
      ContinuousOn a (Set.Icc l r) ∧
        TendstoUniformlyOn (fun n s => euclid (X n) (Y n) ^ SpinWave.eta (K s) *
          W s z (X n) (Y n)) a atTop (Set.Icc l r) :=
    closed_uniform (fun _ hs _ hu ht => distant hβ h hV hW hs hu ht hf z)
  exact ⟨a,W,(hh _ _ Alder.along_axis none).1,fun s hs =>
    ⟨(hw s hs).positive,(hw s hs).limit⟩,fun X Y hf z => (hh X Y hf z).2⟩

end Result
end Plaquette
