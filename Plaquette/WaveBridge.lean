module

public import Plaquette.PlaneStatements
public import Plaquette.WaveLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Convert the resistance bounds on each physical observable to the common power envelope. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m n : ℕ}
  {G : Cell P I E} {v : Copy m → Fin 4 → P} {k : ℕ → Option ℕ} {β c α K t : ℝ}

open Horizon PairLimit

def Normalized (K α : ℝ) (x y : Site n) (s : ℝ) :=
  51/100*α ≤ gain K x y*s ∧ gain K x y*s ≤ 112/100*α

theorem normalized_of {s : ℝ} {x y : Site n}
    (hh : 52/100*α ≤ gain K x y*s ∧ gain K x y*s ≤ 111/100*α) :
    Normalized K α x y s := by
  constructor <;> linarith only [hh.1,hh.2]

theorem readout (hc : 1344000 ≤ c) (hk : c ≤ K) (hK : K ≤ 4000*c)
    (ha : 1/256 < α) (ha' : α ≤ 1/4)
    (hs : ∀ b, |β*stiffness G n (k n) β b - variance K| ≤ 5*t*variance K)
    (hv : ∀ x y : Site n, x ≠ y →
      (∀ i j, Normalized K α x y (corr G (k n) β (v i) (v j) x y)) ∧
      Normalized K α x y (avgCorr G v (k n) β x y)) :
    SpinWave.Fit (values G v k β) (fun n => stiffness G n (k n) β) β c t n K := by
  refine ⟨hk,hK,?_,hs⟩
  have hh : 1000 ≤ K := by linarith
  intro x y hxy a
  obtain ⟨hv,hw⟩ := hv x y hxy
  cases a with
  | none => exact SpinWave.power hh ha ha' hw.1 hw.2
  | some p => exact SpinWave.power hh ha ha' (hv p.1 p.2).1 (hv p.1 p.2).2

theorem thin {s : ℝ} (hk : 0 < K) (ht : 0 < t)
    (hs : |β*s - variance K| ≤ 4*t*variance K) : |β*s - variance K| ≤ 5*t*variance K :=
  hs.trans (mul_le_mul_of_nonneg_right (by linarith) (variance_pos hk).le)

end Result
end Plaquette
