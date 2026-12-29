module

public import Plaquette.LumenMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The physical finite-size correction has the very same coefficient as the infinite lattice. -/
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

def BoundsEventually (G : Cell P I E) (v : Copy m → Fin 4 → P)
    (k : ℕ → Option ℕ) (β : ℝ) := ∀ᶠ n in atTop, ∃ L, Bounds (values G v k β) n L

theorem profile_of (h : Lumen.Slice G k Y v β p) (hc : Lumen.Coverage Y v β p M)
    (hK : 134400000 < K) (hβ : 0 < β) (hr : Lumen.Reads Y β K)
    (hs : Lumen.Tracks Y v β (entries W)) (hl : Isotropic W K)
    (hb : BoundsEventually G v k β) : Profile G k β (values G v k β) W K := by
  obtain ⟨A,ha,hmin,hmax⟩ := hl
  obtain ⟨e,hf,he⟩ := h.seam
  have hq := (hc.common (by linarith : 0 < K) hβ hr).2
  refine ⟨A,ha,hmin,hmax,_,_,h.wound hβ,Lumen.network,Lumen.measured hf hq he,?_⟩
  intro x y hxy
  have ht (i j : Copy m) : ∀ᶠ n in atTop,
      0 ≤ corr G (k n) β (v i) (v j) (x n) (y n) := by
    filter_upwards [hb,Lumen.remote_ne hxy] with n hn he
    obtain ⟨L,hL⟩ := hn
    refine le_trans ?_ (hL _ _ he (some (i,j))).1
    positivity
  simp only [Lumen.correct_eq]
  exact uniform_mean fun i j => h.physical hc hK hβ hr ha hs (diagonal_leads hmax) hxy (ht i j)

def Resolved (G : Cell P I E) (v : Copy m → Fin 4 → P) (k : ℕ → Option ℕ) (β : ℝ) :=
  ∃ W, SpinWave.Local (values G v k β) id W ∧
    ∀ K, 0 < K → Decay W K → BoundsEventually G v k β → Profile G k β (values G v k β) W K

end Result
end Plaquette
