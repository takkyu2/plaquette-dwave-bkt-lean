module

public import Plaquette.DawnUniform
public import Plaquette.WaveBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Preserve the coefficient when a fixed-density ensemble shares the same local limit. -/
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

def Refined (G : Cell P I E) (v : Copy m → Fin 4 → P) (k : ℕ → Option ℕ) (β : ℝ) :=
  ∃ W, SpinWave.Local (values G v k β) id W ∧
    ∀ K, 0 < K → Decay W K → Isotropic W K

theorem shared_shape {G' : Cell P I E} (h : SpinWave.Local (values G v k β) id W)
    (h' : SpinWave.Local (values G' v (fun _ => none) β) id W)
    (hc : 0 < c) (hβ : 0 < β)
    (hl : Law (values G' v (fun _ => none) β) (fun n => stiffness G' n none β) β c)
    (hb : Alder.Boxes G' v β p M α) (hf : Alder.Frames G' v β)
    (he : Iris.EqualDiagonal G' v β) :
    Refined G v k β := by
  obtain ⟨κ,_,_,h₁,_⟩ := hl
  obtain ⟨L,hL,hd⟩ := h₁ id W strictMono_id h'
  have hp := hc.trans_le hL.1
  have hs : Alder.Samples G' v β (entries W) :=
    fun i j x y hx => h' x y hx (some (i,j))
  have ha := hb.factors hp hβ (hL.2.2.2.2.2 false) hs hf
    (fun i j x y hxy => hd.1 x y hxy (some (i,j)))
  refine ⟨W,h,fun K hK hd' => ?_⟩
  rw [unique_decay hK hp hd' hd]
  exact isotropic h' he hp hd ha

end Result
end Plaquette
