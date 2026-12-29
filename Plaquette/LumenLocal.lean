module

public import Plaquette.LumenProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Identify the torus width and amplitude using the fixed grand canonical series. -/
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

theorem resolve {G' : Cell P I E} (h : SpinWave.Local (values G v k β) id W)
    (h' : SpinWave.Local (values G' v (fun _ => none) β) id W)
    (hc : 134400000 < c) (hβ : 0 < β)
    (hl : Law (values G' v (fun _ => none) β) (fun n => stiffness G' n none β) β c)
    (hb : Alder.Boxes G' v β p M α) (hf : Alder.Frames G' v β)
    (he : Iris.EqualDiagonal G' v β)
    {p' : ℝ}
    (hs : Lumen.Slice G k Y v β p') (hu : Lumen.Coverage Y v β p' M)
    (hv : Lumen.Tracks Y v β (entries W))
    (hr : ∀ K, Alder.Reads G' β K → Lumen.Reads Y β K) :
    Resolved G v k β := by
  obtain ⟨κ,_,_,h₁,_⟩ := hl
  obtain ⟨L,hL,hd⟩ := h₁ id W strictMono_id h'
  have hh := hc.trans_le hL.1
  have hp : 0 < L := by linarith only [hh]
  have hw : Alder.Samples G' v β (entries W) :=
    fun i j x y hx => h' x y hx (some (i,j))
  have ha := hb.factors hp hβ (hL.2.2.2.2.2 false) hw hf
    (fun i j x y hxy => hd.1 x y hxy (some (i,j)))
  refine ⟨W,h,fun K hK hd' => ?_⟩
  rw [unique_decay hK hp hd' hd]
  exact profile_of hs hu hh hβ (hr L (hL.2.2.2.2.2 false)) hv (isotropic h' he hp hd ha)

theorem resolve_grand (h : SpinWave.Local (values G v (fun _ => none) β) id W)
    (hc : 134400000 < c) (hβ : 0 < β)
    (hl : Law (values G v (fun _ => none) β) (fun n => stiffness G n none β) β c)
    (hb : Alder.Boxes G v β p M α) (hf : Alder.Frames G v β) (he : Iris.EqualDiagonal G v β)
    (hu : Lumen.Coverage (fun _ => G) v β p M) : Resolved G v (fun _ => none) β :=
  resolve h h hc hβ hl hb hf he (Lumen.same G v β p) hu
    (fun i j x y hx => h x y hx (some (i,j))) (fun _ hr => hr)

end Result
end Plaquette
