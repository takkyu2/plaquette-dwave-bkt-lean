module

public import Plaquette.HaloPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Electronic amplitude measurements along a cofinal family of boxes and fields. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Halo
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

open Lumen
variable {U W : ℕ → SpinWave.Point} {φ ψ : ℕ → ℕ} {κ θ : ℕ → ℝ} {a s : ℝ}

variable {Y : ℕ → Cell O I B} {A : ℕ → ArrayOf Z}

def Prepared (Y : ℕ → Cell O I B) (V : Z → Fin 4 → O) (β K a : ℝ) :=
  (∃ p M, Coverage Y V β p M) ∧ Lumen.Reads Y β K ∧
    ∃ A, Tracks Y V β A ∧ ∀ i, Leads K (A i i) a

def localRaw (G : Cell O I B) (V : Z → Fin 4 → O) (β K : ℝ)
    (u v : Point) (i j : Z) (n : ℕ) :=
  raw G V none β K (place n u) (place n v) i j

theorem field_square (hf : far U W) (hK : 1344000 ≤ K) (hβ : 0 < β)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Prepared (Y ∘ φ) V β K a) (i j : Z) :
    Tendsto (fun k : ℕ × ℕ => localRaw (Y k.1) V β K (U k.1) (W k.1) i j k.2 ^ 2)
      grid (𝓝 ((Alder.lattice K*a)^2)) := by
  apply grid_path (P:=fun l n => R (place n (U l) - place n (W l)) = radius (U l) (W l))
    (fun l => radius_eq (U l) (W l))
  intro d hd he
  obtain ⟨⟨p,M,hc⟩,hr,A,hs,ha⟩ := h d hd
  exact hc.square hK hβ hr hs ha (X:=fun n => place n (U (d n))) (W:=fun n => place n (W (d n)))
    ((hf.comp hd).congr' (he.mono fun _ h' => h'.symm)) i j

end Halo
end Plaquette
