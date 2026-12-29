module

public import Plaquette.TideBrief
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Assembly of the full-circle response bound from a short insertion clock. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]


open Rose Crystal Canopy
variable {T W S X : Type} {e : T ↪ W} {U : Pair T} {a : S → (T ↪ W)} {n d : ℕ}

open Flow (length)
variable [Fintype T] [Fintype W] [DecidableEq W] [Nonempty κ]
    {a : S → (T ↪ W)} {r : T → T} {j : W → W} {H : α → Sq κ} {P L Y B O Z : ℝ}
    {G : Grid n d × W → Duo κ α} {l : List α}

variable {R : ℕ} {x : Fin R → γ → α} {p : List α} {a : Fin R → (T ↪ W)}
    {K : Sq κ} {D : α → ℝ} {w : γ → ℝ}
    {A : Grid n d × T → Duo κ γ} {v q : List γ} {ρ : γ → γ}
    {i : Fin n} {k : Cycle d} {c : W → ℝ} {β z₀ : ℝ} {z : ℝ → ℂ}

theorem assembly [NeZero R] [DecidableEq T]
    (cuts : ∀ i k, Cut (stage K D) l G j L i k) (hp : ∀ s, UniformBound (stage K D) l G (Rose.tint (patch (a s) U)) P Z)
    (hj : Function.Involutive j) (hu : Flip r U) (hc : ∀ s t, j (a s t) = a s (r t))
    (hd : ∀ s t, s ≠ t → ∀ i k, a s i ≠ a t k)
    (h : BlockPrice U P L Y B O n d) (hL : length d * O ≤ B ∨ Subsingleton (Fin R))
    (hn : 2 ≤ n)
    (hs : Series G D l A w v (fun s => Tide.attach (Grid n d) (a s)) x p)
    (hk : K.IsSymm) (hz : 0 < Z) (hcl : Clock (stage K w) v ρ)
    (h0 : ∀ m, Parity ρ A (layers i d U m false) (-1))
    (h1 : ∀ m, Parity ρ A (layers i d U m true) 1)
    (ht : (l.map D).sum = ((q ++ v).map w).sum) (hq : Off A q)
    {V : Cut (stage K D) l G j L i (k+1)} {W' : Dial V}
    (hc' : Charge V (fun s => patch (a s) U) W' c) (hr : ∀ t : ℝ, 0 < t →
      2 * ((z 0).re / (z 0).re - (z t).re / (z 0).re) ≤ β*Mirror.response β z*t^2)
    (hx : Twisted V W' Z z) (h₀ : 0 ≤ z₀)
    (hm : z₀ + 3*(B*O) ≤ Rose.signal (obs (stage K w) (q ++ v) A Z) U) :
    z₀^2 * R ≤ β * Mirror.response β z * ceilingRate Y B * (O*O) := by
  have hb := brief cuts hp hj hu hc hd h hL hn i
  have hg := hs.sign hk hz hcl (carry a U i d) h0 h1
  rw [← Fintype.card_fin R]
  exact hb.stiffness (cuts i) hz hg hc' hr hx h₀
    (fun s => hm.trans_eq (hs.reading K Z ht hq s U).symm)

end Tide
end Surface
end Plaquette
