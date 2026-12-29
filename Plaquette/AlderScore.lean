module

public import Plaquette.AlderFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A box-level criterion in physical observables, with a volume-independent distance threshold. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}


def value (G : Cell O I B) (V : Z → Fin 4 → O) (β K : ℝ) (x y : Site n) (i j : Z) :=
  weight K x y (corr G none β (V i) (V j) x y / emptyW G none β n 0)

def Test (G : Cell O I B) (V : Z → Fin 4 → O) (β α t K : ℝ) (D n : ℕ) :=
  ∀ (X Y : Bool → Site n) (I J : Bool → Z), Coarse.Canopy.distant D X Y →
    |det (fun i j => value G V β K (X i) (Y j) (I i) (J j))| ≤ 41*α^2*t

structure Box (G : Cell O I B) (V : Z → Fin 4 → O)
    (β p M α t E K : ℝ) (D n : ℕ) : Prop where
  lower : 1344000 ≤ K
  higher : K ≤ M
  closed : Horizon.Close p M 1 (5*E) K (0:Site n) 0 (closedRatio G none β n)
  test : Test G V β α t K D n

def Boxes (G : Cell O I B) (V : Z → Fin 4 → O) (β p M α : ℝ) :=
  ∀ t, 0 < t → t ≤ 1/100 →
    ∃ D, ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ (∀ n, 0 ≤ E n) ∧
    ∀ᶠ n : ℕ in atTop, ∃ K, Box G V β p M α t (E n) K D n

end Alder
end Plaquette
