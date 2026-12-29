module

public import Plaquette.WallField
public import Plaquette.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A time interval, a square, a charge, and a diagonal index each real source. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


open Plaquette.Lattice Plaquette.Lattice.Time Local
variable {α : Type} [DecidableEq α]


variable {N M : ℕ} {I J : Type}

abbrev Clock (N : ℕ) := Option (Fin N)
def reel (N : ℕ) : List (Clock N) := none :: List.ofFn some

theorem reel_nodup (N : ℕ) : (reel N).Nodup := by
  rw [reel,List.nodup_cons,List.nodup_ofFn]
  exact ⟨by simp,Option.some_injective _⟩

theorem in_reel (j : Fin N) : some j ∈ reel N := by simp [reel]

def width (β : ℝ) : Clock N → ℝ
  | none => β - 80*N
  | some _ => 80

theorem width_pos {β : ℝ} (h : 80*N ≤ β) (u : Clock N) : 0 ≤ width β u := by
  cases u
  · exact sub_nonneg.mpr h
  · exact by norm_num [width]

def thermal (H : Sq κ) (β : ℝ) (u : Clock N) := (-width β u) • H

abbrev Index (I : Type) (M N : ℕ) := I × Fin M × Fin N × Bool × Bool

def weigh (f : I → ℝ) (i : Index I M N) := f i.1 * polarity i.2.2.2.1

def code (σ : I → Fin M → Orb → ι) (i : Index I M N) : Duo (Fock ι) (Clock N) :=
  track (σ i.1 i.2.1) (some i.2.2.1) i.2.2.2.1 i.2.2.2.2

theorem code_odd (σ : I → Fin M → Orb → ι) (i : Index I M N) :
    OddD (Mirror.parity ι) (code σ i) := track_odd _ _ _ _

def swing (p : Bool → I → J) (b : Bool) (i : Index I M N) : Index J M N :=
  (p b i.1,i.2.1,i.2.2.1,xor b i.2.2.2.1,i.2.2.2.2)

theorem weigh_swing (V : J → ℝ) (p : Bool → I → J) (b : Bool) (i : Index I M N) :
    weigh V (swing p b i) = polarity b * weigh (V ∘ p b) i := by
  rcases i with ⟨x,a,j,q,k⟩
  cases b <;> cases q <;> simp [weigh,swing,polarity]

def unscaled (K : α → Op ι) (l : List α) {δ : Type} [Fintype δ] (F : δ → Duo (Fock ι) α)
    (u : δ → ℝ) :=
  ∑ i, ∑ j, u i * u j * quartet K l (F i) (F j)

def physical [Fintype I] (H : Op ι) (β : ℝ) (σ : I → Fin M → Orb → ι)
    (N : ℕ) (f : I → ℝ) :=
  unscaled (thermal H β) (reel N) (code σ) (weigh f)


end Surface
end Plaquette
