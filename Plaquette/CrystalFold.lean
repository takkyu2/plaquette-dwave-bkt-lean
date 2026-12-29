module

public import Plaquette.FoldLemma
public import Plaquette.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quadratic reflection inequality with the same microscopic Hamiltonian on both sides. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


abbrev Half (a : Fin n) (d : ℕ) := Mirror.Row d (Crystal.Slice a d)

variable (a : Fin n) (b : Cycle d)

def cells (s : Bool) (x : Half a d) :=
  cell a (if s then Crystal.back b x.1 else ahead b x.1) x.2

def seats (a : Fin n) (M : ℕ) (t : Crystal.Slice a d) (i : Fin M) (k : Orb) := (t,i,k)

def positions (n d M : ℕ) (x : Grid n d) (i : Fin M) (k : Orb) := (x,i,k)

theorem divide_cells : Divides (cells a b) := by
  intro f
  rw [split_grid a b,Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

theorem seats_inj : distinctSites (seats (d := d) a M) := by
  intro t v i j k l h
  simpa only [seats,Prod.mk.injEq] using h

theorem positions_mounted (M : ℕ) :
    Mount (layout a (Tile M) b) (alternate d (stripe a (Tile M)))
      (cells a b) (extendSite (seats a M) d) (positions n d M) := by
  refine ⟨divide_cells a b,?_,?_⟩
  · intro s x i k; cases s <;> rfl
  · intro x i
    refine ⟨_,(alternate d (stripe a (Tile M))).sq
      (extendSite (seats a M) d x i 0),fun _ => rfl⟩

variable (hd : 0 < d) (hn : M + 2*n ≤ 70)

def panelAt (z g β : ℝ) (M N : ℕ) :=
  wall (spread (squares M tuned g) g a (ahead b)) (stripe a (Tile M)) g z
    (width (N := N) β)

theorem rate_network (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β)
    (u : Clock N) :
    Surface.thermal ((network hd hn).ham g) β u =
      (port (layout a (Tile M) b) (alternate d (stripe a (Tile M)))).push
        ((panelAt a b (displacement n d M) g β M N).rate u) := by
  rw [network_ham]
  apply wall_push _ _ _ he (spread_ne (squares M tuned g) g a (distinct tuned g) _) hg.le _
    _ _ (width_pos hβ)
  rw [← at_zero (squares M tuned g) g a b,fold_H]

def responseQ (g β : ℝ) (N : ℕ) :=
  irForm ((network hd hn).ham g) β (positions n d M) N

theorem response_reflect (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β)
    (f v : Grid n d → ℝ) (h₁ : f ∘ cells a b false = v ∘ cells a b true)
    (h₂ : f ∘ cells a b true = v ∘ cells a b false) :
    responseQ hd hn g β N f = responseQ hd hn g β N v :=
  (positions_mounted a b M).turn (rate_network a b hd hn he hg hβ)
    (wall_graded _ _ _ _ _) f v h₁ h₂

theorem response_fold (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β)
    (hM : 0 < M) (hN : 0 < N)
    {f l v : Grid n d → ℝ} {w : Bool × Crystal.Slice a d → ℝ}
    (hf : Panel (cells a b) (Surface.rim d) f l v w) :
    responseQ hd hn g β N f ≤
      (responseQ hd hn g β N l + responseQ hd hn g β N v)/2 + chi M N g * (∑ j, w j ^ 2) :=
  (positions_mounted a b M).fold (rate_network a b hd hn he hg hβ)
    (wall_graded _ _ _ _ _) hf (wire_signals _ (seats_inj _) hg N)
    (wire_coupled _ _ _ _ _ hg) hM hN hg ((network hd hn).ham_sym g)


end Crystal
end Plaquette
