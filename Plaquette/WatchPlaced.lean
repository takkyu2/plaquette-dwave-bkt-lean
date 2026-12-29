module

public import Plaquette.WatchBeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The two reflected path probes represent physical boundary planes at each finite subdivision. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Surface.Phase Filter Topology

open Crystal.Layer (plane lhs rhs Opposed cov face_match)
variable (S : Solid n) (a : Fin n) (b : Cycle d)

def once (g β δ : ℝ) (N m j : ℕ) (i : Label (Half a d) N m) :=
  (panel S a b g β δ N m).singleV (circle N m) (ink S.l δ (desk a) i) j
def twice (g β δ : ℝ) (N m j : ℕ) (i k : Label (Half a d) N m) :=
  (panel S a b g β δ N m).doubleV (circle N m) (ink S.l δ (desk a) i) (ink S.l δ (desk a) k) j

def frame (g β δ : ℝ) (N m j : ℕ) (f : Grid n d → ℝ) :=
  Phase.measure (base S a b g β δ N m j) (once S a b g β δ N m j) (twice S a b g β δ N m j)
    (pencil S.l δ (f ∘ cells a b false)) (pencil S.l δ (f ∘ cells a b true))

def Acts (g β δ : ℝ) (N m j : ℕ) (f : Grid n d → ℝ) (T : Sq (Trail a d N m j)) :=
  Represents (base S a b g β δ N m j) (once S a b g β δ N m j) (twice S a b g β δ N m j)
    (pencil S.l δ (f ∘ cells a b false)) T

theorem beam_acts (hg : 0 < g) (hδ : 0 < δ) (β : ℝ) (N m j : ℕ) (c : Bool) :
    Acts S a b g β δ N m j (plane a (lhs b c)) (beam S a d g δ N m j c) := by
  apply represents (pencil_shift S.l δ (face_match a b c))
    (fun i => pairOp (circle N m) j (feed S a g δ i))
  · exact fun i => ((feed_coupled S a b hg hδ β i).single _ j).symm
  · exact fun i k => ((feed_coupled S a b hg hδ β i).first _ j _).symm

theorem pencil_zero (l : Levels) : pencil (N:=N) (m:=m) l δ (0 : I → ℝ) = 0 := by
  funext i; simp [pencil]

variable {a b S} {j : ℕ}
variable {f v : Grid n d → ℝ} {T R : Sq (Trail a d N m j)}

theorem Acts.sub (h : Acts S a b g β δ N m j f T) (k : Acts S a b g β δ N m j v R) :
    Acts S a b g β δ N m j (f-v) (T-R) := by
  have he : (f-v) ∘ cells a b false = f ∘ cells a b false - v ∘ cells a b false := rfl
  unfold Acts at *
  rw [he,pencil_sub]
  exact sub_rep h k

theorem Acts.across (h : Acts S a b g β δ N m j f T) (k : Opposed a b f v) :
    cov (frame S a b g β δ N m j) f v = size (T *ᵥ base S a b g β δ N m j) := by
  have ha (c) : (f+v) ∘ cells a b c = f ∘ cells a b c + v ∘ cells a b c := rfl
  have hb (c) : (f-v) ∘ cells a b c = f ∘ cells a b c - v ∘ cells a b c := rfl
  simp only [cov,frame,ha,hb,k.2.1,k.2.2,← k.1,add_zero,sub_zero,zero_add,
    pencil_sub,pencil_zero]
  rw [zero_sub]
  exact across_value h

theorem Acts.along (h : Acts S a b g β δ N m j f T) (k : Acts S a b g β δ N m j v R)
    (hf : f ∘ cells a b true = 0) (hv : v ∘ cells a b true = 0) (hc : Commute T R) :
    cov (frame S a b g β δ N m j) f v =
      base S a b g β δ N m j ⬝ᵥ ((T*R) *ᵥ base S a b g β δ N m j) := by
  have ha (c) : (f+v) ∘ cells a b c = f ∘ cells a b c + v ∘ cells a b c := rfl
  have hb (c) : (f-v) ∘ cells a b c = f ∘ cells a b c - v ∘ cells a b c := rfl
  simp only [cov,frame,ha,hb,hf,hv,add_zero,sub_zero,pencil_add,pencil_sub,pencil_zero]
  exact along_value h k hc

end Fold


end Dimer
end Mol
end Plaquette
