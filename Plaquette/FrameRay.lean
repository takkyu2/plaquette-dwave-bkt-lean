module

public import Plaquette.Framed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! At fixed resolution the scalar layer covariances are overlaps on a single history space. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Surface.Phase Filter Topology
namespace Layer

variable (a : Fin n) (b : Cycle d)


abbrev Ambient (a : Fin n) (d M N j : ℕ) := Strip (Crystal.Slice a d × Tile M) N j

variable {j : ℕ}

def Active (M N j : ℕ) (g β : ℝ) (f : Profile n d) (T : Sq (Ambient a d M N j)) :=
  let A := panel a b g β M N
  let D := lineSet a d M N
  Represents (base a b g β M N j) (pulseV A D j) (pulseW A D j)
    (normalized M N (f ∘ cells a b false)) T

variable {a b}
variable {f v p q : Profile n d} {T S : Sq (Ambient a d M N j)}

theorem Active.sub (h : Active a b M N j g β f T) (k : Active a b M N j g β v S) :
    Active a b M N j g β (f-v) (T-S) := by
  have he : (f-v) ∘ cells a b false = f ∘ cells a b false - v ∘ cells a b false := rfl
  unfold Active at *
  dsimp only at *
  rw [he,normalized_sub]
  exact sub_rep h k

theorem Opposed.sub (h : Opposed a b f p) (k : Opposed a b v q) :
    Opposed a b (f-v) (p-q) := by
  change f ∘ _ - v ∘ _ = p ∘ _ - q ∘ _ ∧ f ∘ _ - v ∘ _ = 0 ∧ p ∘ _ - q ∘ _ = 0
  rw [h.1,k.1,h.2.1,h.2.2,k.2.1,k.2.2,sub_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem Active.across (h : Active a b M N j g β f T) (k : Opposed a b f v) :
    cov (frame a b M N g β j) f v = size (T *ᵥ base a b g β M N j) := by
  have ha : (f+v) ∘ cells a b false = f ∘ cells a b false + v ∘ cells a b false := rfl
  have hb : (f-v) ∘ cells a b false = f ∘ cells a b false - v ∘ cells a b false := rfl
  have hc : (f+v) ∘ cells a b true = f ∘ cells a b true + v ∘ cells a b true := rfl
  have hd : (f-v) ∘ cells a b true = f ∘ cells a b true - v ∘ cells a b true := rfl
  rw [cov,frame,frame,ha,hb,hc,hd,k.2.1,k.2.2,← k.1,add_zero,sub_zero,zero_add,
    snapshot,snapshot,normalized_sub,normalized_zero,zero_sub]
  exact across_value h

theorem Active.along (h : Active a b M N j g β f T) (k : Active a b M N j g β v S)
    (hf : f ∘ cells a b true = 0) (hv : v ∘ cells a b true = 0) (hc : Commute T S) :
    cov (frame a b M N g β j) f v = base a b g β M N j ⬝ᵥ ((T*S) *ᵥ base a b g β M N j) := by
  have ha (c) : (f+v) ∘ cells a b c = f ∘ cells a b c + v ∘ cells a b c := rfl
  have hb (c) : (f-v) ∘ cells a b c = f ∘ cells a b c - v ∘ cells a b c := rfl
  simp only [cov,frame,ha,hb,hf,hv,add_zero,sub_zero,snapshot,normalized_add,normalized_sub,
    normalized_zero]
  exact along_value h k hc
end Layer


end Crystal
end Plaquette
