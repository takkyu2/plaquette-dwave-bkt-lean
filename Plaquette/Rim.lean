module

public import Plaquette.WallHam
public import Plaquette.Screen
public import Plaquette.Pinned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The cut has exactly four orthogonal pairs per cell, square and block. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


open Local

variable {N M : ℕ} {U : Type} [DecidableEq U]
  (σ : U → Fin M → Orb → W)

def distinctSites (σ : U → Fin M → Orb → W) :=
  ∀ x y i j k l, σ x i k = σ y j l → x = y ∧ i = j ∧ k = l

def extendSite (d : ℕ) (x : Row d U) (i : Fin M) (k : Orb) : Row d W :=
  (x.1,σ x.2 i k)

def rim (d : ℕ) (x : Bool × U) : Row d U := (bank d x.1,x.2)

def liftIndex {I J : Type} (p : I → J) (i : Index I M N) : Index J M N := (p i.1,i.2)

def branch (k b x : Bool) := if x then lastSlot b (diagId k b) else firstSlot b (diagId k b)

theorem branches : ∀ k l b c x y, branch k b x = branch l c y → k = l ∧ b = c ∧ x = y := by
  decide

def wireAt (i : Index (Bool × U) M N) (b x : Bool) : Lines W :=
  (i.1.1, σ i.1.2 i.2.1 (branch i.2.2.2.2 b x), i.2.2.2.1)

def wire (g : ℝ) (i : Index (Bool × U) M N) (b : Bool) :=
  strike (Real.sqrt (80*g))⁻¹ (some i.2.2.1) (wireAt σ i b)

theorem wire_signals (h : distinctSites σ) {g : ℝ} (hg : 0 < g) (N : ℕ) :
    Signals (reel N) (wire σ g) (2/(80*g)) := by
  rw [div_eq_mul_inv,← Real.sq_sqrt (show 0 ≤ 80*g by positivity),← inv_pow]
  refine grouped_signals _ (reel_nodup _) (fun i => some i.2.2.1) (wireAt σ)
    (fun i => in_reel _) ?_
  rintro ⟨⟨a,t⟩,i,u,q,k⟩ ⟨⟨a',t'⟩,j,v,q',l⟩ b c x y he ht
  obtain rfl := Option.some.inj he
  simp only [wireAt,Prod.mk.injEq] at ht
  obtain ⟨rfl,hv,rfl⟩ := ht
  obtain ⟨rfl,rfl,hk⟩ := h _ _ _ _ _ _ hv
  obtain ⟨rfl,rfl,rfl⟩ := branches _ _ _ _ _ _ hk
  exact ⟨rfl,rfl,rfl⟩

omit [DecidableEq U] in
theorem wire_coupled (a : Layers d W P E) (s : Signs W) (z β : ℝ)
    {g : ℝ} (hg : 0 < g) (i : Index (Bool × U) M N) :
    Coupled (wall a s g z (width β)) (wire σ g i)
      (code (extendSite σ d) (liftIndex (rim d) i)) := by
  intro b u
  rw [wire,strike_insert]
  simp only [code,liftIndex,track,stripe_eq]
  split
  next he =>
    subst u
    simp only [wall,width,inv_smul_smul₀ (by positivity : Real.sqrt (80*g) ≠ 0)]
    rfl
  · rfl


end Surface
end Plaquette
