module

public import Plaquette.DawnHalf
public import Plaquette.DawnMat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Fixed-displacement symmetries in the thermodynamic kernel. -/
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

open SpinWave Height
set_option synthInstance.maxSize 4096
variable {u v : SpinWave.Point} {κ : ℕ → ℝ} {φ : ℕ → ℕ}

open Height.Slate
variable {U W : ℕ → SpinWave.Point}

variable {A : ArrayOf Z} {a b : SpinWave.Point}

def Frames (G : Cell O I B) (V : Z → Fin 4 → O) (β : ℝ) :=
  ∀ i j (l : Elbow.Form), Elbow.Usable l → ∀ᶠ n in atTop, ∀ p q : Elbow.Mark n,
    Elbow.value l G β (V i) (V j) p = Elbow.value l G β (V i) (V j) q

def Match (u v a b : SpinWave.Point) := a-b = u-v ∨ a-b = -(u-v)

def EvenPairs (A : ArrayOf Z) :=
  ∀ i j u v a b, u ≠ v → Match u v a b → A i j u v = A i j a b

theorem Match.ne (h : Match u v a b) (hu : u ≠ v) : a ≠ b := by
  apply sub_ne_zero.mp
  rcases h with h|h
  · rw [h]; exact sub_ne_zero.mpr hu
  rw [h]; exact neg_ne_zero.mpr (sub_ne_zero.mpr hu)

theorem Samples.even (hs : Samples G V β A) (h : Frames G V β) : EvenPairs A := by
  intro i j u v a b huv hd
  obtain ⟨l,hl,h₁,h₂⟩ := Elbow.mark_both huv hd
  refine tendsto_nhds_unique_of_eventuallyEq (hs i j u v huv) (hs i j a b (hd.ne huv)) ?_
  filter_upwards [h i j l hl] with n hn
  obtain ⟨p,hp,hp'⟩ := h₁ n
  obtain ⟨q,hq,hq'⟩ := h₂ n
  simpa only [Elbow.value,hp,hp',hq,hq'] using hn p q

theorem Samples.transpose (hs : Samples G V β A) (hu : u ≠ v) :
    A i j u v = A j i v u := by
  refine tendsto_nhds_unique_of_eventuallyEq (hs i j u v hu) (hs j i v u hu.symm)
    (Eventually.of_forall fun n => ?_)
  exact PairScale.thermal_pair β (H_symm G n) _ _ _

end Alder
end Plaquette
