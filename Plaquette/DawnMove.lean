module

public import Plaquette.DawnOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Moving a subsequential amplitude along its whole translation and inversion orbit. -/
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

variable {A : ArrayOf Z} {a b : SpinWave.Point} {X Y : ℕ → SpinWave.Point} {s : ℝ}

theorem Match.r (h : Match u v a b) : radius a b = radius u v := by
  have hr (x y : SpinWave.Point) :
      radius x y = max (x-y).1.natAbs (x-y).2.natAbs := rfl
  rw [hr,hr u v]
  rcases h with h|h <;> rw [h]
  simp only [Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg]

theorem Match.length (h : Match u v a b) : Slate.length a b = Slate.length u v := by
  simp only [Slate.length,← Int.cast_sub,← Prod.fst_sub,← Prod.snd_sub]
  rcases h with h|h <;> rw [h]
  simp only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_sq]

theorem far.move (h : far U W) (he : ∀ k, Match (U k) (W k) (X k) (Y k)) : far X Y :=
  Tendsto.congr (fun k => (he k).r.symm) h

theorem EvenPairs.move (h : EvenPairs A) (hd : far U W)
    (ht : Tendsto (fun k => scaled K (A i j) (U k) (W k)) atTop (𝓝 s))
    (he : ∀ k, Match (U k) (W k) (X k) (Y k)) :
    Tendsto (fun k => scaled K (A i j) (X k) (Y k)) atTop (𝓝 s) := by
  refine ht.congr' ?_
  filter_upwards [hd.apart] with k hk
  rw [scaled,scaled,scale,scale,(he k).length,h i j _ _ _ _ hk (he k)]

end Alder
end Plaquette
