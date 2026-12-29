module

public import Plaquette.DawnMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A parallelogram relates two arbitrary subsequential limits on the integer plane. -/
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

variable {A : ArrayOf Z} {X Y : ℕ → SpinWave.Point} {a b : ℝ}

theorem Singular.unique (h : Singular K A) (he : EvenPairs A) (hu : far U W) (hx : far X Y)
    (ha : Tendsto (fun k => scaled K (A i j) (U k) (W k)) atTop (𝓝 a))
    (hb : Tendsto (fun k => scaled K (A i j) (X k) (Y k)) atTop (𝓝 b))
    (ha' : 0 < a) (hb' : 0 < b) : a = b := by
  let row (i : Bool) (k : ℕ) := if i then (U k - W k) + (X k - Y k) else 0
  let col (i : Bool) (k : ℕ) := if i then (X k - Y k) else (U k - W k)
  let L (i j : Bool) := if i = j then a else b
  have h₀ (k : ℕ) : Match (U k) (W k) (row false k) (col false k) := Or.inr (by simp [row,col])
  have h₁ (k : ℕ) : Match (X k) (Y k) (row false k) (col true k) := Or.inr (by simp [row,col])
  have h₂ (k : ℕ) : Match (X k) (Y k) (row true k) (col false k) := Or.inl (by simp [row,col])
  have h₃ (k : ℕ) : Match (U k) (W k) (row true k) (col true k) := Or.inl (by simp [row,col])
  have hd (r s : Bool) : far (row r) (col s) := by
    cases r <;> cases s
    · exact hu.move h₀
    · exact hx.move h₁
    · exact hx.move h₂
    exact hu.move h₃
  have hh : det L = 0 := by
    refine h row col (fun _ => i) (fun _ => j) L hd ?_
    intro r s
    cases r <;> cases s
    · exact he.move hu ha h₀
    · exact he.move hx hb h₁
    · exact he.move hx hb h₂
    exact he.move hu ha h₃
  have hl : a*a-b*b = 0 := hh
  have hz : (a-b)*(a+b) = 0 := by linarith only [hl]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

end Alder
end Plaquette
