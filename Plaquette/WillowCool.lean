module

public import Plaquette.WillowTurn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sufficient finite-volume criterion for strict zero-temperature stiffness. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Willow
open Cedar
set_option synthInstance.maxSize 4096

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {A C D X : Sq κ} {T : ι → Sq κ} {r w : ι → ℝ} {e : ℝ}

open Birch
open scoped Matrix.Norms.Operator

theorem smooth (A : Sq κ) (T : ι → Sq κ) (r w : ι → ℝ) :
    Differentiable ℂ (tilted A T r w) := by
  unfold tilted
  simp only [← Complex.coe_smul]
  fun_prop

theorem curved [Nonempty κ] (ha : A.IsSymm) (hp : Paired T r w) (hr : ∀ i, 0 < r i)
    (hg : Generates A T) (ho : Obstruction A T w)
    {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {H : ℝ → CM τ}
    (hH : ∀ t, (H t).IsHermitian) (hz : TraceEq H (tilted A T r w)) : Curved H := by
  have hs := symmetric ha hp
  obtain ⟨C,hc,e,he⟩ := exists_positive hs hg hr
  have hb := top hs hr hg hc he
  have ht := transpose ha hp
  have hd : Regular (tilted A T r w) := fun i j => (jets A T r w i j).ana
  obtain ⟨u,v,h⟩ := branch hd (x:=col C.vec) (e:=e) (by rw [untilted]; exact hb.complex)
  exact h.curved (untilted ..) hb (smooth A T r w) (hermitian ha hp) ht hz hH
    (quadratic hs hr hc he ho hb ht h)

end Willow
end Plaquette
