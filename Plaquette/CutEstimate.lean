module

public import Plaquette.CutTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Cost of changing the prescribed normal jump at both surfaces. -/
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

variable (S : Solid n) (a : Fin n) (b : Cycle d)
    (hd : 0 < d) (he : Even d) (hg : 0 < g)
    (hm : Optic.Mesh m δ) (ht : 80*N ≤ β/Optic.unit m δ)
include he hg hm ht


theorem reflect (f v : Grid n d → ℝ) (h₁ : f ∘ cells a b false = v ∘ cells a b true)
    (h₂ : f ∘ cells a b true = v ∘ cells a b false) :
    measure S.l ((S.transfer hd).total g) β δ N m f =
      measure S.l ((S.transfer hd).total g) β δ N m v := by
  rw [quarter_eq S a b hd he hg hm ht,quarter_eq S a b hd he hg hm ht,h₁,h₂]
  exact reflect_response _ _ _ _ _ _ (board_grade ..) (ink_odd S.l δ (desk a))

theorem charge (hN : 0 < N) {f l r : Grid n d → ℝ} {w : Face a d → ℝ}
    (hp : Panel (cells a b) (Surface.rim d) f l r w) :
    measure S.l ((S.transfer hd).total g) β δ N m f ≤
      (measure S.l ((S.transfer hd).total g) β δ N m l +
        measure S.l ((S.transfer hd).total g) β δ N m r)/2 +
      (toll S.l m N δ S.ξ S.ζ g * ∑ i, w i ^ 2) * Time.partition ((S.transfer hd).total g) β := by
  obtain ⟨k,hk,h₁,h₂⟩ := hp.face
  have ha := Surface.Slice.across (a:=panel S a b g β δ N m) (pencil S.l δ (l ∘ cells a b false))
    (pencil S.l δ (r ∘ cells a b true)) (board_grade S g a b _)
    (ink_odd S.l δ (desk a)) (pencil_shift S.l δ hk)
    (feed_coupled S a b hg hm.fine β) (feed_metric S a hg hm.fine N m d)
  rw [pencil_cost S.l hN,plain S a b hd he hg hm ht] at ha
  rw [quarter_eq S a b hd he hg hm ht,quarter_eq S a b hd he hg hm ht,
    quarter_eq S a b hd he hg hm ht,h₁,h₂,pencil_add,pencil_sub,← hp.sameL,← hp.sameR]
  exact ha

omit he hg hm ht in
theorem cancel {u v w x z : ℝ} (hz : 0 < z) (h : u ≤ (v+w)/2+x*z) :
    u/z ≤ (v/z+w/z)/2+x := by
  rw [div_le_iff₀ hz,add_mul,div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  exact h

def Q (g β δ : ℝ) (N m : ℕ) :=
  Time.formOf (Light.full ((S.data hd).readings ((S.transfer hd).total g) β δ m N))

theorem cost (hN : 0 < N) {f l r : Grid n d → ℝ} {w : Face a d → ℝ}
    (hp : Panel (cells a b) (Surface.rim d) f l r w) :
    Q S hd g β δ N m f ≤ (Q S hd g β δ N m l + Q S hd g β δ N m r)/2 +
      toll S.l m N δ S.ξ S.ζ g * ∑ i, w i ^ 2 := by
  simp only [Q,← measure_eq S hd]
  exact cancel (positive ((S.transfer hd).total_sym g) β) (charge S a b hd he hg hm ht hN hp)

end Fold


end Dimer
end Mol
end Plaquette
