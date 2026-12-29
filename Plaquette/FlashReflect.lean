module

public import Plaquette.FlashSend
public import Plaquette.TwoSides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Reflection positivity of the short probe and the infrared inequality at arbitrary positive width. -/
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


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

open Crystal.Layer
variable (hd : 0 < d) (he : Even d) (hg : 0 < g) (hp : 0 < δ) (ht : δ ≤ β)
include he hg hp ht

theorem exchange (a : Fin n) (b : Cycle d) (f v : Grid n d → ℝ)
    (h : Exchange a b f v) :
    Q S σ hd g β δ f = Q S σ hd g β δ v := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← normalized,← normalized,form S σ a b hd he hg hp ht,form S σ a b hd he hg hp ht,h.1,h.2]
  exact congrArg (fun z => z / Time.partition ((S.transfer hd).total g) β)
    (reflect_response _ _ _ _ _ _ (board_grade ..) (tone_grade S σ (desk a)))

theorem expense (a : Fin n) (b : Cycle d) {f l r : Grid n d → ℝ} {w : Face a d → ℝ}
    (hw : Panel (cells a b) (Surface.rim d) f l r w) :
    Q S σ hd g β δ f ≤ (Q S σ hd g β δ l + Q S σ hd g β δ r)/2 +
      price S σ g δ * ∑ i, w i ^ 2 := by
  obtain ⟨k,hk,h₁,h₂⟩ := hw.face
  have ha := Surface.Slice.across (a:=wall S a b g β δ) (coeff S σ (l ∘ cells a b false))
    (coeff S σ (r ∘ cells a b true)) (board_grade S g a b _)
    (tone_grade S σ (desk a)) (coeff_shift S σ hk)
    (coupled S σ a b hg hp β) (emit_metric S σ a (radius S g δ) d)
  rw [charges,blank S a b hd he hg hp ht] at ha
  have hh : measured S σ ((S.transfer hd).total g) β δ f ≤
      (measured S σ ((S.transfer hd).total g) β δ l +
        measured S σ ((S.transfer hd).total g) β δ r)/2 +
      (2 * price S σ g δ * ∑ i, w i^2) * Time.partition ((S.transfer hd).total g) β := by
    rw [form S σ a b hd he hg hp ht,form S σ a b hd he hg hp ht,form S σ a b hd he hg hp ht,
      h₁,h₂,coeff_add,coeff_sub,← hw.sameL,← hw.sameR]
    exact ha
  have hc := Fold.cancel (positive ((S.transfer hd).total_sym g) β) hh
  rw [normalized,normalized,normalized] at hc
  linarith only [hc]

theorem reflections : Reflections (Q S σ hd g β δ) := by
  have hk : Regular (Q S σ hd g β δ) :=
    regular_pull (kernel S σ hd g β δ) (π:=id) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨hk,exchange S σ hd he hg hp ht,?_⟩
  intro a b f w h
  have hh := expense S σ hd he hg hp ht a b h.panel
  rw [hk.neg] at hh
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,mul_zero] at hh
  rw [cov]
  linarith only [hh]

theorem infrared : Dominated (Q S σ hd g β δ) (price S σ g δ) := by
  let F (f : Grid n d → ℝ) :=
    Q S σ hd g β δ (lap f) - price S σ g δ * dir f f
  have hc (v : ℝ) : F (fun _ => v) ≤ 0 := by
    have hz : lap (fun _ : Grid n d => v) = 0 := by funext x; simp [lap,dir,bondAt]
    simp [F,hz,Q,Time.formOf,dir,bondAt]
  have hf (f : Grid n d → ℝ) (a : Fin n) (b : Cycle d) :
      F f ≤ (F (duplicate a b f false) + F (duplicate a b f true))/2 := by
    have hh := expense S σ hd he hg hp ht a b (lap_copies a b f)
    unfold F
    rw [dir_average a b f]
    linarith only [hh]
  intro f
  exact sub_nonpos.mp (maximum_principle F hc hf f)

end Flash
end Fold


end Dimer
end Mol
end Plaquette
