module

public import Plaquette.JadeSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Return to the complete electronic polynomial before projecting the charge constraints. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

theorem extract (a : ℝ) (F : Errors n) (N : ℕ) (θ : Bond n → ℝ) :
    polynomial F θ N univ =
      ∑ A ∈ univ.powerset, polynomial (Cable.coat a F) θ N A *
        ∏ e ∈ Aᶜ, kernel a N (θ e) := by
  rw [polynomial]
  simp_rw [← Cable.coat_recover a F,reference,Complex.ofReal_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => two_parts ..

theorem normalize (hr : EvenAt F)
    (hn : ∀ t, (rent a)⁻¹ ≤ (kernel a N t).re) (θ : Bond n → ℝ) (A : Part n) :
    polynomial F θ N A * (∏ e ∈ Aᶜ, kernel a N (θ e)) =
      (↑(reduced F θ a N A * ∏ e, (kernel a N (θ e)).re):ℂ) := by
  have ht (e : Bond n) : 0 < (kernel a N (θ e)).re :=
    (inv_pos.mpr (rent_pos a)).trans_le (hn _)
  rw [reduced,← prod_mul_prod_compl A (fun e => (kernel a N (θ e)).re),
    prod_inv_distrib,mul_assoc,inv_mul_cancel_left₀ (prod_pos (fun e _ => ht e)).ne',
    Complex.ofReal_mul,Complex.ofReal_prod,← hr.real]
  exact congrArg (_*·) (prod_congr rfl fun e _ => kernel_real ..)

theorem positive (ha : Big a) (hF : Inputs F) (hb : Seed.Coat.budget a (Cable.coat a F))
    (hr : EvenAt F) :
    ∀ᶠ N in atTop, ∀ θ, ∃ t : ℝ, 0 < t ∧ polynomial F θ N univ = ↑t := by
  filter_upwards [bright ha] with N hn θ
  have hp := gentle ha (Cable.coat_input _ hF) hb (even_coat hr a) hn θ
  refine ⟨_,mul_pos hp.positive (prod_pos (s:=univ) fun e _ =>
    (inv_pos.mpr (rent_pos a)).trans_le (hn (θ e))),?_⟩
  rw [extract a,Polymer.total,sum_mul,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => normalize (even_coat hr _) hn θ _

end Angular
end Plaquette
