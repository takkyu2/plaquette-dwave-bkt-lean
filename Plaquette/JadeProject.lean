module

public import Plaquette.JadeScreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All inserted pairs are projected with the same positive mean. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

def display (F : Errors n) (N : ℕ) (x y : Site n) (f : Field n) :=
  amplitude x y f * polynomial F (color f) N univ

def portion (F : Errors n) (N : ℕ) (x y : Site n) :=
  ∑ j ∈ box univ (2*N), if openPair x y j then F univ j else 0

theorem show_terms (F : Errors n) (N : ℕ) (x y : Site n) :
    display F N x y = ∑ j ∈ box univ (2*N),
      (↑(F univ j):ℂ) • tone (discrepancy x y j) := by
  funext f
  rw [display,polynomial,mul_sum,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,painted]
  ring

theorem project (F : Errors n) (N : ℕ) :
    ∃ L : Mean (Field n), Helps L ∧
      ∀ x y, L (display F N x y) = (↑(portion F N x y):ℂ) := by
  let S := ((univ ×ˢ univ) ×ˢ box univ (2*N)).image
    (fun p : (Site n × Site n) × Current n => discrepancy p.1.1 p.1.2 p.2)
  obtain ⟨L,hL,h₀,hs⟩ := selector S
  refine ⟨L,hL,fun x y => ?_⟩
  rw [show_terms,map_sum,portion,Complex.ofReal_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_smul,smul_eq_mul]
  split_ifs with h
  · rw [(discrepancy_zero ..).mpr h,h₀,mul_one]
  have he : discrepancy x y j ∈ S :=
    mem_image.mpr ⟨((x,y),j),mem_product.mpr
      ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hj⟩,rfl⟩
  rw [hs _ he (mt (discrepancy_zero ..).mp h),mul_zero,Complex.ofReal_zero]

end Angular
end Plaquette
