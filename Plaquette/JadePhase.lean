module

public import Plaquette.JadeKernel
public import Plaquette.CablePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Characters of the full, uncut electronic current, including odd windings. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

def modulation (θ : Bond n → ℝ) (j : Current n) := ∏ e, ray (θ e) (j e)
def polynomial (F : Errors n) (θ : Bond n → ℝ) (N : ℕ) (A : Part n) :=
  ∑ j ∈ box A (2*N), modulation θ j * (F A j:ℂ)
def EvenAt (F : Errors n) := ∀ A j, F A (-j) = F A j

@[simp] theorem ray_zero (s : ℝ) : ray s 0 = 1 := by simp [ray]
theorem ray_add (s : ℝ) (m k : ℤ) : ray s (m+k) = ray s m * ray s k := by
  simp only [ray,Int.cast_add,add_mul,Complex.ofReal_add,Complex.exp_add]
theorem ray_minus (s : ℝ) (m : ℤ) : ray s (-m) = conj (ray s m) := by
  rw [ray,ray,← Complex.exp_conj]
  simp

theorem mod_norm (θ : Bond n → ℝ) (j : Current n) : ‖modulation θ j‖ = 1 := by
  simp [modulation,norm_prod,ray_norm]
theorem mod_add (θ : Bond n → ℝ) (j k : Current n) :
    modulation θ (j+k) = modulation θ j * modulation θ k := by
  simp [modulation,ray_add,prod_mul_distrib]
theorem mod_neg (θ : Bond n → ℝ) (j : Current n) : modulation θ (-j) = conj (modulation θ j) := by
  simp [modulation,ray_minus]

theorem base_neg (a : ℝ) (j : ℤ) : pairBase a (-j) = pairBase a j := by
  by_cases h : Even j
  · obtain ⟨u,rfl⟩ := h
    rw [neg_add,base_even,base_even]
    simp [base,Theta.bell]
  simp [pairBase,h]

theorem even_coat (h : EvenAt F) (a : ℝ) : EvenAt (Cable.coat a F) := by
  intro A j
  have hc (B : Part n) : cut B (-j) = -cut B j := by funext e; by_cases he : e ∈ B <;> simp [cut,he]
  simp only [Cable.coat,hc,h _ _,Pi.neg_apply,base_neg]

theorem fixed_conj {z : ℂ} (h : z = conj z) : z = (↑z.re:ℂ) := by
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)

theorem kernel_real (a : ℝ) (N : ℕ) (t : ℝ) :
    kernel a N t = (↑(kernel a N t).re:ℂ) := by
  have hh : kernel a N t = conj (kernel a N t) := by
    rw [kernel,map_sum]
    symm
    refine sum_bij' (fun i _ => -i) (fun i _ => -i) (fun _ => Theta.neg_band.mpr)
      (fun _ => Theta.neg_band.mpr) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
    intro i _
    rw [ray_minus,base_neg,map_mul,Complex.conj_ofReal]
  exact fixed_conj hh

end Angular
end Plaquette
