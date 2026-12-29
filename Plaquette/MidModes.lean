module

public import Plaquette.OffCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spectral identities for finite-volume Gibbs measurements, with the clock diagonal removed. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time

open Surface
namespace Band
variable {N : ℕ} {β x y z d : ℝ}


theorem two_way {ι : Type} [Fintype ι] (f g : ι → ι → ℝ)
    (h : ∀ i j, f i j + f j i = g i j + g j i) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j := by
  have he := sum_congr (s₁ := univ) rfl fun i _ => sum_congr (s₁ := univ) rfl fun j _ => h i j
  simp only [sum_add_distrib] at he
  rw [sum_comm (f := fun i j => f j i),sum_comm (f := fun i j => g j i)] at he
  linarith only [he]

variable {H A B : Sq κ} (h : H.IsSymm)

theorem both_modes (ha : Aᵀ = A) (hb : Bᵀ = B) (β t : ℝ) :
    pair H β t B A =
    (∑ i, ∑ j, K β (level h i) (level h j) t * fourier h B i j * fourier h A i j) /
      partition H β := by
  rw [pair_modes h]
  congr 1
  apply two_way
  intro i j
  rw [K,K,mode_sym h ha i j,mode_sym h hb i j]
  unfold coeff; ring

theorem sum_rule (ha : Aᵀ = A) (β : ℝ) :
    state H β (double H A) =
    (∑ i, ∑ j, energyK β (level h i) (level h j) * fourier h A i j ^ 2) / partition H β := by
  rw [state_modes h]
  simp only [energy_mode h ha,Finset.mul_sum]
  congr 1
  apply two_way
  intro i j
  rw [energyK,energyK,mode_sym h ha i j]
  ring

def fluctuating (H : Sq κ) (β : ℝ) (B A : Sq κ) :=
  pair H β 4176 B A - pair H β (β/2) B A

def row (H : Sq κ) (β : ℝ) (B : Sq κ) (u : Fin (N+1)) :=
  80 * ∑ v, skip (fun t => pair H β t B B) u v

theorem fluct_modes (ha : Aᵀ = A) (hb : Bᵀ = B) (β : ℝ) :
    fluctuating H β B A =
    (∑ i, ∑ j, changeK β (level h i) (level h j) * fourier h B i j * fourier h A i j) /
      partition H β := by
  rw [fluctuating,both_modes h ha hb,both_modes h ha hb]
  simp only [changeK,sub_mul,sum_sub_distrib,sub_div]

theorem row_modes (hb : Bᵀ = B) (β : ℝ) (u : Fin (N+1)) :
    row H β B u =
    (∑ i, ∑ j, loadK β (level h i) (level h j) u * fourier h B i j ^ 2) /
      partition H β := by
  have he (v : Fin (N+1)) :
      skip (fun t => pair H β t B B) u v =
      (∑ i, ∑ j, skip (K β (level h i) (level h j)) u v * fourier h B i j ^ 2) /
        partition H β := by
    by_cases hh : u = v
    · simp [skip,hh]
    · simp only [skip,ite_eq_right hh,both_modes h hb hb,sq,mul_assoc]
  rw [row]
  simp only [he,loadK,← Finset.sum_div,← mul_div_assoc,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  exact congrArg (· / partition H β) (sum_congr rfl fun i _ => sum_comm)

end Band


end Time

end Lattice
end Plaquette
