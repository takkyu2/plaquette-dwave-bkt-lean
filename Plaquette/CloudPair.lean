module

public import Plaquette.CloudLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! Matrix elements of the spin marginal with two labelled pins. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

variable {M : I → Spot κ} (h : Distinct M) {μ : Sq κ →ₗ[ℝ] ℝ}

theorem complete (M : Spot κ) : ∑ t, entry M t t = 1 := by
  simp only [entry,ite_true,sum_add_distrib,← map_sum,Matrix.sum_single_one,sum_const,
    card_univ,Fintype.card_bool,← Nat.cast_smul_eq_nsmul ℝ,Corner.P]
  push_cast
  module

include h
omit [Fintype I] [DecidableEq I] in
theorem entries {i j : I} (e : i ≠ j) (a b c d : Bool) :
    Commute (entry (M i) a b) (entry (M j) c d) := by
  rw [← read_entry,← read_entry]
  apply Commute.sum_left
  intro t _
  apply Commute.sum_right
  intro u _
  exact ((commute_tr (mix_path h e _ _ _ _)).mul_right (path_tr h e _ _ _ _)).mul_left
    (((path_tr h (Ne.symm e) _ _ _ _).symm).mul_right (mix_path h e _ _ _ _))

theorem normalized :
    ∑ x, block M x x = 1 := by
  unfold block
  rw [pack_choices (fun i t => entry (M i) t t) (fun _ _ e _ _ => entries h e ..)]
  simp only [complete,pack_one]

omit h in
theorem marginal_one {F : Pin → Spot κ} (d : Distinct F) (l : Law μ) :
    mass (marginal F μ) = 1 := by
  simp only [mass,marginal,← map_sum,normalized d,l.one]

def applied (M : Spot κ) (f : Bool → ℝ) (b : Bool → Bool) :=
  ∑ a, f a • entry M a (b a)

def mark (i j : I) (f g : Bool → ℝ) (k : I) (u : Bool) :=
  (if k=i then f u else 1) * (if k=j then g u else 1)
def target (i j : I) (a b : Bool → Bool) (k : I) (u : Bool) :=
  if k=i then a u else if k=j then b u else u

theorem pair_sum {i j : I} (e : i ≠ j) (f g : Bool → ℝ) (a b : Bool → Bool) :
    ∑ x : I → Bool, (f (x i)*g (x j)) • block M x (fun k => target i j a b k (x k)) =
    applied (M i) f a * applied (M j) g b := by
  let W (k : I) (u : Bool) :=
    mark i j f g k u • entry (M k) u (target i j a b k u)
  have hw : ∀ ⦃k l : I⦄, k ≠ l → ∀ u v, Commute (W k u) (W l v) :=
    fun _ _ ne _ _ => ((entries h ne ..).smul_left _).smul_right _
  have he (x : I → Bool) : pack univ (fun k => W k (x k)) =
      (f (x i) * g (x j)) • block M x (fun k => target i j a b k (x k)) := by
    unfold W block
    rw [pack_scale (fun k => mark i j f g k (x k)) (fun _ _ _ _ ne => entries h ne ..)]
    unfold mark
    rw [prod_mul_distrib]
    simp
  simp_rw [← he]
  rw [pack_choices W hw]
  have sep : Separate univ (fun k => ∑ t, W k t) :=
    fun _ _ _ _ ne => Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => hw ne ..
  rw [sep.left (mem_univ i),(sep.mono (erase_subset i _)).left
    (mem_erase.mpr ⟨Ne.symm e,mem_univ j⟩)]
  have last : pack ((univ.erase i).erase j) (fun k => ∑ t, W k t) = 1 := by
    rw [← pack_one (R := Sq κ) ((univ.erase i).erase j)]
    refine pack_congr fun k hk => ?_
    obtain ⟨n,m⟩ := mem_erase.mp hk
    simpa [W,mark,target,n,(mem_erase.mp m).1] using complete (M k)
  rw [last,mul_one]
  simp [applied,W,mark,target,e,Ne.symm e]

end Stellar
end Plaquette
