module

public import Plaquette.WireRow
public import Plaquette.BandCost
public import Plaquette.RecallBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! The absolute off-diagonal row sum of the physical double commutator on the square lattice. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

open Time.Band
namespace Sheet


def mixD (g β : ℝ) (x y : Grid n d) :=
  distribution n d 64 g β (lie (localTest hd hn g y) (lie (generator n d 64 g) (localTest hd hn g x)))

theorem mixD_swap (g β : ℝ) (x y : Grid n d) :
    mixD hd hn g β x y = mixD hd hn g β y x :=
  mixed_ward _ _ _ _

theorem scaleD (g β : ℝ) (x y : Grid n d) :
    4096 * mixD hd hn g β x y =
      (network hd hn).avg g β
        (lie ((network hd hn).probe (inside64 y) g)
          (lie ((network hd hn).ham g) ((network hd hn).probe (inside64 x) g))) := by
  have hid (B : Sq (bulk n d)) (r : ℝ) : lie (r • (1:Sq (bulk n d))) B = 0 :=
    lie_eq_zero ((Commute.one_left _).smul_left _)
  rw [mixD,localTest,localTest,network_ham,lie_both,hid,add_zero,generator,
    lie_scale,lie_smul,lie_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,actual]
  ring

def offD (g β : ℝ) (x y : Grid n d) :=
  if x = y then 0 else |mixD hd hn g β x y|

theorem abs_fee (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x y : Grid n d) :
    4096 * offD hd hn g β x y ≤ 4*g^2 +
      g^2 * ∑ e, wire (network hd hn) ((network hd hn).avg g β) x y e := by
  let G := network hd hn
  by_cases h : x = y
  · simp only [offD,wire,ite_eq_left h,sum_const_zero,mul_zero,add_zero]
    positivity
  have he := G.mixed_virial (G.law g β) hg.le hi (G.cold hg.le hb hc)
    (inside64_card x).le (inside64_card y).le
  rw [← scaleD] at he
  simp only [offD,wire,ite_eq_right h]
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 4096),← abs_mul]
  have hu := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (fun e =>
    G.avg g β (G.coCost (inside64 x) (inside64 y) e)) univ) (sq_nonneg g)
  rw [← abs_of_nonneg (sq_nonneg g),← abs_mul,abs_of_nonneg (sq_nonneg g)] at hu
  have hs (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
  exact (hs _ _).trans (add_le_add he hu)

open Layer

theorem grid_contacts (x : Grid 2 d) : (contacts x).card ≤ 125 := by
  have hh (s : Finset (Grid 2 d)) : (grow s).card ≤ s.card * 5 := by
    refine card_image_le.trans ?_
    simp [Direction]
  have ha := hh {x}
  rw [card_singleton] at ha
  unfold contacts
  have hb := hh (grow {x})
  have hc := hh (grow (grow {x}))
  omega

variable (h₂ : 64+2*2 ≤ 70)

theorem off_total (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x : Grid 2 d) :
    ∑ y, offD hd h₂ g β x y ≤ 3.69*g^2 := by
  let G := network hd h₂
  let F := fun y => ∑ e, wire G (G.avg g β) x y e
  have hp (y : Grid 2 d) : 0 ≤ F y :=
    sum_nonneg fun i _ => by unfold wire; split <;> simp
  have hw : (∑ y ∈ contacts x, F y) ≤ 7296*2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hp y).trans
    (wire_sum G (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (G.law g β) x)
  have hc' : ((contacts x).card:ℝ) ≤ 125 := by exact_mod_cast grid_contacts x
  have hh := sum_le_sum (s := contacts x) fun y _ => abs_fee hd h₂ hg hi hb hc x y
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at hh
  rw [← sum_subset (subset_univ (contacts x)) (fun y _ hy => by
    unfold offD mixD; rw [distant hd h₂ g hy,map_zero,abs_zero,ite_self])]
  unfold F G at hw
  linarith only [hh,mul_le_mul_of_nonneg_right hc' (sq_nonneg g),
    mul_le_mul_of_nonneg_left hw (sq_nonneg g),sq_nonneg g]

end Sheet

end Crystal
end Plaquette
