module

public import Plaquette.MolIntraCost
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Close all local charge and trace hypotheses at once for an interval of positive hopping strengths. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Intra
open Duo

def highFee (J : Type) [Fintype J] (β : ℝ) := enginePrice J - β*gap

def ceiling (J : Type) [Fintype J] (δ : ℝ) :=
  enginePrice J + ((Fintype.card (Fock Orb) : ℝ)^Fintype.card (Tag J))/δ

theorem ceiling_pos (J : Type) [Fintype J] (hd : 0 < δ) : 0 < ceiling J δ := by
  unfold ceiling enginePrice pop
  positivity

def cutoff (J : Type) [Fintype J] (δ : ℝ) :=
  min 1 (min (1/(1+2*toll3 J)) (gap/ceiling J δ))

theorem cutoff_pos (J : Type) [Fintype J] (hd : 0 < δ) : 0 < cutoff J δ := by
  have ht := toll3_nn J
  have he := ceiling_pos J hd
  unfold cutoff gap
  positivity

omit [DecidableEq J] [DecidableEq κ] in
theorem tail (hs : Size J κ) (hd : 0 < δ) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hb : 1 ≤ β*g^2) (hu : g ≤ cutoff J δ) :
    Fintype.card κ * Real.exp (highFee J β) ≤ δ := by
  have hv := ceiling_pos J hd
  have hx : g ≤ 1 := hu.trans (min_le_left ..)
  have he : g*ceiling J δ ≤ gap := (le_div_iff₀ hv).mp
    (hu.trans ((min_le_right ..).trans (min_le_right ..)))
  have hy : g^2*ceiling J δ ≤ gap :=
    (mul_le_mul_of_nonneg_right (by nlinarith : g^2 ≤ g) hv.le).trans he
  have hl : ceiling J δ ≤ β*gap := by
    linarith only [mul_le_mul_of_nonneg_left hy hβ,mul_le_mul_of_nonneg_right hb hv.le]
  have hk : (Fintype.card κ : ℝ)/δ ≤ -(highFee J β) := by
    rw [show Fintype.card κ = _ from hs,Nat.cast_pow,highFee]
    unfold ceiling at hl
    linarith
  have ht := hk.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ hd (Real.exp_pos _),one_mul] at ht
  exact ht

omit [DecidableEq J] in
theorem use_cubic (hu : g ≤ cutoff J δ) (hg : 0 ≤ g) : 2*toll3 J*g ≤ 1 := by
  have hh := toll3_nn J
  have he := (le_div_iff₀ (by positivity : 0 < 1+2*toll3 J)).mp
    (hu.trans ((min_le_right ..).trans (min_le_left ..)))
  linarith only [hg,he]

variable [Nonempty J] [Nonempty κ]

theorem issue (hb : Back M) (hs : Size J κ) (hl : Matches l U d)
    (hr : Twins.Range ((β*g^2)*(rates l).J) (rates l) w r γ)
    (hd : 0 < δ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (h₁ : 1 ≤ β*g^2) (h₂ : β*g^2 ≤ 2)
    (hu : g ≤ cutoff J δ) (hf : Fresh f p) :
    Ticket (board hb l).full (Twins.oven J ((β*g^2)*(rates l).J) (rates l) γ)
      r γ (highFee J β) δ (weight M l U d γ g β) p f (insertD p l r M f) :=
  ⟨panel_size hb hs l,hf,insertD_inside hb hl r hf,insertD_norm hl hr.reference _ _ _,
    lower hb hs hl hr.inside hg hβ h₂ (use_cubic hu hg),tail hs hd hg hβ h₁ hu⟩

end Intra

end Cellar
end Mol
end Plaquette
