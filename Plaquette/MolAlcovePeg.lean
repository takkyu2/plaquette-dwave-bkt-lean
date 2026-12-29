module

public import Plaquette.MolAlcoveSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! If a two-electron move is prohibitively expensive, the source of that move is depleted. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {l : Levels} {U d β r : ℝ} {j k : ℤ}

variable (v : Orb ↪ ι) (f : Amplify (Fock ι) τ)

theorem peg_proj (l : Levels) (a : Bool) : Projection (peg l a a) where
  symm := by rw [IsSymm,peg,transpose_vecMulVec]
  idem := by simp [peg,vecMulVec_mul_vecMulVec,norm_state]

theorem peg_left (l : Levels) (a b : Bool) : low l * peg l a b = peg l a b := by
  rw [peg,mul_vecMulVec,low_ket]

theorem peg_right (l : Levels) (a b : Bool) : peg l a b * low l = peg l a b :=
  entry_pass l b (Mol.state l a)

def Neutral (v : Orb ↪ ι) (f : Amplify (Fock ι) τ) (l : Levels) (W : Sq τ) :=
  ∀ a b, Commute (ambient v f (low l)*W*ambient v f (low l)) (ambient v f (peg l a b))

theorem poor [Nonempty τ] (h : Matches l U d) {H W : Sq τ} (a b : Bool)
    (hk : Mol.count a - Mol.count b = k)
    (hs : State ((-β) • H) (slice f j))
    (hm : weights f ((-β) • H) (j+k) ≤ Real.exp (-40) * weights f ((-β) • H) j)
    (ht : Crest.Cheap (weights f ((-β) • H)) j) (hb : Mild β r)
    (hw : Bound W r) (hr : 0 ≤ r)
    (hc : ∀ A, Commute (H - ambient v f (base l U d) - W) (ambient v f A))
    (hn : Neutral v f l W) :
    let ω := mean ((-β) • H) (slice f j)
    ω (ambient v f (high l)) ≤ 1/1000 ∧ ω (ambient v f (peg l b b)) ≤ 3/50 := by
  have hh := escape v f h hs ht hb.nn hw hr hc
  obtain ⟨h₁,h₂⟩ := hb.small (positive hs (ambient_high v f l).nonneg) hh
  refine ⟨h₁,minute h₂ ?_⟩
  have hl := f.proj ((install v false).proj (low_proj l))
  have hp := f.proj ((install v false).proj (peg_proj l b))
  have he := pin_shift l a b
  rw [hk] at he
  have hx : (ambient v f (peg l a b))ᵀ * ambient v f (peg l a b) = ambient v f (peg l b b) := by
    rw [← ambient_adj,← map_mul,peg,transpose_vecMulVec,vecMulVec_mul_vecMulVec,norm_state,
      ite_eq_left rfl,one_smul]
    rfl
  have hd : ambient v f (base l U d) * ambient v f (peg l a b) = 0 := by
    rw [← map_mul,← peg_left l a b,← mul_assoc,base_low h,zero_mul,map_zero]
  have hz : ambient v f (peg l b b) * ambient v f (base l U d) = 0 := by
    rw [← map_mul,← peg_right l b b,mul_assoc,low_base h,mul_zero,map_zero]
  have hi := swap_identity (L:=ambient v f (low l)) (A:=ambient v f (peg l a b))
    hl (by rw [← map_mul,peg_left]) (by rw [← map_mul,peg_right]) (hn a b) hx
  rw [high,map_sub,map_one]
  exact swap hs hb.nn (slice_proj _ _) (local_move v f he j) hm hx hp hl (hc _) hd hz hw hr hi

end Alcove
end Mol
end Plaquette
