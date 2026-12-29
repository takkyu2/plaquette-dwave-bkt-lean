module

public import Plaquette.Hit
import Mathlib.Tactic.Linarith

/-! A local lowering estimate after a change of representation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open Tensor
namespace Local

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (v : Orb ↪ ι) (f : Amplify (Fock ι) τ)

def ambient (v : Orb ↪ ι) (f : Amplify (Fock ι) τ) := f.op.comp (Wedge.embed v)

theorem ambient_adj (A : Op Orb) :
    ambient v f Aᵀ = (ambient v f A)ᵀ := by
  rw [ambient,AlgHom.comp_apply,AlgHom.comp_apply,Wedge.trans,f.adj]

theorem ambient_high (l : Levels) : Projection (ambient v f (high l)) :=
  f.proj (Wedge.projection v (high_proj l))

variable [Nonempty τ]

theorem Matches.estimate {l : Levels} {U d : ℝ} (h : Matches l U d)
    {H W : Sq τ} {β r : ℝ} (hh : H.IsSymm) (hβ : 0 ≤ β)
    (hw : Bound W r) (hr : 0 ≤ r)
    (hc : ∀ A, Commute (H - ambient v f (base l U d) - W) (ambient v f A)) :
    β * gap * Gibbs.avg ((-β) • H) (ambient v f (high l)) ≤
      16 * β * r^2 / gap + 1024 * Real.exp (-(β * gap / 2)) := by
  have ha : ∑ i, (ambient v f (drop l i))ᵀ * ambient v f (drop l i) =
      ambient v f (high l) := by
    simp only [← ambient_adj,← map_mul,← map_sum,drop_all]
  have hcount : Fintype.card (Fock Orb) = 256 := by simp [Fock,Orb]
  have he := Gibbs.leakage hh hβ (ambient_high v f l) ha
    (fun i => by rw [← map_mul,h.drop_zero,map_zero])
    (fun i => hc _) (by rw [← map_mul,h.high_base]) hw hr
    (by norm_num [gap] : 0 < gap) (f.compare (Wedge.compare v (high_gap h)))
  rw [hcount] at he
  norm_num only [Nat.cast_ofNat,show (4:ℝ)*256 = 1024 by norm_num] at he
  exact he

end Local
end Plaquette
