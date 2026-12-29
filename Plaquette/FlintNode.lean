module

public import Plaquette.FlintColor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Order links on each subdivided bond and distinguish the two signed circulant shifts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

def rank : Bead r → ℕ
  | none => 0
  | some (_,i) => i.val+1

theorem rank_along (b : Bool) (i : Fin (r+1)) : rank (nodeAlong b i) = i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [nodeAlong,rank]
  simp [nodeAlong,rank]

theorem strict (b : Bool) (i : Fin r) :
    rank (nodeAlong b i.castSucc) < rank (nodeAlong b i.succ) := by
  rw [rank_along,rank_along]
  exact Nat.lt_succ_self _

theorem wire_inj (hm : 2*q+1 < m+1) {z t z' t' : Bead r} {w : ℝ}
    {a b : Channel m q} (h₁ : (wire w z t a).1 = (wire w z' t' b).1)
    (h₂ : (wire w z t a).2.1 = (wire w z' t' b).2.1) : a = b := by
  rcases a with ⟨a,s,i,j⟩
  rcases b with ⟨b,u,k,l⟩
  simp only [wire,Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨_,rfl,rfl⟩
  have he := congrArg Prod.snd h₂.2.1
  have hh : offset m s i = offset m u k := add_left_cancel he
  have ha : (s,i) = (u,k) := offset_inj hm hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
  rfl

theorem fine_inj {a b : Bool} {i j : Fin r}
    (h : nodeAlong a i.succ = nodeAlong b j.succ) : a = b ∧ i = j := by
  simpa [nodeAlong] using h

end Flint
end Plaquette
