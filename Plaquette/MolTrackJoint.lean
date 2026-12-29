module

public import Plaquette.MolTrackFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The surviving endpoint flux is exactly the coarse electron source. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

theorem joint_balance (z : Current n) (x : Site n) :
    balance (layout n hr) (spread (Fin (r+1)) z) (joint r x) = (Veil.balance z x:ℝ) := by
  rw [balance_sum,Fintype.sum_prod_type,Fintype.sum_prod_type
    (fun p => dotV (joint r x) (finish p) * (spread (Fin (r+1)) z p:ℝ)),← sum_sub_distrib,
    Veil.balance,Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (f := fun i =>
    dotV (joint r x) (finish (e,i)) * (spread (Fin (r+1)) z (e,i):ℝ))]
  simp [dotV,spread,Veil.ray,eq_comm,sub_mul]

theorem point_cases (v : Point n r) :
    (∃ x, v = joint r x) ∨ ∃ e k, v = middle e k := by
  rcases v with ⟨x,_|⟨a,k⟩⟩
  · exact Or.inl ⟨x,rfl⟩
  exact Or.inr ⟨(x,a),k,rfl⟩

theorem closed_balance (h : Veil.Source 0 0 z) (v : Point n r) :
    balance (layout n hr) (spread (Fin (r+1)) z) v = 0 := by
  rcases point_cases v with ⟨x,rfl⟩ | ⟨e,k,rfl⟩
  · rw [joint_balance,← Veil.net_eq,h,Pi.smul_apply,Veil.source_eq]
    simp [Veil.ray]
  rw [balance_middle];simp [spread]

theorem pair_balance (hne : x ≠ y) (h : Veil.Source x y z) (v : Point n r) :
    balance (layout n hr) (spread (Fin (r+1)) z) v =
      2*(pairCharge (joint r x) (joint r y) v:ℝ) := by
  rcases point_cases v with ⟨o,rfl⟩ | ⟨e,k,rfl⟩
  · rw [joint_balance,← Veil.net_eq,h,Pi.smul_apply,Veil.source_eq]
    by_cases ho : o=x
    · subst o; simp [pairCharge,Veil.ray,hne.symm]
    by_cases hy : o=y
    · subst o; simp [pairCharge,Veil.ray,hne.symm,hne]
    simp [pairCharge,Veil.ray,ho,hy,Ne.symm ho,Ne.symm hy]
  rw [balance_middle];simp [pairCharge,spread]

theorem support_all :
    (layout n hr).support univ = univ := by
  apply eq_univ_of_forall
  intro v
  obtain ⟨e,i,he⟩ : ∃ e i, v = start (e,i) := by
    rcases point_cases v with ⟨x,rfl⟩ | ⟨e,k,rfl⟩
    · exact ⟨(x,false),0,(start_first (x,false)).symm⟩
    exact ⟨e,k.succ,(start_next ..).symm⟩
  exact (layout n hr).contains _ (e,i) (mem_univ _) (mem_insert.mpr (Or.inl he))

end Track
end Mol
end Plaquette
