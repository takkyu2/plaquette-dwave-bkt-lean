module

public import Plaquette.FarBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Limit kernels are insensitive at infinity to moving a fixed endpoint by one lattice spacing. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

def cluster {D : ℕ → ℕ} (K : ∀ i, Grid n (D i) → Grid n (D i) → ℝ)
    (G : Space n → Space n → ℝ) :=
  ∀ x y, Tendsto (fun i => K i (embed (D i) x) (embed (D i) y)) atTop (𝓝 (G x y))

def distant (x : Space n) (R : ℕ) (y : Space n) :=
  ∃ a, x a + R + 2 ≤ y a ∨ y a + R + 2 ≤ x a

theorem outside (x : Space n) (R : ℕ) : ∀ᶠ y in cofinite, distant x R y := by
  rw [eventually_cofinite]
  let h : (Fin n → Fin (2*R+5)) → Space n := fun w i => x i + (w i).val - R - 2
  refine (Set.finite_range h).subset ?_
  intro y hy
  have hp (i : Fin n) : ¬(x i + R + 2 ≤ y i ∨ y i + R + 2 ≤ x i) :=
    fun e => hy ⟨i,e⟩
  refine ⟨fun i => ⟨(y i-x i+R+2).toNat,by have e := hp i; omega⟩,?_⟩
  funext i
  have e := hp i
  dsimp [h]; omega

variable {D : ℕ → ℕ} {K : ∀ i, Grid n (D i) → Grid n (D i) → ℝ}
variable {P : ℝ → ℝ} {G : Space n → Space n → ℝ}

theorem neighbor (hd : Tendsto D atTop atTop)
    (hk : ∀ᶠ i in atTop, Gram (K i) ∧ Short (K i) P)
    (hl : cluster K G) (x : Space n) (j : Fin n) :
    Tendsto (fun y => G x y - G (up j x) y) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let s := ε^2/6
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨R,hr⟩ := exists_nat_gt (5*P (s^2)/s^2)
  have hR : 5*P (s^2) ≤ ((R+1:ℕ):ℝ)*s^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mp
    exact hr.le.trans (by push_cast; linarith)
  filter_upwards [outside x (R+1)] with y hy
  obtain ⟨a,ha⟩ := hy
  have ht := ((hl x y).sub (hl (up j x) y)).pow 2
  have hh : (G x y - G (up j x) y)^2 ≤ 5*s := by
    apply le_of_tendsto ht
    filter_upwards [hk,hd.eventually (far_bound hs (Nat.succ_pos R) hR ha j)] with i hk' hi
    exact hi (K i) hk'.1 hk'.2
  rw [Real.dist_eq,sub_zero]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [sq_abs]
  unfold s at hh
  linarith only [hh,sq_pos_of_pos he]

end Far
end Crystal
end Plaquette
