module

public import Plaquette.GateMob
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Apply the vertex polydisk and matching argument before extracting any link coefficients. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology Harmonic Seed.Coat
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F G : (E → ℂ) → ℂ} {a b : Freq E → ℂ} {C L c R ξ δ ε x : ℝ} {k : ℕ}

variable [Fintype V]

def Turned (A : Finset E) (ends : E → Finset V) (f : Finset E → ℂ) (R C c L ξ : ℝ) :=
  ∃ P : Finset E → (V → ℂ) → ℂ,
    (∀ D ⊆ A, P D (enabled (sites A ends)) = f D) ∧
    (∀ D ⊆ A, Differentiable ℂ (P D)) ∧
    (∀ D ⊆ A, ∀ w, (∀ v, ‖w v‖ ≤ R) → ‖P D w‖ ≤ C^A.card) ∧
    Thin A ends (fun D T => P D (enabled T)) c L ξ

theorem grow {P : (V → ℂ) → ℂ} (hR : 1 < R) (hd : Differentiable ℂ P)
    (hb : ∀ w, (∀ v, ‖w v‖ ≤ R) → ‖P w‖ ≤ C) (U : Finset V) :
    ‖mob (fun T => P (enabled T)) U‖ ≤ (2/R)^U.card * C := by
  refine le_trans ?_ (diffAt_bound hd hR U 0 (M:=C) ?_)
  · refine le_of_eq (congrArg Norm.norm (mob_congr fun T hT => ?_))
    congr 1
    funext v
    by_cases hv : v ∈ U
    · simp [setBits,enabled,hv]
    simp [enabled,setBits,hv,mt (@hT v) hv]
  intro w hw ho
  apply hb w
  intro v
  by_cases hv : v ∈ U
  · exact hw _ hv
  rw [ho _ hv,Pi.zero_apply,norm_zero]
  linarith

structure Cutoff (ε c C L R : ℝ) : Prop where
  pos : 0 < ε
  base : 0 < c
  high : ε/16 ≤ C
  cost : 0 ≤ L
  radius : 1 < R
  works : ∃ k : ℕ, 64 ≤ k ∧ L ≤ 2^k ∧ 2/R ≤ (ε/16/C)^k

theorem radius (he : 0 < ε) (hc : 0 < c) (hC : ε/16 ≤ C) (hL : 0 ≤ L) :
    ∃ R, Cutoff ε c C L R := by
  obtain ⟨k,hk,hl,R,hr,hd⟩ := adjustable (by positivity) hC L
  exact ⟨R,he,hc,hC,hL,hr,k,hk,hl,hd⟩

omit [Fintype E] in
theorem Turned.bound {f : Finset E → ℂ} (h : Turned A ends f R C c L (need ε c))
    (hs : Sparse A ends) (hx : Cutoff ε c C L R) : ‖mob f A‖ ≤ ε^A.card := by
  obtain ⟨P,he,hd,hb,ht⟩ := h
  obtain ⟨k,hk,hl,hr⟩ := hx.works
  rw [← mob_congr he]
  exact sparse_sum hs hx.pos hx.base hx.cost hk hl hx.high hx.radius hr
    (fun U _ D hD => grow hx.radius (hd D hD) (hb D hD) U) ht

theorem control_coeff {H : Finset E → (E → ℂ) → ℂ} {f : Finset E → Freq E → ℂ}
    (hs : Sparse A ends) (hx : Cutoff ε c C L R) (hh : ∀ D ⊆ A, Reads D (H D) (f D))
    (hp : ∀ z, band2 z → Turned A ends (pad (fun e => ray x (z e)) (fun D => H D z) A)
      R C c L (need ε c)) (j : Freq E) :
    ‖correction (fun e => ↑(Circle.segment x (j e))) (fun D => f D j) A‖ ≤
      ∏ e ∈ A, Cable.toll ε (j e) :=
  (read_correction x hh).bound (fun z hz => (hp z hz).bound hs hx) j

end Beads
end Plaquette
