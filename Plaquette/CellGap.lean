module

public import Plaquette.CellVolume
public import Plaquette.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Projection products and the full electronic excitation gap at one vertex. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

variable {μ : Sq κ →ₗ[ℝ] ℝ}

theorem projected_mul (hx : Projection X) (hy : Projection Y) (hc : Commute X Y) :
    Projection (X*Y) where
  symm := by rw [IsSymm,transpose_mul,hx.symm.eq,hy.symm.eq,hc.eq]
  idem := by rw [Matrix.mul_assoc,← Matrix.mul_assoc Y,← hc.eq,Matrix.mul_assoc X Y Y,
    hy.idem,← Matrix.mul_assoc,hx.idem]

theorem pack_projected {D : Finset α} {p : α → Sq κ}
    (h : Separate D p) (hp : ∀ i ∈ D, Projection (p i)) : Projection (pack D p) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨by simp [IsSymm],by simp⟩
  | @insert i D hi ih =>
    have hs := subset_insert i D
    rw [h.insert_head hi]
    refine projected_mul (hp i (mem_insert_self ..)) (ih (h.mono hs)
      (fun j hj => hp j (hs hj))) (pack_commute ?_)
    exact fun j hj => h (mem_insert_self ..) (hs hj) (by rintro rfl;contradiction)

theorem pack_high (hl : Law μ) {D : Finset α} {p : α → Sq κ}
    (h : Separate D p) (hp : ∀ i ∈ D, Projection (p i)) :
    μ (1-pack D p) ≤ ∑ i ∈ D, μ (1-p i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hs := subset_insert i D
    have hv := h.mono hs
    have hu := fun j hj => hp j (hs (show j ∈ D from hj))
    rw [h.insert_head hi,sum_insert hi]
    refine (hl.proj_union (hp i (mem_insert_self ..)) (pack_projected hv hu)
      (pack_commute ?_)).trans (add_le_add le_rfl (ih hv hu))
    exact fun j hj => h (mem_insert_self ..) (hs hj) (by rintro rfl;contradiction)

theorem root_sq {X : Sq ι} (hx : X.IsSymm) (hp : ∀ x, 0 ≤ x ⬝ᵥ (X *ᵥ x)) :
    ∃ A, X = Aᵀ * A := by
  refine ⟨Tensor.inverse hx (diagonal (fun i => Real.sqrt (level hx i))),?_⟩
  apply fourier_inj hx
  rw [fourier_mul,fourier_transpose,fourier_inverse,fourier_base,diagonal_transpose,
    diagonal_mul_diagonal]
  congr 1
  funext i
  exact (Real.mul_self_sqrt (Time.level_pos hx hp i)).symm

theorem unit_gap (h : Matches l U d) (S : Rep κ) (hl : Law μ) :
    gap * μ (1-S.atSite (low l)) ≤ μ (S.atSite (base l U d)) := by
  have hh := (sym l U d).sub ((high_proj l).symm.smul gap)
  obtain ⟨T,ht⟩ := root_sq hh (by
    intro x
    rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact sub_nonneg.mpr (high_gap h x))
  have he := hl.square (S.atSite T)
  rwa [← S.tr,← map_mul,← ht,map_sub,map_smul,Local.high,map_sub,map_smul,map_sub S.atSite,map_one,
    smul_eq_mul,sub_nonneg] at he

def core (M : Tag J → Rep κ) (l : Levels) (U d : ℝ) :=
  ∑ i, (M i).atSite (base l U d)

theorem core_gap (hb : Back M) (h : Matches l U d) (hl : Law μ) :
    gap * μ (1-(board hb l).full.P) ≤ μ (core M l U d) := by
  rw [core,map_sum,Panel.full_P]
  have hh := pack_high hl ((board hb l).gate_sep univ)
    (fun i _ => ((board hb l).cell i).proj)
  refine (mul_le_mul_of_nonneg_left hh (by norm_num [gap] : 0 ≤ gap)).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => by rw [gate_at];exact unit_gap h (M i) hl

end Cellar
end Plaquette
