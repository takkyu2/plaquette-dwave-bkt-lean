module

public import Plaquette.MolAlcoveKets
public import Plaquette.MolCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Charge shifts survive the signed fermion reordering and any amplified representation. -/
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

open Charge.Ladder
variable (v : Orb ↪ ι) (f : Amplify (Fock ι) τ)

abbrev ambient (v : Orb ↪ ι) (f : Amplify (Fock ι) τ) :=
  f.op.comp (install v false).atSite

theorem ambient_adj (A : Op Orb) :
    ambient v f Aᵀ = (ambient v f A)ᵀ := by
  rw [ambient,AlgHom.comp_apply,AlgHom.comp_apply,Rep.tr,f.adj]

theorem ambient_high (l : Levels) : Projection (ambient v f (high l)) :=
  f.proj ((install v false).proj (high_proj l))

theorem charge_action {A : Op ι} {z : ℝ} :
    Shift (charge fun _ => 1) A z ↔
      diagonal (charge fun _ => 1) * A - A * diagonal (charge fun _ => 1) = z • A := by
  constructor
  · intro h
    ext s t
    rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    by_cases w : A s t = 0
    · simp [w]
    rw [← h _ _ w]
    ring
  intro he i j hn
  have ht := congrFun (congrFun he i) j
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    mul_comm (A i j),← sub_mul] at ht
  exact mul_right_cancel₀ hn ht

private theorem exchange_sub {T : Type} [AddCommGroup T] {a b c d : T} (h : a-b=c-d) :
    a-c=b-d := by
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

theorem embed_shift {A : Op Orb} {z : ℝ} (h : Shift Seven.total A z) :
    Shift (charge fun _ => 1) ((install v false).atSite A) z := by
  let N := diagonal (charge (ι:=ι) fun _ => 1)
  let E := install v false
  have hc (i : Orb) (t : Bool) : Commute (N - E.atSite numberOp) (E.atSite (act1 t i)) := by
    have hu : Shift (charge fun _ => 1) (E.atSite (act1 t i)) (polarity t) := by
      rw [show E = install v false by rfl,install_act]
      cases t
      · exact create_shift order (fun _ => 1) _
      exact (create_shift order (fun _ => 1) _).transpose
    have he := congrArg E.atSite (count_act t i)
    rw [Plaquette.Lattice.lie,map_sub,map_mul,map_mul,map_smul,← charge_action.mp hu] at he
    change _ = N * _ - _ * N at he
    rw [Commute,SemiconjBy,sub_mul,mul_sub]
    exact (exchange_sub he.symm)
  have hh := (E.comm hc A).eq
  have hk := congrArg E.atSite (bracket h)
  rw [map_mul,map_add,map_mul,map_smul] at hk
  apply charge_action.mpr
  change N * E.atSite A - E.atSite A * N = _
  rw [sub_mul,mul_sub,hk] at hh
  rw [exchange_sub hh,add_sub_cancel_left]

theorem local_move {A : Op Orb} (h : Shift Seven.total A (k:ℝ)) (j : ℤ) :
    ambient v f A * slice f j = slice f (j+k) * ambient v f A := by
  rw [ambient,AlgHom.comp_apply,slice,slice,← map_mul,← map_mul,panel_move (embed_shift v h)]

theorem drop_move (l : Levels) (i : Fock Orb) (j : ℤ) :
    ambient v f (drop l i) * slice f j =
      slice f (j+(6-i.card)) * ambient v f (drop l i) :=
  local_move v f (drop_shift l i) j

end Alcove
end Mol
end Plaquette
