module

public import Plaquette.Columns
public import Plaquette.PortSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The hopping operator is even and changes the parity on each end.
Its whole low-input part is the sum of four columns. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev Rep.P (E : Rep κ) := E.atSite sieve
abbrev Rep.H (E : Rep κ) := E.atSite exactH
abbrev Rep.Q (E : Rep κ) := 1 - E.P

theorem Rep.P_proj (E : Rep κ) : Projection E.P := E.proj (low_proj _)
theorem Rep.Q_proj (E : Rep κ) : Projection E.Q := E.P_proj.compl
theorem Rep.H_sym (E : Rep κ) : E.H.IsSymm := E.sym exactSym
theorem Rep.HP (E : Rep κ) : E.H * E.P = 0 := by rw [Rep.P,Rep.H,← map_mul,H_sieve,map_zero]
theorem Rep.PH (E : Rep κ) : E.P * E.H = 0 := by rw [Rep.P,Rep.H,← map_mul,sieve_H,map_zero]

variable (L R : Rep κ) (p q : Bool)

def shaft (i : Orb) (t u : Bool) := L.atSite (act1 t i) * R.atSite (act1 u i)

def beam := ∑ i, (shaft L R i (!p) q - shaft L R i p (!q))

theorem act_tr (i : Orb) (t : Bool) : (act1 t i)ᵀ = act1 (!t) i := by
  cases t <;> simp [act1]

theorem shaft_far {E : Rep κ} (hl : Apart E L) (hr : Apart E R)
    (i : Orb) (t u : Bool) (X : Op Orb) : Commute (E.atSite X) (shaft L R i t u) := by
  apply Commute.symm
  exact E.comm (fun j v => (turn_mul (hl j i v t) (hr j i v u)).symm) _

theorem beam_far {E : Rep κ} (hl : Apart E L) (hr : Apart E R)
    (X : Op Orb) : Commute (E.atSite X) (beam L R p q) :=
  Commute.sum_right _ _ _ fun i _ =>
    (shaft_far L R hl hr i _ _ X).sub_right (shaft_far L R hl hr i _ _ X)

theorem beam_install {ι : Type} [Fintype ι] [DecidableEq ι]
    (e f : Orb ↪ ι) (h : ∀ i, e i ≠ f i) :
    beam (install e p) (install f q) p q =
      -∑ i, (hop order (e i) (f i) + hop order (f i) (e i)) := by
  rw [beam,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have he : (create order (e i))ᵀ * create order (f i) = -(create order (f i) * (create order (e i))ᵀ) :=
    anti_mode true false (h i)
  rw [shaft,shaft,install_up,install_up,install_down,install_down,he,hop,hop,neg_add,sub_eq_add_neg,add_comm]

variable {L R} (h : Apart L R)
include h

theorem shaft_rev (i : Orb) (t u : Bool) : shaft R L i u t = -shaft L R i t u :=
  h.symm i i u t

theorem beam_rev : beam R L q p = beam L R p q := by
  exact sum_congr rfl fun i _ => by rw [shaft_rev h,shaft_rev h,neg_sub_neg]

theorem shaft_tr (i : Orb) (t u : Bool) : (shaft L R i t u)ᵀ = -shaft L R i (!t) (!u) := by
  rw [shaft,transpose_mul,← L.tr,← R.tr,act_tr,act_tr]
  exact h.symm _ _ _ _

theorem beam_sym : (beam L R p q).IsSymm := by
  rw [IsSymm,beam,transpose_sum]
  exact sum_congr rfl fun i _ => by rw [transpose_sub,shaft_tr h,shaft_tr h,
    Bool.not_not,Bool.not_not,neg_sub_neg]

theorem shaft_clear (i : Orb) (t u : Bool) : L.P * shaft L R i t u * L.P = 0 := by
  rw [Rep.P,shaft,Matrix.mul_assoc,Matrix.mul_assoc,
    (h.left sieve_even _).symm.eq,← Matrix.mul_assoc (L.atSite _),
    ← Matrix.mul_assoc _ _ (R.atSite _),← map_mul,← map_mul,Matrix.mul_assoc sieve,cut_act,map_zero,zero_mul]

theorem beam_clear : L.P * beam L R p q * L.P = 0 := by
  simp only [beam,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sub,Matrix.sub_mul,
    shaft_clear h,sub_self,sum_const_zero]

theorem shaft_column (v : Labels) (i : Orb) (t u : Bool) :
    shaft L R i t u * axes L R v v = column L R v
      (vecMulVec (particle v.1 t i) (particle v.2 u i)) := by
  rw [column_pure,seat_act,seat_act,map_mul,map_mul,shaft,axes,Matrix.mul_assoc,
    ← Matrix.mul_assoc (R.atSite _),(h.left (unit_even _ _) _).symm.eq,
    Matrix.mul_assoc (L.atSite _) (R.atSite _),Matrix.mul_assoc]

theorem beam_columns :
    beam L R p q * bed L R = ∑ v, column L R v (sent p q v) := by
  rw [bed_eq,Matrix.mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [beam,Matrix.sum_mul,Matrix.sub_mul,shaft_column h,sent,directed,
    map_sub,map_sum,sum_sub_distrib]

end Lattice
end Plaquette
