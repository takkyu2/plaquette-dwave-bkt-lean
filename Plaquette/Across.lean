module

public import Plaquette.LeakPhi
public import Plaquette.Position

/-! A coarse bond is a sum of one-particle transfers, each of which is
off-diagonal at *one specified* plaquette. Indices can be different in
different summands. The norm budget follows the sum, not the volume. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
set_option synthInstance.maxSize 4096
open Tensor Local

variable {n r m : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]

def remote (f : Amplify (Space n r m) τ) (e : Bond n) (B : Sq τ) : Prop :=
  ∀ (x : Site n), e.1 ≠ x → tip e ≠ x → ∀ (z : Face r m) (A : Op Local.Orb),
    Commute B (ambient (place x z) f A)

inductive Across (f : Amplify (Space n r m) τ) (e : Bond n) : Sq τ → ℝ → Prop
  | atom {B c} (hb : Bound B c) (ho : remote f e B) (z : Face r m)
      (he : ∀ l, ambient (place e.1 z) f (low l) * B * ambient (place e.1 z) f (low l) = 0) :
        Across f e B c
  | add {B C c d} : Across f e B c → Across f e C d → Across f e (B+C) (c+d)
  | sum {α : Type} {B : α → Sq τ} {c : α → ℝ} (s : Finset α) :
      (∀ i ∈ s, Across f e (B i) (c i)) → Across f e (∑ i ∈ s, B i) (∑ i ∈ s, c i)
  | smul {B c} (t : ℝ) : Across f e B c → Across f e (t • B) (|t| * c)
  | tr {B c} : Across f e B c → Across f e Bᵀ c
  | mono {B c d} : Across f e B c → c ≤ d → Across f e B d

namespace Across

variable {f : Amplify (Space n r m) τ} {e : Bond n} {B : Sq τ} {c : ℝ} (h : Across f e B c)
include h

theorem bound : Bound B c := by
  induction h with
  | atom hb => exact hb
  | add _ _ ih ik => exact ih.add ik
  | sum _ _ ih => exact Bound.sum ih
  | smul t _ ih => exact ih.smul t
  | tr _ ih => exact ih.transpose
  | mono _ he ih => exact ih.mono he

theorem away : remote f e B := by
  intro x hi hj z A
  induction h generalizing A with
  | atom _ ho => exact ho x hi hj z A
  | add _ _ ih ik => exact (ih A).add_left (ik A)
  | sum _ _ ih => exact Commute.sum_left _ _ _ fun i he => ih i he A
  | smul t _ ih => exact (ih A).smul_left t
  | tr _ ih =>
    have hh := congrArg Matrix.transpose (ih Aᵀ).eq.symm
    rwa [transpose_mul,transpose_mul,ambient_adj,transpose_transpose] at hh
  | mono _ _ ih => exact ih A

theorem even : Across f e (symmPart B) c := by
  unfold symmPart
  exact ((h.smul (1/2)).add (h.tr.smul (1/2))).mono (by norm_num; linarith)

omit h in
theorem sum_const {α : Type} [Fintype α] {V : α → Sq τ}
    (hs : ∀ i, Across f e (V i) c) : Across f e (∑ i, V i) (Fintype.card α * c) := by
  simpa only [Finset.sum_const,card_univ,nsmul_eq_mul] using
    (Across.sum (c := fun _ => c) univ (fun i _ => hs i))

variable [Nonempty τ]
theorem nonneg : 0 ≤ c := by
  obtain ⟨i⟩ := (inferInstance : Nonempty τ)
  exact (sum_nonneg (fun _ _ => abs_nonneg _)).trans (h.bound.1 i)

theorem test {K : Sq τ} (hK : K.IsSymm) {l : Levels} {s : ℝ} (hs : 0 ≤ s)
    (hq : ∀ z : Face r m, Real.sqrt
      (Gibbs.avg K (ambient (place e.1 z) f (high l))) ≤ s) :
    |Gibbs.avg K B| ≤ 2*c*s := by
  induction h with
  | @atom A d hb ho z he =>
    have hd : 0 ≤ d := by
      obtain ⟨i⟩ := (inferInstance : Nonempty τ)
      exact (sum_nonneg (fun _ _ => abs_nonneg _)).trans (hb.1 i)
    have hp := ambient_high (place e.1 z) f l
    refine (Gibbs.active_bound hK hp hb hd ?_).trans
      (mul_le_mul_of_nonneg_left (hq z) (by positivity))
    rw [high,map_sub,map_one,sub_sub_cancel]
    exact he l
  | add _ _ ih ik =>
    rw [map_add]
    exact (abs_add_le _ _).trans ((add_le_add ih ik).trans_eq (by ring))
  | sum d _ ih =>
    rw [map_sum]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ih).trans_eq
      (by rw [Finset.mul_sum,Finset.sum_mul]))
  | smul t _ ih =>
    rw [map_smul,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left ih (abs_nonneg t)).trans_eq (by ring)
  | tr _ ih => rw [Gibbs.avg_sym hK]; exact ih
  | mono _ he ih => exact ih.trans (by gcongr)

end Across
end Square
end Plaquette
