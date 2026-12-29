module

public import Plaquette.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Full Fock quadratic form as a sum of small forms. X and Y are binding
energies, so the chemical potential at the crossing is (X-Y)/2. -/

@[expose] public section
noncomputable section

open Matrix Finset
namespace Plaquette
namespace Local
open Sparse

def mu (X Y : ℝ) := (X-Y)/2
def bottom (X Y : ℝ) := Y-2*X
def shifted (U d X Y δ : ℝ) : Op Orb :=
  localH U d (mu X Y) - (bottom X Y + δ) • (1 : Op Orb)

def off (n : ℤ) (X Y δ : ℝ) : ℝ :=
  ((4-(n:ℝ))*X + ((n:ℝ)-2)*Y)/2 - δ

def quad {m : ℕ} (A : Fin m → Fin m → ℝ) (z : Fin m → ℝ) : ℝ :=
  ∑ i, z i * ∑ j, A i j * z j

def Band.coe (b : Band) (U d X Y δ : ℝ) (i j : Fin b.size) : ℝ :=
  (b.t i j : ℝ) + d * b.d i j +
    if j = i then (b.weight i : ℝ) * (U * b.double i + off b.ne X Y δ) else 0

def Band.good (b : Band) (U d X Y δ : ℝ) : Prop :=
  ∀ z, 0 ≤ quad (b.coe U d X Y δ) z

def Frame.energy (f : Frame) (U d X Y δ : ℝ) (x : Vec) : ℝ :=
  quad (f.b.coe U d X Y δ) (f.transform (readV x))

variable (U d X Y δ : ℝ) (x : Vec)

theorem shift_read :
    readV (shifted U d X Y δ *ᵥ x) =
    (readV (unitEdges.mat *ᵥ x) + d • readV (diagEdges.mat *ᵥ x) +
    U • readV (doubles.mat *ᵥ x) + (-mu X Y) • readV (electrons.mat *ᵥ x)) +
    (-(bottom X Y + δ)) • readV x := by
  simp only [shifted,localH,bare,sub_eq_add_neg, ← neg_smul, add_mulVec,
    smul_mulVec,one_mulVec]
  rfl

theorem Band.sum_coe (b : Band) (z : Fin b.size → ℝ) (i : Fin b.size) :
    ∑ j, b.coe U d X Y δ i j * z j =
      (∑ j, (b.t i j : ℝ) * z j) + d * (∑ j, (b.d i j : ℝ) * z j) +
      (b.weight i : ℝ) * (U * b.double i + off b.ne X Y δ) * z i := by
  simp only [Band.coe,add_mul,mul_assoc,sum_add_distrib,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,Finset.mul_sum]

theorem Frame.row_eq (f : Frame) (h : f.interAll = true) (i : Fin f.b.size) :
    (f.b.weight i : ℝ) * f.transform (readV (shifted U d X Y δ *ᵥ x)) i =
      ∑ j, f.b.coe U d X Y δ i j * f.transform (readV x) j := by
  obtain ⟨ht,hd,hu,hn⟩ := f.actions h i x
  rw [Band.sum_coe,← ht,← hd,shift_read]
  unfold transform at *
  simp only [run_add,run_smul,hu,hn,mu,bottom,off]
  ring

theorem Frame.energy_eq (f : Frame) (h : f.interAll = true) :
    f.energy U d X Y δ x = f.form (readV x) (readV (shifted U d X Y δ *ᵥ x)) := by
  unfold energy quad form
  refine sum_congr rfl fun i _ => ?_
  rw [← f.row_eq U d X Y δ x h i]
  ring

theorem all_energy (l : List Frame) (hl : l.all Frame.interAll = true)
    (hc : ∀ s, coverAt l s = true) :
    (l.map fun f => f.energy U d X Y δ x).sum =
      144 * (x ⬝ᵥ (shifted U d X Y δ *ᵥ x)) := by
  rw [← cover_eq l hc,sumForm]
  exact congrArg List.sum (List.map_congr_left fun f hf =>
    f.energy_eq U d X Y δ x (List.all_eq_true.mp hl f hf))

theorem high_nonneg {l : List Frame} (hl : ∀ f ∈ l, f.b.good U d X Y δ) :
    0 ≤ (l.map fun f => f.energy U d X Y δ x).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (hl f List.mem_cons_self _) (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))

theorem Band.good_mono (b : Band) (hw : ∀ j, 0 ≤ b.weight j) {X' Y' δ' : ℝ}
    (h : b.good U d X Y δ) (ho : off b.ne X Y δ ≤ off b.ne X' Y' δ') :
    b.good U d X' Y' δ' := by
  intro z
  refine (h z).trans ?_
  unfold quad
  refine sum_le_sum fun i _ => ?_
  rw [Band.sum_coe,Band.sum_coe]
  have hpos : 0 ≤ (b.weight i : ℝ) := by exact_mod_cast hw i
  linarith [mul_nonneg (mul_nonneg hpos (sub_nonneg.mpr ho)) (sq_nonneg (z i))]

end Local
end Plaquette
