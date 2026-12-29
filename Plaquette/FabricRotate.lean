module

public import Plaquette.FabricNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Two opposite unitary conjugations with an extensive cubic error. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

def hopping := ∑ e, G.T e
def paid := ∑ e, G.O e
def remainder := ∑ e, G.R e
def gain := ∑ e, G.W e
def second := ∑ e, G.V e

theorem rem_eq : G.remainder = G.hopping - G.paid := by
  rw [remainder,hopping,paid,← sum_sub_distrib]; rfl

theorem second_eq : G.second = lie G.rotation (G.hopping - (1/2:ℝ) • G.paid) := by
  rw [second,hopping,paid,smul_sum,← sum_sub_distrib,lie_last]
  rfl

variable [Fintype I]
def initial := ∑ i, G.localH i
def ham (g : ℝ) := G.initial + g • G.hopping
def reserve (g : ℝ) := G.initial + g • G.remainder

theorem initial_sym : G.initial.IsSymm := by
  rw [IsSymm,initial,transpose_sum]
  exact sum_congr rfl fun i _ => ((G.site i).sym (Mol.sym _ _ _)).eq

theorem ham_sym (g : ℝ) : (G.ham g).IsSymm := by
  apply G.initial_sym.add
  apply IsSymm.smul
  rw [IsSymm,hopping,transpose_sum]
  exact sum_congr rfl fun e _ => (G.T_sym e).eq

theorem lone_comm (e : E) :
    lie (G.S e) G.initial = -G.O e := by
  rw [← G.S_eq,initial,lie_last]
  have he : ∑ i ∈ G.ends e, lie (G.S e) (G.localH i) = lie (G.S e) (G.A e) := by
    rw [ends,sum_pair (G.diff e),← lie_add]; rfl
  rw [← he]
  exact (sum_subset (subset_univ _) fun i _ hi => lie_eq_zero
    ((G.on_S e) i hi (base G.lvl G.lvl.U G.lvl.d)).symm).symm

theorem cancel : lie G.rotation G.initial = -G.paid := by
  rw [rotation,lie_first,paid,← sum_neg_distrib]
  exact sum_congr rfl fun e _ => G.lone_comm e

omit [Fintype I] in
theorem bulk_norm [DecidableEq E] {B : E → Sq κ}
    (hon : ∀ e, G.On (G.ends e) (B e)) (hb : ∀ e, ‖B e‖ ≤ 96) :
    ‖lie G.rotation (lie G.rotation (∑ e, B e))‖ ≤ (Fintype.card E : ℝ)*100000000000000 := by
  rw [lie_last,lie_last]
  apply sum_norm
  intro e
  have he := (hon e).accel
  rw [G.ends_card] at he
  push_cast at he
  linarith only [hb e,he]

variable [DecidableEq E]
omit [Fintype I] in
theorem hop_accel : ‖lie G.rotation (lie G.rotation G.hopping)‖ ≤
    (Fintype.card E : ℝ)*100000000000000 :=
  G.bulk_norm G.on_T (fun e => (G.T_norm e).trans (by norm_num))

omit [Fintype I] in
theorem paid_accel : ‖lie G.rotation (lie G.rotation G.paid)‖ ≤
    (Fintype.card E : ℝ)*100000000000000 :=
  G.bulk_norm G.on_O (fun e => (G.O_norm e).trans (by norm_num))

omit [Fintype I] in
theorem rem_accel : ‖lie G.rotation (lie G.rotation G.remainder)‖ ≤
    (Fintype.card E : ℝ)*100000000000000 :=
  G.bulk_norm G.on_R G.R_norm

theorem forward {g : ℝ} (hg : 0 ≤ g) :
    ‖rot G.rotation g (G.ham g) - (G.reserve g + g^2 • G.second)‖ ≤
      Fintype.card E * 200000000000000 * g^3 := by
  have ht := rot_energy G.rotation_skew G.initial G.hopping hg
  rw [G.cancel,neg_lie,neg_lie,norm_neg,smul_neg,← sub_eq_add_neg,← sub_eq_add_neg,
    ← G.rem_eq,← G.second_eq] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by
    linarith only [G.paid_accel,G.hop_accel]) (by positivity))

theorem backward {g : ℝ} (hg : 0 ≤ g) :
    ‖rot (-G.rotation) g (G.reserve g) - (G.ham g - g^2 • G.second)‖ ≤
      Fintype.card E * 200000000000000 * g^3 := by
  have hs : (-G.rotation)ᵀ = -(-G.rotation) := by rw [transpose_neg,G.rotation_skew]
  have ht := rot_energy hs G.initial G.remainder hg
  have he : G.remainder + (1/2:ℝ) • G.paid = G.hopping - (1/2:ℝ) • G.paid := by
    rw [G.rem_eq]
    module
  have hu : G.remainder + G.paid = G.hopping := by rw [G.rem_eq,sub_add_cancel]
  simp only [lie_neg,G.cancel,neg_neg,neg_lie,hu,he,← G.second_eq,smul_neg,
    ← sub_eq_add_neg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by
    linarith only [G.paid_accel,G.rem_accel]) (by positivity))

end Fabric
end Mol
end Plaquette
