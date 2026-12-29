module

public import Plaquette.Splice
public import Plaquette.Preparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The spectator heat kernel is bounded in the full trace by
inserting a complete basis into a single physical plaquette. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable (E : Rep κ)

theorem reset_exact (i : Fock Orb) : E.H * reset E (atom false) i = 0 := by
  rw [reset,Rep.H,← map_mul,mul_vecMulVec,atom_zero]
  simp

theorem reset_short (i : Fock Orb) : ‖reset E (atom false) i‖ ≤ 1 := by
  have ht := reset_pair E (atom false) i 1
  rw [map_one,mul_one,one_mulVec,norm_state,ite_eq_left rfl,one_smul] at ht
  have hp : Projection (Matrix.single i i (1:ℝ)) :=
    ⟨transpose_single _ _ _,by rw [Matrix.single_mul_single_same,one_mul]⟩
  have he := gram_norm (reset E (atom false) i)
  rw [ht] at he
  nlinarith only [he,short (E.proj hp)]

variable {R H : Sq κ} (hr : ∀ A, Commute R (E.atSite A))

include hr in
theorem rest_heat (t : ℝ) (A : Op Orb) :
    Commute (heat R t) (E.atSite A) := ((hr A).smul_left (-t)).exp_left

include hr in
theorem spectator_sum (t : ℝ) :
    heat R t = ∑ i, (reset E (atom false) i)ᵀ * heat (R+E.H) t * reset E (atom false) i := by
  have he (i : Fock Orb) :
      (reset E (atom false) i)ᵀ * heat (R+E.H) t * reset E (atom false) i =
      (reset E (atom false) i)ᵀ * reset E (atom false) i * heat R t := by
    have hc : Commute (heat R t) (reset E (atom false) i) := rest_heat E hr t _
    rw [heat_shift (show Commute R E.H from hr _),Matrix.mul_assoc,
      Matrix.mul_assoc,heat_kills (reset_exact E i),hc.eq,Matrix.mul_assoc]
  have hm : atom false ⬝ᵥ atom false = 1 := by rw [atom,norm_state,ite_eq_left rfl]
  simp only [he,← Matrix.sum_mul,reset_all E hm,one_mul]

variable [Nonempty κ]

include hr in
theorem spectator {a t : ℝ} (hk : Estimate H t a (heat (R+E.H) t)) :
    Estimate H t (256*a) (heat R t) := by
  have he (i : Fock Orb) :
      Estimate H t a ((reset E (atom false) i)ᵀ * heat (R+E.H) t * reset E (atom false) i) := by
    have hl := Estimate.insert H ((norm_tr _).le.trans (reset_short E i))
    have hh := Estimate.insert H (reset_short E i)
    simpa only [zero_add,add_zero,one_mul,mul_one] using (hl.times hk).times hh
  rw [spectator_sum E hr]
  have ht := Estimate.many (d := univ) (fun i _ => he i)
  simpa only [sum_const,nsmul_eq_mul,card_univ,show (Fintype.card (Fock Orb):ℝ)=256 by
    norm_num [Fock,Orb]] using ht

end Time

end Lattice
end Plaquette
