module

public import Plaquette.PhaseRep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Lift small dual edge fields to a patch by choosing the short representative with respect to a common origin. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
open Matrix

theorem near_root (g : SmallAt j X o) (hx : Near X (margin j+10) x) :
    R (x-o) ≤ 148 * spanR j := by
  obtain ⟨y,hy,hu⟩ := hx
  have := span_pos j
  unfold margin at hu
  exact (chain_dist _ y _).trans ((Nat.add_le_add hu (g.localFit _ hy)).trans (by omega))

theorem Tame.patch (g : D.Tame j o) (a : D.compatible) (hx : SmallAt j X o)
    (hs : 0 < s) (he : 1/10000 ≤ s*(h/2)) :
    ∃ ψ, D.lifted s j X ψ ∧ Gentle j X h ψ := by
  choose φ hv hb using representative a g
  let ψ : Face n := fun x => s⁻¹*φ x
  have hrot (x : Site n) (hu : R (x-o) ≤ 149*spanR j) (i : Bool) :
      turn (rot ψ) i x = s⁻¹*turn D.field i x := by
    rw [turn_rot]
    unfold ψ
    rw [← mul_sub,back_representative a g hv hb hu]
  have h₀ : s⁻¹*(1/10000) ≤ h/2 := (inv_mul_le_iff₀ hs).mpr he
  have hh : 0 ≤ h := by linarith [show 0 < s⁻¹*(1/10000) by positivity]
  have hj := span_pos j
  have hr := lengthR_pos j
  refine ⟨ψ,?_,gentle_criterion hh ?_ ?_⟩
  · intro x hu
    refine ⟨rot_of_turn (fun i => (turn_rot ψ i x).symm.trans
      (hrot _ ((near_root hx hu).trans (by omega)) i)),?_⟩
    obtain ⟨m,hm⟩ := hv x
    refine ⟨m,?_⟩
    unfold ψ
    rw [mul_inv_cancel_left₀ hs.ne',hm]
  · intro x hu i
    have hu' := near_root hx (hu.mono (by omega) (Subset.refl _))
    rw [hrot x (by omega),abs_mul,abs_of_pos (inv_pos.mpr hs)]
    have hw := mul_le_mul_of_nonneg_left (g.bound x (by omega) i) (inv_pos.mpr hs).le
    rw [limit,← mul_assoc] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right h₀ (by positivity))
  intro x hu i l
  have hu' := near_root hx (hu.mono (by omega) (Subset.refl _))
  have ht := (chain_dist (x-step l) x o).trans (Nat.add_le_add (back_step x l) hu')
  rw [hrot _ (by omega),hrot x (by omega),← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hs)]
  have hw := mul_le_mul_of_nonneg_left (g.next x (by omega) i l) (inv_pos.mpr hs).le
  rw [limit,← mul_assoc,← mul_assoc] at hw
  rw [sq,← mul_assoc]
  exact hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (by positivity))
    (by positivity))

theorem can_lift (a : D.compatible) (hs : 0 < s) (he : 1/10000 ≤ s*(h/2))
    (g : ∀ o, (∀ y ∈ D.faults, D.radius*spanR j < R (o-y)) → D.Tame j o) :
    D.CanLift s h j := by
  intro X hX ht hd
  obtain ⟨o,ho⟩ := (mem_labels.mp hX).1
  exact (g o (hd o ho)).patch a (small_of_tiles ht ho) hs he

end Background

end Coarse
end Plaquette
