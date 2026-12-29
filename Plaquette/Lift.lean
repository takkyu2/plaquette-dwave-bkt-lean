module

public import Plaquette.Amplitude
public import Plaquette.TrialB
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Lift a five-component real trial vector into each of the four copies
of the E sector, retaining the full energy and the two source amplitudes. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse Tensor

def wave (t : Five) (s a : Bool) : Vec := ∑ i, t i • ket (eRows s a i)
def coords (t : Five) : Five := fun i => (gE i:ℝ)*t i
def mass (t : Five) := t ⬝ᵥ coords t

def cost (l : Levels) (U d : ℝ) (t : Five) :=
  quad (band57.coe U d l.X l.Y 0) (coords t) / 144

theorem dot_sum5 (x : Vec) (v : Fin 5 → Vec) :
    x ⬝ᵥ (∑ i, v i) = ∑ i, x ⬝ᵥ v i := by
  simp only [dotProduct,Finset.sum_apply,Finset.mul_sum]
  rw [sum_comm]

theorem wave_dot (t : Five) (s a : Bool) (x : Vec) :
    wave t s a ⬝ᵥ x = t ⬝ᵥ profile x s a := by
  rw [wave,dotProduct_comm,dot_sum5,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm,smul_dotProduct,smul_eq_mul,ket_dot]
  rfl

theorem profile_read (x : Vec) (s a : Bool) (i : Fin 5) :
    profile x s a i = ket (eRows s a i) ⬝ᵥ x := (ket_dot _ _).symm

theorem profile_wave (t : Five) (s a u b : Bool) :
    profile (wave t s a) u b = if u = s ∧ b = a then coords t else 0 := by
  have hg := e_test u b s a
  simp only [eTest,allFin_eq,decide_eq_true_eq] at hg
  funext i
  rw [profile_read,wave,dot_sum5]
  simp only [dotProduct_smul,smul_eq_mul,zdot_eq,hg]
  by_cases hh : u = s ∧ b = a
  · obtain ⟨rfl,rfl⟩ := hh
    simp [coords,mul_comm]
  · simp only [ite_eq_right hh,show ∀ j, ¬ (u = s ∧ b = a ∧ i = j) from
      fun _ h => hh ⟨h.1,h.2.1⟩]
    simp

theorem wave_inner (t : Five) (s a u b : Bool) :
    wave t s a ⬝ᵥ wave t u b = if s = u ∧ a = b then mass t else 0 := by
  rw [wave_dot,profile_wave]
  split
  · rfl
  · exact dotProduct_zero _

theorem wave_energy (l : Levels) (U d : ℝ) (t : Five) (s a : Bool) :
    wave t s a ⬝ᵥ (base l U d *ᵥ wave t s a) = cost l U d t := by
  have hg (i : Fin 5) : (band57.weight i:ℝ) * (gE i:ℝ) = 144 := by
    have hh : ∀ j : Fin 5, band57.weight j * gE j = 144 := by decide +kernel
    exact_mod_cast hh i
  have he := (ef s a).energy_eq U d l.X l.Y 0 (wave t s a) (e_inter _ _)
  change quad (band57.coe U d l.X l.Y 0) (profile (wave t s a) s a) =
    ∑ i : Fin 5, (band57.weight i:ℝ) * profile (wave t s a) s a i *
      profile (base l U d *ᵥ wave t s a) s a i at he
  rw [profile_wave,ite_eq_left ⟨rfl,rfl⟩] at he
  rw [cost,he,wave_dot,eq_div_iff (by norm_num : (144:ℝ) ≠ 0),dotProduct,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [coords,← mul_assoc,hg]
  ring

theorem wave_count (t : Five) (s a : Bool) :
    electrons.mat *ᵥ wave t s a = (3:ℝ) • wave t s a := by
  apply ext_dot
  intro x
  rw [switch _ number_sym,wave_dot,smul_dotProduct,smul_eq_mul,wave_dot,dotProduct,
    dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh := ((ef s a).actions (e_inter _ _) i x).2.2.2
  have he : profile (electrons.mat *ᵥ x) s a i = 3 * profile x s a i := by
    change _ = ((3:ℤ):ℝ) * _ at hh
    rw [Int.cast_ofNat] at hh
    exact hh
  rw [he,mul_left_comm]

theorem wave_dark (l : Levels) (t : Five) (s a : Bool) : dark l (wave t s a) := by
  intro b
  have hd := dark_ok s a b
  simp only [darkAt,allFin_eq,Bool.and_eq_true,decide_eq_true_eq] at hd
  have hs (j : Fin 3) : run (transmit false b k0 (sc j)) (readV (wave t s a)) = 0 := by
    rw [← ket_dot,wave,dot_sum5]
    exact sum_eq_zero fun i _ => by rw [dotProduct_smul,zdot_eq,(hd i j).1,Int.cast_zero,smul_zero]
  have hb (j : Fin 3) : run (transmit true b kπ (bc j)) (readV (wave t s a)) = 0 := by
    rw [← ket_dot,wave,dot_sum5]
    exact sum_eq_zero fun i _ => by rw [dotProduct_smul,zdot_eq,(hd i j).2,Int.cast_zero,smul_zero]
  simp only [S,B,sUnit,bUnit,sVec,bVec,emit_scale,transmit_tri,hs,hb,mul_zero,add_zero,and_self]

end Local
end Plaquette
