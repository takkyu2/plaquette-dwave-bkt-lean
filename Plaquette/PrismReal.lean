module

public import Plaquette.PrismNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Reading all columns and checking both shifted systems in the original coordinates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def source (m : Mark) := (ray m).mat *ᵥ state Trial.sample (src m)
variable (p : Packet)
def guess (m : Mark) (b : Bool) : Vec :=
  unread (fun s => (raw p m b s:ℝ) / 10^16)
def remA (m : Mark) := source m - (0.0384:ℝ) • guess p m false
def remB (m : Mark) := remA p m - (1.62:ℝ) • guess p m true
def target (m : Mark) (b : Bool) := if b then remA p m else source m
def pole (b : Bool) : ℝ := if b then 0.81 else 0.0192
def eqn (m : Mark) (b : Bool) : Vec :=
  core *ᵥ guess p m b + (pole b - star) • guess p m b - target p m b

theorem read_source (m : Mark) (s : Word) :
    readV (source m) s = (start m s : ℝ) / 10^16 :=
  sample_rule _ _ _ _

theorem read_guess (m : Mark) (b : Bool) :
    readV (guess p m b) = fun s => (raw p m b s : ℝ)/10^16 := read_back _

theorem away_source (m : Mark) (s : Word) (e : active m s ≠ true) :
    readV (source m) s = 0 := by
  rw [source,readV,mulVec,dotProduct]
  apply sum_eq_zero
  intro i _
  by_cases g : state Trial.sample (src m) i = 0
  · rw [g,mul_zero]
  by_cases k : (ray m).mat (occ s) i = 0
  · rw [k,zero_mul]
  apply False.elim
  apply e
  rw [active_iff]
  intro t
  have c := ray_shift m t _ _ k
  rw [support _ _ g] at c
  linarith

theorem away_h (m : Mark) (b : Bool) (s : Word) (e : active m s ≠ true) :
    readV (core *ᵥ guess p m b) s = 0 := by
  rw [readV,mulVec,dotProduct]
  apply sum_eq_zero
  intro i _
  obtain ⟨w,rfl⟩ := occ_bijective.surjective i
  by_cases g : active m w = true
  · by_cases k : core (occ s) (occ w) = 0
    · rw [k,zero_mul]
    apply False.elim
    exact e ((active_iff _ _).mpr (fun t =>
      (sub_eq_zero.mp (spin_shift t 2 (517/1000) 0 1 0 _ _ k)).trans ((active_iff _ _).mp g t)))
  · change _ * readV (guess p m b) w = 0
    rw [read_guess]
    simp [raw,g]

theorem away_eqn (m : Mark) (b : Bool) (s : Word) (e : active m s ≠ true) :
    readV (eqn p m b) s = 0 := by
  have z (b : Bool) : readV (guess p m b) s = 0 := by rw [read_guess]; simp [raw,e]
  have k : readV (target p m b) s = 0 := by
    cases b
    · exact away_source _ _ e
    · change readV (source m) s - 0.0384 * readV (guess p m false) s = 0
      rw [away_source m s e,z,mul_zero,sub_zero]
  change readV (core *ᵥ guess p m b) s + (pole b - star) * readV (guess p m b) s -
    readV (target p m b) s = 0
  rw [away_h p m b s e,z,k,mul_zero,add_zero,sub_zero]

theorem run_core (m : Mark) (b : Bool) (s : Word) :
    readV (core *ᵥ guess p m b) s =
      (Forge.act (raw p m b) (center.row s) : ℝ) / 10^19 := by
  have q := center.correct (guess p m b) s
  rw [center_eq,smul_mulVec,read_guess] at q
  change (1000:ℝ) * readV (core *ᵥ guess p m b) s = _ at q
  rw [Forge.act_real]
  have t : 1000 * readV (core *ᵥ guess p m b) s =
      Sparse.run (center.row s) (fun i => (raw p m b i : ℝ)) / 10^16 := by
    rw [q]; simp only [Sparse.run_eq,Finset.sum_div,mul_div_assoc]
  linarith only [t]

theorem residual_real (m : Mark) (b : Bool) (s : Word) :
    (residual p m b s : ℝ) = 10^29 * readV (eqn p m b) s := by
  change _ = (10:ℝ)^29 * (readV (core *ᵥ guess p m b) s +
    (pole b - star) * readV (guess p m b) s - readV (target p m b) s)
  rw [run_core,read_guess]
  cases b
  · rw [show target p m false = source m from rfl,read_source]
    norm_num [residual,pole,star]
    ring
  · rw [show readV (target p m true) s =
         readV (source m) s - 0.0384 * readV (guess p m false) s from rfl,
       read_source,read_guess]
    norm_num [residual,pole,star]
    ring

variable (m : Mark) (b : Bool) (u : Covers (window p) 0 16384)
include u

theorem raw_bound (s : Word) (h : active m s = true) :
    (raw p m b s).natAbs ≤ 10^18 ∧ (residual p m b s).natAbs ≤ 10^17 := by
  have k := passed p u m s
  simp only [spot,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at k
  cases b
  · exact ⟨k.1.2,k.1.1.1⟩
  · exact ⟨k.2,k.1.1.2⟩

theorem cap_guess : Size (guess p m b) 12800 := by
  rw [show (12800:ℝ) = 128 * 100 by norm_num]
  apply by_row
  intro s
  rw [read_guess]
  by_cases e : active m s = true
  · have h : |(raw p m b s : ℝ)| ≤ 10^18 := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast (raw_bound p m b u s e).1
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^16)]
    linarith
  · simp [raw,e]

theorem cap_eqn : Size (eqn p m b) (128/10^12) := by
  rw [show (128:ℝ)/10^12 = 128 * (1/10^12) by norm_num]
  apply by_row
  intro s
  by_cases e : active m s = true
  · have h : |(residual p m b s : ℝ)| ≤ 10^17 := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast (raw_bound p m b u s e).2
    rw [residual_real,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10^29)] at h
    linarith
  · rw [away_eqn p m b s e]
    norm_num

end Prism

end Seven
end Plaquette
