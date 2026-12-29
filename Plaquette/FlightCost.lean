module

public import Plaquette.Land
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Fix the exponential price per event, then the maximum length of a clean word and the required accuracy. All are independent of the number of squares. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F : Finset E → Finset V → ℂ} {C L c R ξ δ ε : ℝ} {k : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {B H : ℝ} {p : ℕ}

def jumpFee (C c H : ℝ) := Real.exp (C*(H+1)*c)*4
def runFee (C c B : ℝ) (p : ℕ) := jumpFee C c (B^256)*B^(2*p)

theorem fee_pos (C c H : ℝ) : 0 < jumpFee C c H := by unfold jumpFee; positivity

theorem run_pos (hb : 1 < B) (C c : ℝ) (p : ℕ) : 0 < runFee C c B p :=
  mul_pos (fee_pos ..) (by positivity)

theorem less_needed (hC : 0 < C) (hb : 1 ≤ B) (he : 0 < ε) (p : ℕ) :
    need ε C ≤ need ε (C*B^(2*p))*B^(128*p) := by
  have hh := one_le_pow₀ (n:=2*p) hb
  rw [show 128*p=2*p*64 by omega,pow_mul B (2*p) 64,need,need,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [min_mul_of_nonneg _ _ (by positivity : 0 ≤ B^(2*p)),one_mul]
  apply le_min ((min_le_left ..).trans hh)
  refine (min_le_right ..).trans_eq ?_
  field_simp

theorem choose_length (hb : 1 < B) (C c : ℝ) (he : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ ∃ δ : ℝ, 2*δ = need ε (runFee C c B p) ∧ 0 < δ ∧
      δ ≤ 1 ∧ 1 ≤ δ*(B^256)^p := by
  let u := jumpFee C c (B^256)
  have hu : 0 < u := fee_pos ..
  have hh := need_pos he hu
  have hb' : 1 < B^128 := one_lt_pow₀ hb (by decide)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2/need ε u) hb'
  let p := n+1
  have hp := hn.le.trans (pow_le_pow_right₀ hb'.le (Nat.le_succ n))
  rw [div_le_iff₀ hh,← pow_mul] at hp
  have hd := run_pos hb C c p
  have ht := need_pos he hd
  refine ⟨p,Nat.succ_pos _,need ε (runFee C c B p)/2,by ring,by positivity,?_,?_⟩
  · have h : need ε (runFee C c B p) ≤ 1 :=
      pow_le_one₀ (by positivity) (min_le_left ..)
    linarith
  have ha := hp.trans (mul_le_mul_of_nonneg_left (less_needed hu hb.le he p)
    (by positivity))
  change 2 ≤ B^(128*p) * (need ε (runFee C c B p) * B^(128*p)) at ha
  rw [← pow_mul,show 256*p=128*p+128*p by omega,pow_add]
  linarith only [ha]

end Beads
end Plaquette
