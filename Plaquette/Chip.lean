module

public import Plaquette.GateChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A per-vertex account for long histories and repeated square labels. The label at either end is marginally uniform. -/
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

abbrev Seen (J : Type) := Option (Finset J)

def hit (B : Finset J) (i : J) : Seen J → Seen J
  | none => none
  | some s => if i ∈ s ∪ B then none else some (insert i s)

def risk (δ H : ℝ) : Seen J → ℝ
  | none => 1
  | some s => min 1 (δ*H^s.card)

structure Rates (J : Type) [Fintype J] (p : ℕ) (δ H : ℝ) : Prop where
  pos : 0 < δ
  thin : δ ≤ 1
  tilt : 1 ≤ H
  long : 1 ≤ δ*H^p
  many : 2*(p:ℝ) ≤ (Fintype.card J:ℝ)*δ

variable (h : Rates J p δ H)
include h

omit [DecidableEq J] in
theorem Rates.risk_le (s : Seen J) : δ ≤ risk δ H s ∧ risk δ H s ≤ 1 := by
  cases s with
  | none => exact ⟨h.thin,le_rfl⟩
  | some S =>
    exact ⟨le_min h.thin (le_mul_of_one_le_right h.pos.le (one_le_pow₀ h.tilt)),
      min_le_left ..⟩

omit [DecidableEq J] in
theorem Rates.short {s : Seen J} (hs : risk δ H s < 1) :
    ∃ S : Finset J, s = some S ∧ S.card < p ∧ risk δ H s = δ*H^S.card := by
  cases s with
  | none => exact (lt_irrefl (1:ℝ) hs).elim
  | some S =>
    have hh : δ*H^S.card < 1 := by simpa [risk] using hs
    refine ⟨S,rfl,?_,min_eq_right hh.le⟩
    by_contra! he
    exact hh.not_ge (h.long.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h.tilt he) h.pos.le))

theorem Rates.next {F : Finset J} (hf : F.card ≤ p) (s : Seen J) :
    ∑ i, risk δ H (hit F i s) ≤ Fintype.card J * (H+1) * risk δ H s := by
  have hu : 1 ≤ H+1 := by linarith [h.tilt]
  by_cases hs : risk δ H s < 1
  swap
  · refine (sum_le_sum (s:=univ) (g:=fun _ => (H+1)*risk δ H s)
      (fun i _ => (h.risk_le _).2.trans (one_le_mul_of_one_le_of_one_le hu (not_lt.mp hs)))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  obtain ⟨S,rfl,hp,he⟩ := h.short hs
  have hw : ∀ i : J, risk δ H (hit F i (some S)) ≤
      H*risk δ H (some S) + if i ∈ S ∪ F then 1 else 0 := by
    intro i
    by_cases hi : i ∈ S ∪ F
    · rw [ite_eq_left hi]
      exact (h.risk_le _).2.trans (le_add_of_nonneg_left (mul_nonneg
        (zero_le_one.trans h.tilt) (h.pos.le.trans (h.risk_le _).1)))
    rw [hit,ite_eq_right hi,ite_eq_right hi,add_zero,he,risk,card_insert_of_notMem
      (fun h => hi (mem_union_left _ h)),pow_succ]
    exact (min_le_right ..).trans_eq (by ring)
  have ht : ((S ∪ F).card:ℝ) ≤ Fintype.card J * risk δ H (some S) := by
    have ha : (S ∪ F).card ≤ 2*p := by have := card_union_le S F;omega
    have hb := mul_le_mul_of_nonneg_left (h.risk_le (some S)).1 (Nat.cast_nonneg (α:=ℝ)
      (Fintype.card J))
    exact le_trans (by exact_mod_cast ha : ((S∪F).card:ℝ) ≤ 2*(p:ℝ)) (h.many.trans hb)
  refine (sum_le_sum (s:=univ) (fun i _ => hw i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,
    show univ.filter (fun i => i ∈ S ∪ F) = S ∪ F by ext;simp,sum_const,nsmul_eq_mul,mul_one]
  linarith only [ht]

end Beads
end Plaquette
