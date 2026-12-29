module

public import Plaquette.RoseEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The skew decomposition for two consecutive half-turn currents. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}

omit [DecidableEq T] [Fintype T] in
theorem negative_stamp {I J E : Type} [DecidableEq J] [Fintype E]
    (p : Bool → I → J) (j : E → I) (u v : Line E) :
    stamp p j (-u) v = -stamp p j u v := by
  rw [stamp,stamp,panel_neg,Pi.neg_apply,neg_l]

theorem twin_split (a : Fin n) (i : Cycle d) (hr : Function.Involutive r) (ha : Flip r A) :
    span (layers a d A) (i+1) + span (layers a d A) i =
    ∑ b : Bool × Bool, stamp (routed a (i+1) r) (hit a)
      (if b.1 then pin a d A true b.2 else -pin a d A false b.2)
      (pin a d A (!b.1) (!b.2)) := by
  have hf := pin_wired a i hr ha false
  have hb := pin_wired a i hr ha true
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,negative_stamp,
    sum_neg_distrib,hb.mix hf,hf.mix hb,neg_neg,leftAt,rightAt,span]
  rw [add_right_comm i 1 (half d),← wedge_neg,add_comm]

omit [Fintype S] in
theorem Brief.twinKit (h : Brief φ a U r P D Y B w) (i : Cycle d) :
    Kit (routed a (i+1) r) (hit a) φ D (toll d Y w) B (active a d U)
      (fstAlt (twins a d U)) (sndAlt (twins a d U)) (pairSpan (planes a d U) i) := by
  refine ⟨separated a d h.sep,?_,fun _ => h.regular i _ _ _,fun s =>
    twin_split a i h.invol (h.flip s)⟩
  rintro ⟨s,m,e⟩
  cases m
  · exact (h.regular i s false e).neg
  · exact h.regular i s true e

end Rose
end Surface
end Plaquette
