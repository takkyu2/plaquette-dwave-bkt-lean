module

public import Plaquette.FogSave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The real diameter may use a fixed reference width near the varying saddle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Fog
open Harmonic Beads Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K r R M : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Seed.Coat.Part n} {u v : Current n}
  {I : Type} [Fintype I] [DecidableEq I]
open Cable

def decay (A : Seed.Coat.Part n) (u : Current n) := ∏ e ∈ A, Real.exp (-2*|(u e:ℝ)|)

theorem decay_pos (A : Seed.Coat.Part n) (u : Current n) : 0 < decay A u :=
  prod_pos fun _ _ => Real.exp_pos _

theorem real_pin (hx : Big x) (hxb : x ≤ b) (hc : ChainFits b (Fintype.card I))
    (hn : Near b a x) (hf : Cable.control x (tolerance b I) I F)
    (A : Seed.Coat.Part n) (u : Current n) :
    ‖(coat a F A u:ℂ)‖ ≤ (6*reserve b)^A.card * decay A u := by
  have hh : Big b := hx.trans hxb
  have hp := reserve_pos hh
  obtain ⟨f,hf₁,hf₂⟩ := hf u
  let G (e : Bond n) := (↑(Circle.segment (Fintype.card I * (2*x^2)) (u e)):ℂ)
  let M (e : Bond n) := (↑(pairBase a (u e)):ℂ)
  rw [coat_eq,← funext hf₁]
  have he : ∏ e ∈ A, 3 * toll (2*reserve b) (u e) = (6*reserve b)^A.card * decay A u := by
    simp only [toll,← mul_assoc,show (3:ℝ)*2 = 6 by norm_num,prod_mul_distrib,prod_const,decay,mul_pow]
  rw [← he]
  refine Cable.cost (G:=G) (B:=M) (w:=fun e => toll (2*reserve b) (u e))
    (fun e => ?_) (fun _ => toll_nn (by positivity) _) (fun _ => toll_le (by positivity) (reserve_le hh) _)
    (fun e => ?_) (fun S _ => ?_)
  · unfold G
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact Circle.segment_bound (by positivity) _
  · unfold G M
    rw [← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub_le _ (pairBase x (u e)) _).trans
      ((add_le_add (hc _ hx hxb _) (hn (u e))).trans_eq (by unfold toll;ring))
  refine (hf₂ S).trans (Polymer.prod_cost (fun _ _ => toll_nn (by
    unfold tolerance;exact mul_nonneg (Cable.positive I).le hp.le) _) (fun p _ => ?_))
  have := Cable.positive I
  unfold toll tolerance
  rw [mul_assoc]
  gcongr
  linarith

end Fog
end Plaquette
