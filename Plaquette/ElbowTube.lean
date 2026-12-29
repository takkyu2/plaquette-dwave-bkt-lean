module

public import Plaquette.ElbowDisk
public import Plaquette.ElbowSym
public import Plaquette.ElbowPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform convergence of the pressure derivative for a fixed elbow and two specified copy labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

structure Ready (a b : ℝ) (F : Family n) : Prop where
  data : ∀ X, Inputs (F X)
  locality : Local F
  reversal : ∀ X, Angular.EvenAt (F X)
  sym : Covariant F
  bound : ∀ X, Stem.Pin a b (F X)

theorem Ready.tube (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b) (l : Form) :
    Bough.Tube a (radius b l) (addPaths l F) := by
  have hl : a ≤ b := by linarith [ha.pos]
  have hp := Cable.reserve_pos (ha.trans hl)
  refine ⟨fun t _ => ⟨input l hf.data hf.locality t,even l t hf.reversal,symmetric l t hf.sym⟩,
    poly a l F,radius_pos (ha.trans hl) l,fun A u => (poly_smooth a l F A u).differentiableOn,
    fun t _ => poly_line a l F t,fun z hz => ?_,fun t _ => Cable.coat_input _ (input l hf.data hf.locality t)⟩
  refine Cable.budget ha (by positivity) (Fog.fits ha hb) ?_
  intro A u
  rw [abs_norm]
  refine (poly_bound ha hl hf.bound (mem_ball_zero_iff.mp hz) A u).trans_eq ?_
  simp only [Cable.toll,← mul_assoc,prod_mul_distrib,prod_const,Fog.decay,← mul_pow]
  norm_num

theorem Ready.cost (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b) : Costed a (F ∅) := by
  have hh := radius_pos (ha.trans (show a ≤ b by linarith [ha.pos])) ⟨0,0,false⟩
  simpa only [no_paths] using (hf.tube ha hb ⟨0,0,false⟩).cost (show |(0:ℝ)| < radius b ⟨0,0,false⟩ by simpa)

def signal (a : ℝ) (l : Form) (F : Family n) :=
  deriv (fun t => pressure a (addPaths l F t)) 0

theorem uniform {α : Type} {I : α → Prop} {H : ∀ n, α → Family n}
    (ha : Big a) (hb : 2*a ≤ b)
    (hc : ∀ n d, ∀ s, I s → Coherent (H d s) (H n s))
    (he : ∀ᶠ n in atTop, ∀ s, I s → Ready a b (H n s)) (l : Form) :
    Bough.Uniform I (fun n s => signal a l (H n s)) := by
  refine Bough.derivative_limit (P:=fun n s => addPaths l (H n s)) ha
    (radius_pos (ha.trans (show a ≤ b by linarith [ha.pos])) l) ?_ ?_
  · exact fun n d _ _ s hs t => consistent (hc n d s hs) l t
  filter_upwards [he] with n hn s hs using (hn s hs).tube ha hb l


end Elbow
end Plaquette
