module

public import Plaquette.StemDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Holomorphic pressure control and convergence of the averaged response to a fixed length path field. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

structure Ready (a b : ℝ) (F : Errors n) : Prop where
  data : Inputs F
  reversal : Angular.EvenAt F
  sym : Cable.Symmetric F
  bound : Pin a b F

theorem Ready.tube (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b) (D : ℕ) :
    Bough.Tube a (radius b D) (addPaths D F) := by
  have hl : a ≤ b := by linarith [ha.pos]
  have hp := Cable.reserve_pos (ha.trans hl)
  refine ⟨fun t _ => ⟨input D hf.data t,even D t hf.reversal,symmetric D t hf.sym⟩,
    poly a D F,radius_pos (ha.trans hl) D,fun A u => (poly_smooth a D F A u).differentiableOn,
    fun t _ => poly_line a D F t,fun z hz => ?_,fun t _ => Cable.coat_input _ (input D hf.data t)⟩
  refine Cable.budget ha (by positivity) (Fog.fits ha hb) ?_
  intro A u
  rw [abs_norm]
  refine (poly_bound ha hl hf.bound (mem_ball_zero_iff.mp hz) A u).trans_eq ?_
  simp only [Cable.toll,← mul_assoc,prod_mul_distrib,prod_const,Fog.decay,← mul_pow]
  norm_num

theorem Ready.cost (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b) : Costed a F := by
  have hh := radius_pos (ha.trans (show a ≤ b by linarith [ha.pos])) 0
  simpa only [no_paths] using (hf.tube ha hb 0).cost (show |(0:ℝ)| < radius b 0 by simpa)

def signal (a : ℝ) (D : ℕ) (F : Errors n) :=
  deriv (fun t => pressure a (addPaths D F t)) 0

theorem uniform {α : Type} {I : α → Prop} {H : ∀ n, α → Errors n}
    (ha : Big a) (hb : 2*a ≤ b)
    (hc : ∀ n d, ∀ s, I s → Consistent (H d s) (H n s))
    (he : ∀ᶠ n in atTop, ∀ s, I s → Ready a b (H n s)) (D : ℕ) :
    Bough.Uniform I (fun n s => signal a D (H n s)) := by
  refine Bough.derivative_limit (P:=fun n s => addPaths D (H n s)) ha
    (radius_pos (ha.trans (show a ≤ b by linarith [ha.pos])) D) ?_ ?_
  · exact fun n d _ _ s hs t => consistent (hc n d s hs) D t
  filter_upwards [he] with n hn s hs using (hn s hs).tube ha hb D

theorem converges {H : ∀ n, Errors n} (ha : Big a) (hb : 2*a ≤ b)
    (hc : ∀ n d, Consistent (H d) (H n))
    (he : ∀ᶠ n in atTop, Ready a b (H n)) (D : ℕ) :
    ∃ z, Tendsto (fun n => signal a D (H n)) atTop (𝓝 z) :=
  (uniform (I:=fun _ : Unit => True) (H:=fun n _ => H n) ha hb
    (fun n d _ _ => hc n d) (he.mono (fun _ h _ _ => h)) D).exists_limit (s:=()) trivial

end Stem
end Plaquette
