module

public import Plaquette.AirBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Products of relative comparisons and a nonvanishing common normalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

theorem Pair.mul {p q : ℝ → ℂ} (h : Pair R L B f g) (h' : Pair R M A p q) :
    Pair R (L*M) (B*A) (fun t => f t * p t) (fun t => g t * q t) := by
  obtain ⟨F,G,hf,hg,hh⟩ := h
  obtain ⟨P,Q,hp,hq,hk⟩ := h'
  refine ⟨fun z => F z * P z,fun z => G z * Q z,
    ⟨hf.1.mul hp.1,fun t ht => by dsimp only;rw [hf.2 _ ht,hp.2 _ ht]⟩,
    ⟨hg.1.mul hq.1,fun t ht => by dsimp only;rw [hg.2 _ ht,hq.2 _ ht]⟩,?_⟩
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := hh z hz
  obtain ⟨h₄,h₅,h₆⟩ := hk z hz
  simp only [norm_mul]
  rw [mul_mul_mul_comm L M,mul_mul_mul_comm L M,mul_mul_mul_comm B A]
  exact ⟨mul_le_mul h₁ h₄ (norm_nonneg _) ((norm_nonneg _).trans h₁),
    mul_le_mul h₂ h₅ (norm_nonneg _) ((norm_nonneg _).trans h₂),
    mul_le_mul h₃ h₆ (norm_nonneg _) ((norm_nonneg _).trans h₃)⟩

theorem Pair.restrict (h : Pair R L B f g) (hr : r ≤ R) : Pair r L B f g := by
  obtain ⟨F,G,hf,hg,hh⟩ := h
  have he : disk r ⊆ disk R := ball_subset_ball hr
  exact ⟨F,G,⟨hf.1.mono he,fun _ ht => hf.2 _ (ht.trans_le hr)⟩,
    ⟨hg.1.mono he,fun _ ht => hg.2 _ (ht.trans_le hr)⟩,fun z hz => hh z (he hz)⟩

theorem pair_factor {p : ℝ → ℂ} (hr : 0 < R)
    (hf : Box R M f) (hg : Box R M g) (hp : Box R B p)
    (hc : ∀ t, |t| < R → g t * f t = 1) :
    Pair R (M*M) B f (fun t => p t*f t) := by
  obtain ⟨F,hf,hu⟩ := hf
  obtain ⟨G,hg,hv⟩ := hg
  obtain ⟨P,hp,hw⟩ := hp
  have he : Ext R (fun _ => 1) (fun z => G z*F z) :=
    ⟨hg.1.mul hf.1,fun t ht => by dsimp only;rw [hg.2 _ ht,hf.2 _ ht,hc _ ht]⟩
  have ht := he.unique (G:=fun _ => 1) ⟨differentiableOn_const _,fun _ _ => rfl⟩ hr
  have hk (x y) (hx : x ∈ disk R) (hy : y ∈ disk R) : ‖F x‖ ≤ M*M * ‖F y‖ := by
    have hb := mul_le_mul (hu _ hx) (hv _ hy) (norm_nonneg _) ((norm_nonneg _).trans (hu _ hx))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [← norm_mul,← norm_mul,mul_assoc,show G y * F y = 1 from ht hy,mul_one]
  exact ⟨F,fun z => P z * F z,hf,⟨hp.1.mul hf.1,fun t h => by
    dsimp only;rw [hp.2 _ h,hf.2 _ h]⟩,fun z hz =>
    ⟨hk _ _ (mem_ball_self hr) hz,hk _ _ hz (mem_ball_self hr),
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hw z hz) (norm_nonneg _))⟩⟩

end Air
end Plaquette
