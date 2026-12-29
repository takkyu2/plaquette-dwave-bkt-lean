module

public import Plaquette.AirUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A scalar real trace with a bounded holomorphic continuation, and closure under limits. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

def Box (R M : ℝ) (f : ℝ → ℂ) := ∃ F, Ext R f F ∧ Bound R M F

theorem Box.pass (hp : ∀ i, Box R M (p i))
    (hf : ∀ t, |t| < R → Tendsto (fun i => p i t) atTop (𝓝 (f t))) : Box R M f := by
  unfold Box at hp
  choose u hu hb using hp
  obtain ⟨F,hF,ht⟩ := compact hu hb hf
  exact ⟨F,hF,fun z hz => le_of_tendsto (ht _ hz).norm (Eventually.of_forall fun i => hb i z hz)⟩

theorem Box.congr (h : Box R M f) (he : ∀ t, |t| < R → f t = g t) : Box R M g := by
  obtain ⟨F,hf,hb⟩ := h
  exact ⟨F,⟨hf.1,fun t ht => (hf.2 _ ht).trans (he _ ht)⟩,hb⟩

theorem Box.mono (h : Box R M f) (hr : r ≤ R) (hb : M ≤ B) : Box r B f := by
  obtain ⟨F,hf,hm⟩ := h
  have hs : disk r ⊆ disk R := ball_subset_ball hr
  exact ⟨F,⟨hf.1.mono hs,fun _ ht => hf.2 _ (ht.trans_le hr)⟩,fun z hz =>
    (hm z (hs hz)).trans hb⟩

theorem Box.real {t : ℝ} (h : Box R M f) (ht : |t| < R) : ‖f t‖ ≤ M := by
  obtain ⟨F,hf,hm⟩ := h
  rw [← hf.2 _ ht]
  exact hm _ (by simpa [disk, Metric.mem_ball])

theorem Box.const (z : ℂ) : Box R ‖z‖ (fun _ => z) :=
  ⟨fun _ => z,⟨differentiableOn_const _,fun _ _ => rfl⟩,fun _ _ => le_rfl⟩

theorem Box.mul (hf : Box R M f) (hg : Box R B g) :
    Box R (M*B) (fun t => f t * g t) := by
  obtain ⟨F,hf,hb⟩ := hf
  obtain ⟨G,hg,ha⟩ := hg
  refine ⟨fun z => F z * G z,⟨hf.1.mul hg.1,fun t ht => by
    dsimp only;rw [hf.2 _ ht,hg.2 _ ht]⟩,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hb z hz) (ha z hz) (norm_nonneg _) ((norm_nonneg _).trans (hb z hz))

theorem Box.half (hf : Box R M f) (hg : Box R M g) :
    Box R M (fun t => (f t + g t)/2) := by
  obtain ⟨F,hf,hb⟩ := hf
  obtain ⟨G,hg,ha⟩ := hg
  refine ⟨fun z => (F z + G z)/2,⟨(hf.1.add hg.1).div_const _,fun t ht => by
    dsimp only;rw [hf.2 _ ht,hg.2 _ ht]⟩,fun z hz => ?_⟩
  rw [norm_div]
  norm_num
  linarith only [norm_add_le (F z) (G z),hb z hz,ha z hz]

end Air
end Plaquette
