module

public import Plaquette.WakeClosed
public import Plaquette.WakeOpen
public import Plaquette.WakeMove
public import Plaquette.SillFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exchange-scale flatness at fixed density and in the grand-canonical window. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Square Alcove
set_option synthInstance.maxSize 4096
variable {r m q u : ℕ} {U d g lam μ β : ℝ} {l : Local.Levels}
    {c : Cell (Orb r m) (Inside r m q) (Channel m q)}

open Filter Topology

theorem direct (ht : β ≤ 2097152) (hl : |lam| ≤ 11/10) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hb : β*g^2 ≤ threshold r m q) (μ : ℝ) (U d : ℝ) :
    hot (β * budget (model r m q U d g lam μ)) := by
  have hb' := mul_nonneg hβ (sq_nonneg g)
  obtain ⟨h₁,h₂⟩ := small_scale hb hb'
  have hv := mul_le_mul_of_nonneg_left (budget_vs_size r m q U d μ hl hg) hβ
  have hm := mul_le_mul ht h₂ (mul_nonneg hb' (sq_nonneg _)) (by norm_num)
  unfold hot
  nlinarith [sq_nonneg (β*g*sizeCost r m q - 1)]

theorem fixed (h : Local.Matches l U d) (hl : |lam| ≤ 11/10) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hb : β*g^2 ≤ threshold r m q) (μ : ℝ) :
    ∀ᶠ n in atTop, ∀ u : ℕ, Band n r m u → valid (Modes n r m) (some u) →
      Quiet (model r m q U d g lam μ) n (some u) β := by
  filter_upwards [enough_boxes (model r m q U d g lam (crossAt l)) β] with n hn u hu hk
  rcases le_total β 2097152 with ht|ht
  · exact elementary _ hk hβ (direct ht hl hg hβ hb μ U d)
  have he : Bank.Offset (model r m q U d g lam (crossAt l)) (model r m q U d g lam μ)
      (μ-crossAt l) := offset_model r m q U d g lam (crossAt l) μ
  intro θ w a x s hp hd
  exact offset he (canonical h (mild ht hg hl hb) rfl hn hk hu) hp hd

theorem open_window {γ : ℝ} (h : Local.Matches l U d) (hl : |lam| ≤ 11/10)
    (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hb : β*g^2 ≤ threshold r m q)
    (n : ℕ) :
    Quiet (model r m q U d g lam (Local.potential l U d g γ)) n none β := by
  obtain ⟨h₁,h₂⟩ := small_scale hb (mul_nonneg hβ (sq_nonneg g))
  rcases le_total β 2097152 with ht|ht
  · exact elementary _ (Bank.full_ok _) hβ (direct ht hl hg hβ hb _ _ _)
  have hg' : g ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg g)]
  intro θ w a x s hp hd
  refine grand h hβ ?_ rfl n hp hd
  have he := energy_scale h r m q hl hγ hg hg' hβ hb
  have hf := (small_scale (le_refl (threshold r m q)) (threshold_pos r m q).le).2
  have hm := he.trans hf
  have hl' := large_time ht
  unfold payment Local.gap
  unfold Local.gap at hl'
  linarith

end Wake
end Plaquette
