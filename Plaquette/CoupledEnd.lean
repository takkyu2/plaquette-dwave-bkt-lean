module

public import Plaquette.Coupled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite-volume comparison after shooting, with vanishing error in the absence of marked points. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {E V W C δ : ℝ} {D : Background n} {G : Batch n} {J : ℕ → ℕ}
    {p : ℝ → State n} {x₀ : ℝ}
variable {M B A C₀ : ℝ} {P₀ : ℝ → Batch n}

theorem near_nonzero {u : ℂ} (ht : ‖u-1‖ ≤ 1/50) : u ≠ 0 := by
  intro he; rw [he] at ht; norm_num at ht

theorem log_ratio {l v u : ℂ} (hl : ‖l‖ ≤ 1/50) (hv : ‖v-1‖ ≤ 1/50)
    (hu : ‖u-1‖ ≤ 1/50) : ‖Complex.exp l * v / u - 1‖ ≤ 1/10 := by
  have ht := Scale.near_one hl hv hu
  simpa only [Scale.factor,add_sub_cancel] using ht

theorem exact_ratio {v u : ℂ} (hv : ‖v-1‖ ≤ 2*E)
    (hu : ‖u-1‖ ≤ 2*E) (he : E ≤ 1/100) : ‖v/u - 1‖ ≤ 5*E := by
  have ht := norm_sub_norm_le (1:ℂ) u
  rw [norm_one,norm_sub_rev] at ht
  have hp : 0 < ‖u‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp hp),norm_div,div_le_iff₀ hp]
  have hn : 0 ≤ E := by linarith [norm_nonneg (u-1)]
  have hh : 4/5 ≤ ‖u‖ := by linarith
  calc
    _ ≤ ‖v-1‖ + ‖u-1‖ := by simpa using norm_sub_le (v-1) (u-1)
    _ ≤ 5*E*(4/5) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

variable (w : Program q h B r A M b ρ T U J P₀ l₀ u₀ m)
    (a₀ : Selected q h r T U J P₀ l₀ u₀ m x₀)
    (d₀ : Pairing D (q x₀) h B r M b T U W V C₀ C J m (P₀ x₀) G)


variable (hu : ends n (J m) m U E) (hv : ends n (J m) m V E) (he : E ≤ 1/100)

include w a₀ hu he

theorem Program.nonzero : read 0 (P₀ x₀) ≠ 0 := by
  obtain ⟨hn,u,h₁,h₂⟩ := w.clear a₀ hu (by linarith)
  rw [h₂]
  exact mul_ne_zero hn (near_nonzero (by linarith))

include d₀ hv

theorem Program.factor :
    ∃ l v u : ℂ, ‖l‖ ≤ C₀+2*C ∧ ‖v-1‖ ≤ 2*E ∧ ‖u-1‖ ≤ 2*E ∧
      read 0 G / read 0 (P₀ x₀) = Complex.exp l * v / u := by
  obtain ⟨hn,u,h₁,h₂⟩ := w.clear a₀ hu (by linarith)
  obtain ⟨l,v,h₃,h₄,h₅⟩ := w.biased a₀ d₀ hv (by linarith)
  exact ⟨l,v,u,h₃,h₄,h₁,by
    rw [h₂,h₅,mul_comm _ (bill J P₀ x₀ m),mul_assoc,mul_div_mul_left _ _ hn]⟩

theorem Program.ratio (hh : C₀+2*C ≤ 1/50) :
    ‖read 0 G / read 0 (P₀ x₀) - 1‖ ≤ 1/10 := by
  obtain ⟨l,v,u,h₁,h₂,h₃,h₄⟩ := w.factor a₀ d₀ hu hv he
  rw [h₄]
  exact log_ratio (h₁.trans hh) (by linarith) (by linarith)

theorem Program.clean (hh : C₀+2*C = 0) :
    ‖read 0 G / read 0 (P₀ x₀) - 1‖ ≤ 5*E := by
  obtain ⟨l,v,u,h₁,h₂,h₃,h₄⟩ := w.factor a₀ d₀ hu hv he
  have hz : l = 0 := norm_eq_zero.mp ((h₁.trans hh.le).antisymm (norm_nonneg _))
  rw [h₄,hz,Complex.exp_zero,one_mul]
  exact exact_ratio h₂ h₃ he

end Coarse
end Plaquette
