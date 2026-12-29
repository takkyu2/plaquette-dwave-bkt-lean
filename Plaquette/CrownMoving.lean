module

public import Plaquette.CrownTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform bound for moving a spin mean through any time gap. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

def Moves (K : Double J) (ε : ℝ) : Prop :=
  ∀ ⦃s t B U⦄, Simple B → Path K t U → s+t=1 → 0 ≤ s →
    |(waitFor K s * B * U).trace - (B * waitFor K s * U).trace| ≤ ε*(exp K).trace

theorem velocity_pos : 0 < velocity := by norm_num [velocity]

variable [Nonempty J]

theorem Setting.moves (h : Setting t q w r γ)
    (d : ℕ) (he : 0 < ε) (hh : delay (pop J) ≤ ε^(2^d)) :
    Moves (engine J t q γ) ((gapTime d + ε)*velocity) := by
  intro s v B U hb hu hv hs
  apply travel (engine_sym ..) hu hv hs (h.slow hb).op velocity_pos d he
  rw [lie_tr,(engine_sym J t q γ).eq,← neg_one_smul ℝ,rms_scale,abs_neg,abs_one,one_mul]
  exact (h.slow hb.tr).th.trans (mul_le_mul_of_nonneg_left hh velocity_pos.le)

theorem move_filter (he : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∃ (d : ℕ) (u : ℝ), 0 < u ∧ delay m ≤ u^(2^d) ∧
      (gapTime d + u)*velocity ≤ ε := by
  let u := ε/(2*velocity)
  have hv := velocity_pos
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨d,hd⟩ := (gap_tendsto.eventually (gt_mem_nhds hu)).exists
  filter_upwards [shrink_delay.eventually (gt_mem_nhds (pow_pos hu (2^d)))] with m hm
  refine ⟨d,u,hu,hm.le,?_⟩
  apply (mul_le_mul_of_nonneg_right (add_le_add_left hd.le _) hv.le).trans
  dsimp [u];field_simp;linarith

theorem moving (he : 0 < ε) :
    ∃ m₀ : ℝ, ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J], m₀ ≤ pop J →
      ∀ ⦃t q w r γ⦄, Setting t q w r γ → Moves (engine J t q γ) ε := by
  obtain ⟨m₀,hh⟩ := eventually_atTop.1 (move_filter he)
  refine ⟨m₀,?_⟩
  intro J _ _ _ hj t q w r γ h s v B U hb hu hv hs
  obtain ⟨d,u,h0,h1,h2⟩ := hh _ hj
  exact (h.moves d h0 h1 hb hu hv hs).trans
    (mul_le_mul_of_nonneg_right h2 (exp_trace_pos (engine_sym ..)).le)

end Crown
end Plaquette
