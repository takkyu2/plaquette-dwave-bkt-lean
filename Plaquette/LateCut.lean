module

public import Plaquette.CutDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An arbitrarily small error at the terminal scale with fixed model, test radius and scale factor. -/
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

open Harmonic Background Filter Topology
variable {u : Winding} {f : ℕ}

theorem late_end (u : Winding) (d : ℕ) (U : ℝ) (he : 0 < E) :
    ∀ᶠ m : ℕ in atTop, (belt u*lengthR d)^2 * width U m ≤ E := by
  have ht : Tendsto (fun m : ℕ => (belt u*lengthR d)^2 * width U m) atTop (𝓝 0) := by
    simpa only [width,mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul U).const_mul ((belt u*lengthR d)^2)
  exact (ht.eventually (gt_mem_nhds he)).mono fun _ h => h.le

theorem calibrated (hd : 4003 ≤ lengthR d) (u : Winding) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (he : 0 < E) :
    ∀ᶠ n : ℕ in atTop, ∃ m, Calibrated n d m u U V E := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℕ)).and
    ((late_end u d U he).and (late_end u d V he)))
  obtain ⟨n₀,hn⟩ := exists_nat_gt (belt u*lengthR (levels d a))
  filter_upwards [eventually_ge_atTop n₀] with n h
  have hb : below n d u a := hn.le.trans (by
    exact_mod_cast show n₀ ≤ side n by unfold side;omega)
  obtain ⟨m,hm,hc,hl⟩ := last_below hd hb
  obtain ⟨h₁,h₂,h₃⟩ := ha m hm
  exact ⟨m,h₁,hc.comply.1,hc.comply.2,close_ends hl h₂ hU,close_ends hl h₃ hV⟩

end Coarse
end Plaquette
