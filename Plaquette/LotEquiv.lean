module

public import Plaquette.SpinTick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The orientation average is invariant under the full spatial and charge symmetry group. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height
variable {u v t : Current n} {F H : Errors n} {N : ℕ}

open Seed.Pool Coarse
variable (σ : Picture n)

theorem carry_all (A : Part n) (N : ℕ) :
    box (carry σ A) N = (rotate σ).finsetCongr (box A N) := by
  ext u
  obtain ⟨v,rfl⟩ := (rotate σ).surjective u
  rw [pass_mem,carry_box]

theorem carry_stains (j : Current n) :
    stains (rotate σ j) = carry σ (stains j) := by
  ext e
  obtain ⟨f,rfl⟩ := (onBond σ).surjective e
  rw [stain_iff,rotate_at,carry,pass_mem,stain_iff]
  cases direction σ f.2 <;> simp [Coarse.signed]

theorem carry_clear (A : Part n) : Clear (carry σ A) ↔ Clear A := by
  unfold Clear
  rw [(carry σ).surjective.forall]
  refine forall_congr' fun T => ?_
  have hh : carry σ T ⊆ carry σ A ↔ T ⊆ A := map_subset_map
  have hc : (carry σ T).card = T.card := card_map _
  rw [hh,hc,carry,(carry_link σ).linked]

theorem carry_tick (hk : k ∈ box A 1) : tick (rotate σ k) = tick k := by
  have he := (carry_box σ _ _).mpr hk
  simp only [tick,good_iff he,good_iff hk]
  simp only [carry_stains,carry_clear,rotate_real,turn_exact]

theorem carry_share (hk : k ∈ box A 1) :
    share (carry σ A) (rotate σ k) = share A k := by
  rw [share,carry_tick σ hk,pile,carry_all,pass_sum,share,pile]
  refine congrArg (_/·) (sum_congr rfl fun v hv => ?_)
  simp [point,carry_stains,carry_tick σ hv]


end Veil
end Plaquette
