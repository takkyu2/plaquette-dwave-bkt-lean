module

public import Plaquette.PulsePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Packets for two coordinate directions and their sum have cost of order the inverse squared length. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}


def UnitMode (o : Site n) (U : Z n) :=
  ∃ x : Face n, U = pack x 0 ∧ ∀ j, AtScale {o} 1 (lengthR j) 1 x (2/lengthR j)

theorem mode_basis (o : Site n) (i : Bool) : UnitMode o (basis o i) := by
  refine ⟨central o i,rfl,fun j => (central_size _ o i).raise ?_⟩
  rw [← one_div]
  exact div_le_div_of_nonneg_right (by norm_num) (lengthR_pos j).le

theorem mode_add (o : Site n) (i t : Bool) : UnitMode o (basis o i + basis o t) := by
  refine ⟨central o i + central o t,by rw [basis,basis,← pack_add,add_zero],fun j => ?_⟩
  rw [show 2/lengthR j=(lengthR j)⁻¹+(lengthR j)⁻¹ by ring]
  exact (central_size _ o i).add (central_size _ o t)

def dial (k : ℕ) := 512/lengthR k

theorem dial_pos (k : ℕ) : 0 < dial k := div_pos (by norm_num) (lengthR_pos k)

theorem one_length (k : ℕ) : 1 ≤ lengthR k := by
  unfold lengthR; exact_mod_cast (show 1 ≤ spanR k from span_pos k)

theorem Zoom.dial_le (g : Zoom n j k b) : dial k ≤ 1 := by
  rw [dial,div_le_one (lengthR_pos k),g.step]
  exact le_trans (by linarith [g.large] : (512:ℝ) ≤ b)
    (le_mul_of_one_le_right g.pos.le (one_length j))

variable {U : Z n}

theorem UnitMode.disk (u : UnitMode o U) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hr : spanR k ≤ side n) (hx : o ∈ X) (H : Guard s h k X T M) :
    InDisk (ray (neutralPart T) U) (dial k)⁻¹ (M*Real.exp 1) := by
  obtain ⟨x,rfl,he⟩ := u
  have hy := (he k).mono (singleton_subset_iff.mpr hx) le_rfl le_rfl
  exact H.disk hh hu hr (by unfold margin; have := span_pos k; omega) hy
    (.raise .null (hy.nonneg (lengthR_pos k))) (dial_pos k) (by unfold dial; apply le_of_eq; ring)

theorem UnitMode.cost (u : UnitMode o U) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hr : spanR k ≤ side n) (hd : dial k ≤ 1) (hx : o ∈ X) (s : ℝ) :
    Bound s h k X (pulse U) (12*Real.exp 1*dial k^2) := by
  refine ⟨by positivity,?_⟩
  intro T M H
  exact (pulse_le H.origin (dial_pos k) hd (u.disk hh hu hr hx H)).trans_eq (by ring)

theorem UnitMode.third (u : UnitMode o U) (g : Zoom n j k b)
    (hh : 0 ≤ h) (hu : h ≤ 1) (hx : o ∈ X) (H : Guard s h k X T M) :
    ‖act (pulse U) T - curve (neutralPart T) U‖ ≤ 8*(M*Real.exp 1)*dial k^3 :=
  pulse_price H.origin (dial_pos k) g.dial_le (u.disk hh hu g.fits hx H)
end Test
end Plaquette
