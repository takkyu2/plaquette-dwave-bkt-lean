module

public import Plaquette.WireLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparison along the actual Hodge background, using only the bandwidth at the last scale. -/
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


open Harmonic Background
variable {u : Winding}

theorem Debit.clean (g : Debit D s h b r E V W C) (ha : D.lossZone = 0) :
    Debit D s h b r E V W 0 := {g with log := by rw [ha]; ring_nf; exact le_rfl}

theorem schedule_mono (z : ∀ i < m, Setup n s h (J i) (J (i+1)) b r ρ)
    (hi : i₀ ≤ m) : J i₀ ≤ J m := by
  induction m with
  | zero => exact le_of_eq (congrArg J (by omega))
  | succ m ih =>
    rcases hi.eq_or_lt with h|h
    · rw [h]
    exact (ih (fun i hi => z i (by omega)) (by omega)).trans (z m (by omega)).wide.scale_lt.le

theorem wire_pairing (z : ∀ i < m, Setup n s h (J i) (J (i+1)) b r ρ)
    (hs : 0 < s) (he : 1/10000 ≤ s*(h/2)) (hb : shortBand n (J m) u)
    (d₁ : Debit (wireData x y u) s h B r M W V C₀)
    (d₂ : Debit (wireData x y u) s h b r (U+multiplierCost*T) V (V/2) C)
    (g : Sized s (h/2) 0 r G W) (ha : (wireData x y u).Matches s 0 F G) :
    Pairing (wireData x y u) s h B r M b T U W V C₀ C J m F G where
  radius := by change 1 ≤ reachFactor; decide
  start := d₁
  rule := d₂
  first := wire_lift _ _ (hb.mono (Nat.zero_le _)) hs he
  lifts i hi := wire_lift _ _ (hb.mono (schedule_mono z hi.le)) hs he
  initial := g
  relation := ha

theorem Pairing.clean (d : Pairing (wireData x x u) s h B r M b T U W V C₀ C J m F G) :
    Pairing (wireData x x u) s h B r M b T U W V 0 0 J m F G :=
  {d with start := d.start.clean (wire_clean x u), rule := d.rule.clean (wire_clean x u)}

end Coarse
end Plaquette
