module

public import Plaquette.ReadEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A trajectory contracts to a single scalar times its terminal readout. -/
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
variable {J : ℕ → ℕ} {p : ℝ → State n}

def flowTerm (J : ℕ → ℕ) (p : ℝ → State n) (x : ℝ) (i : ℕ) :=
  read (J i) ((run J p i x).raw (J i))

def rate (J : ℕ → ℕ) (p : ℝ → State n) (x : ℝ) (i : ℕ) :=
  (run J p i x).takeOut (J i) (J (i+1))

theorem telescope {u w : ℕ → ℂ} (he : ∀ i < m, u i = w i * u (i+1)) :
    u 0 = (∏ i ∈ range m, w i) * u m := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ,mul_assoc,← he m (by omega)]; exact ih fun i hi => he i (by omega)

variable {x₀ : ℝ} (g : Rule h b r ρ T U)
    (z : ∀ i < m, Setup n (q x₀) h (J i) (J (i+1)) b r ρ)
    (hv : ∀ i ≤ m, InBand q h r T U J p i x₀)

include g z hv

theorem run_step (hi : a < m) : rate J p x₀ a ≠ 0 ∧
    flowTerm J p x₀ a = rate J p x₀ a * flowTerm J p x₀ (a+1) := by
  have v₀ := hv a hi.le
  obtain ⟨hh,he⟩ := v₀.1.equality (z a hi) (g.fits (z a hi) v₀.2)
  refine ⟨hh,?_⟩
  unfold flowTerm
  rw [run]
  exact read_step he

theorem run_eval : (∏ i ∈ range m, rate J p x₀ i) ≠ 0 ∧
    read (J 0) ((p x₀).raw (J 0)) = (∏ i ∈ range m, rate J p x₀ i) * flowTerm J p x₀ m := by
  exact ⟨prod_ne_zero_iff.mpr fun i hi => (run_step g z hv (mem_range.mp hi)).1,
    telescope (u:=flowTerm J p x₀) fun i hi => (run_step g z hv hi).2⟩

omit g in
theorem run_end (hm : 0 < m) (ht : (run J p m x₀).t = 0) {E : ℝ}
    (he : (side n:ℝ)^2 * width U m ≤ lengthR (J m)^2 * E) (hl : E ≤ 1) :
    ‖flowTerm J p x₀ m - 1‖ ≤ 2*E := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have c := z j (Nat.lt_succ_self _)
  have h₁ := (hv _ le_rfl).1.raw c.pos.le c.small c.wide.fits
  rw [ht,abs_zero,mul_zero,add_zero] at h₁
  exact h₁.final c.pos.le c.one c.wide.fits he hl

end Coarse
end Plaquette
