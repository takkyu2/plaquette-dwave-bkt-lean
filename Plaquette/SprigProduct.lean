module

public import Plaquette.SprigAdvance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Telescoping leaves an explicit bounded terminal quotient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}


theorem evolved (g : evolve D s h J p G m) :
    read (J 0) G = (∏ i ∈ range m, (stage D s h J p G i).amount (J i) (J (i+1))) *
      read (J m) (packets D s h J p G m) :=
  telescope (u:=fun i => read (J i) (packets D s h J p G i)) fun i hi => (g i hi).readout

theorem base (J : ℕ → ℕ) (P₀ : ℝ → Batch n) (x₀ : ℝ) (m : ℕ) :
    (∏ i ∈ range (m+1), (rootPlan (times J) (roots J P₀ x₀) i).amount
      (times J i) (times J (i+1))) = bill J P₀ x₀ m := by
  rw [prod_range_succ',mul_comm]
  rfl

def finalValue (D : Background n) (s h : ℝ) (J : ℕ → ℕ) (p : ℕ → State n)
    (G : Batch n) (m : ℕ) := read (J m) (packets D s h J p G m)

theorem expression (g : evolve D s h (times J) (roots J P₀ x₀) G (m+1))
    {z : ℂ} (hz : read 0 (P₀ x₀) = bill J P₀ x₀ m * z) :
    read 0 G / read 0 (P₀ x₀) =
    (∏ i ∈ range (m+1), factor D s h (times J) (roots J P₀ x₀) G i) *
      (finalValue D s h (times J) (roots J P₀ x₀) G (m+1) / z) := by
  unfold factor Canopy.rate finalValue
  rw [prod_div_distrib,base,div_mul_div_comm,← evolved g,hz]
  rfl

variable (w : Program q h B r A M b ρ T U J P₀ l₀ u₀ m)
    (a₀ : Selected q h r T U J P₀ l₀ u₀ m x₀)
    (d₀ : Pairing D (q x₀) h B r M b T U W V C₀ C J m (P₀ x₀) G)

include w a₀ d₀

theorem remainder (he : ends n (J m) m V E) (hl : E ≤ 1) :
    ‖finalValue D (q x₀) h (times J) (roots J P₀ x₀) G (m+1)-1‖ ≤ 2*E := by
  have hf := (ready w a₀ d₀ le_rfl).1
  obtain ⟨j,hu⟩ := Nat.exists_eq_succ_of_ne_zero w.depth.ne'
  have hh : j < m := by omega
  have c := w.steps _ a₀.mem j hh
  exact hf.final (by linarith [c.pos]) c.one (by rw [hu];exact c.wide.fits) he hl

end Sprig
end Coarse
end Plaquette
