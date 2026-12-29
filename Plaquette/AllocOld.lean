module

public import Plaquette.RoughMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pay a shifted allocation at the old scale, then weaken the norm. No extension of the potential to a larger square is needed. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

def allocCost (h : ℝ) := 1+3*price2 512 h*rough

theorem alloc_one (h : ℝ) : 1 ≤ allocCost h :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) rough_pos.le)

theorem old_project (g : Good s h j X P M) (z : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1)
    (hx : SmallAt j X o) :
    Good s h j {o} (project (roll j k P) o) (allocCost h*M) := by
  have hn := g.cost.nonneg
  have hb := (span_mono z.scale_lt.le).trans z.fits
  refine ⟨(project_on _ _).mono (Subset.refl _) (room_three _),
    mul_nonneg (zero_le_one.trans (alloc_one _)) hn,?_⟩
  intro T N H
  simp only [project,Test.cross,act_add,act_smul,act_sub,roll]
  have hm := g.cost.amplitude_le z.scale_lt.le hh hx z.fits_moment
  have he {u : Test.Z n} (ha : UnitMode o u) :=
    (unit_cost s hh.le hu hb ha).cost H
  refine (three_price (mul_nonneg (sq_nonneg _) hn) (hm ..) (hm ..) (hm ..)
    (he (mode_basis ..)) (he (mode_basis ..)) (half_diff (he (mode_add ..)) (he (mode_sub ..)))).trans ?_
  have h₀ : price2 (lengthR j) h * dial j ^ 2 = price2 512 h := by
    have := lengthR_pos j
    rw [price2,dial,price2,← mul_pow]
    field_simp
  unfold allocCost
  rw [← h₀]
  unfold price2
  linarith only [mul_nonneg H.nonneg hn]

theorem old_axis (s : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hr : spanR j ≤ side n) (hd : dial j ≤ 1) (k : ℕ) (o : Site n) (i : Bool) :
    Test.Bound s h j {o} (axis k o i) (12*Real.exp 1*dial j^2) := by
  refine (((mode_basis o i).cost hh hu hr hd (mem_singleton_self o) s).scale _).mono ?_
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos ..)]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (factor_one ..))

theorem old_marginal (s : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hr : spanR j ≤ side n) (hd : (t:ℂ) = 0 ∨ dial j ≤ 1) (k : ℕ) (o : Site n) :
    Good s h j {o} (mode k t o) (modePrice j t) := by
  rcases hd with hd | hd
  · simpa [mode,modePrice,hd] using Good.zero s h j {o}
  refine ⟨((marginal_on k o).mono (Subset.refl _) (room_three _)).scale _,?_⟩
  have he (i : Bool) := old_axis s hh hu hr hd k o i
  exact (((he false).add (he true)).mono (show _ ≤ 24*Real.exp 1*dial j^2 by
    linarith)).scale _

end Coarse
end Plaquette
