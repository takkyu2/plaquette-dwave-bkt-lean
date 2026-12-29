module

public import Plaquette.SmallTag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Three probes suffice. The two for polarization enlarge the dipole error by the full scale ratio. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

variable {f : Face n}

def headAt (o : Site n) (f : Face n) := primary o (dipole o f)
def neutralPart (T : Tagged n → ℂ) := fun z => T (0,z)
def barrier (p b : ℝ) := 256*408*(1+p)/b

theorem first_budget (g : Zoom n j k b) (d : AtScale {o} (area j) (lengthR j) 1 f p) :
    AtScale {o} (2*area j+1) (lengthR k) 1 f (p/b) := by
  have he := d.rescale (lengthR_pos j) (lengthR_le g.scale_lt.le)
  rw [g.ratio,← div_eq_inv_mul] at he
  exact he.around (by omega)

theorem boosted (g : Zoom n j k b)
    (d : AtScale {o} (area j) (lengthR j) 1 f p) :
    AtScale {o} (2*area j+1) (lengthR k) 1
      (b • (f-headAt o f)) (406*p/b) := by
  have he := (d.second (lengthR_pos j) (lengthR_le g.scale_lt.le) g.fits_moment).mul b
  have hr : 1 ≤ lengthR j := by unfold lengthR; exact_mod_cast span_pos j
  have hr' := lengthR_pos j
  have hb := g.pos
  have hp := d.nonneg hr'
  rw [abs_of_pos hb,g.ratio,area_length] at he
  apply he.raise
  field_simp
  nlinarith

theorem mix_sum (g : Zoom n j k b)
    (d : AtScale {o} (area j) (lengthR j) 1 f p) :
    AtScale {o} (2*area j+1) (lengthR k) 1 (f+headAt o f) (2*p/b) := by
  have he := d.move (lengthR_pos j) (lengthR_le g.scale_lt.le) g.fits_moment
  rw [g.ratio,← div_eq_inv_mul,← mul_div_assoc] at he
  exact he

theorem barrier_pos (g : Zoom n j k b) (hp : 0 ≤ p) : 0 < barrier p b := by
  have := g.pos
  unfold barrier; positivity

theorem barrier_cost (g : Zoom n j k b) (_hp : 0 ≤ p) :
    256*(2*p/b+406*p/b) ≤ barrier p b := by
  have := g.pos
  unfold barrier; field_simp; linarith

variable {x y : Face n}

theorem original_disk (g : Zoom n j k b) (ho : o ∈ X) (H : Guard s h k X T M)
    (hl : 0 ≤ h) (hu : h ≤ 1)
    (dx : AtScale {o} (area j) (lengthR j) 1 x p)
    (dy : AtScale {o} (area j) (lengthR j) 1 y p) :
    InDisk (ray (neutralPart T) (pack x y)) (barrier p b)⁻¹ (M * Real.exp 1) := by
  have hp := dx.nonneg (lengthR_pos j)
  have := g.pos
  refine H.disk hl hu g.fits g.packed ((first_budget g dx).put ho le_rfl)
    ((first_budget g dy).put ho le_rfl) (barrier_pos g hp) ?_
  unfold barrier; field_simp; linarith

theorem both_disks (g : Zoom n j k b) (ho : o ∈ X) (H : Guard s h k X T M)
    (hl : 0 ≤ h) (hu : h ≤ 1)
    (dx : AtScale {o} (area j) (lengthR j) 1 x p)
    (dy : AtScale {o} (area j) (lengthR j) 1 y p) :
    let u := pack x y; let v := pack (headAt o x) (headAt o y);
    InDisk (ray (neutralPart T) ((u+v)+(b:ℂ) • (u-v))) (barrier p b)⁻¹ (M * Real.exp 1) ∧
    InDisk (ray (neutralPart T) ((u+v)-(b:ℂ) • (u-v))) (barrier p b)⁻¹ (M * Real.exp 1) := by
  have hp := dx.nonneg (lengthR_pos j)
  dsimp only
  rw [← pack_add,← pack_sub,← pack_scale,← pack_add,← pack_sub]
  exact ⟨H.disk hl hu g.fits g.packed
      (((mix_sum g dx).add (boosted g dx)).put ho le_rfl)
      (((mix_sum g dy).add (boosted g dy)).put ho le_rfl)
      (barrier_pos g hp) (barrier_cost g hp),
    H.disk hl hu g.fits g.packed
      (((mix_sum g dx).sub (boosted g dx)).put ho le_rfl)
      (((mix_sum g dy).sub (boosted g dy)).put ho le_rfl)
      (barrier_pos g hp) (barrier_cost g hp)⟩

end Test
end Plaquette
