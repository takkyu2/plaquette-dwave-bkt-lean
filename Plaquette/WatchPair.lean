module

public import Plaquette.Watch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Comparing separated electronic insertions to the rotated bounded probes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


/-- A row of occupied slots, with enough room left on the actual Gibbs circle. -/
structure Interior (N m : ℕ) (δ β : ℝ) : Prop where
  mesh : Optic.Mesh m δ
  many : 0 < N
  fit : 80*N+4176 ≤ β/Optic.unit m δ

theorem Interior.le (w : Interior N m δ β) : 80*N ≤ β/Optic.unit m δ := by
  linarith only [w.fit]

theorem Window.inside (w : Window N m δ β) : Interior N m δ β :=
  ⟨w.mesh,w.many,w.fit⟩

variable (w : Interior N m δ β)
include w


theorem right_lag (u v : Fin N) : Surface.lag u v + 4176 ≤ β/Optic.unit m δ :=
  by linarith only [lag_lt u v,w.fit]

theorem thousand : 10^20 ≤ (m:ℝ) := by
  rw [← w.mesh.span]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (w.mesh.step.trans (by norm_num))

omit w in
theorem lag_step {u v : Fin N} (h : u ≠ v) : 80 ≤ Surface.lag u v := by
  have he : 1 ≤ |(v.val:ℝ)-u.val| := by
    rcases lt_or_gt_of_ne h with ht|ht
    · refine le_trans ?_ (le_abs_self _)
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast (show u.val+1 ≤ v.val from ht)
    refine le_trans ?_ (neg_le_abs _)
    rw [neg_sub,le_sub_iff_add_le,add_comm]
    exact_mod_cast (show v.val+1 ≤ u.val from ht)
  rw [Surface.lag]
  linarith only [he]

variable [Nonempty κ] (A : ArrayData κ n d) (F : A.net.Transfer)

theorem watch_bound (g : ℝ) (u v : Fin N) (x y : Grid n d) :
    |A.readings (F.total g) β δ m N u v x y| ≤ (4*(m:ℝ))^6 := by
  by_cases he : u = v
  · subst v
    exact Surface.Bins.reading_contact A.l (F.total_sym g) w.mesh w.le u _ _
      (A.strand_cost x) (A.strand_cost y)
  rw [A.read_pair (F.total_sym g) β w.mesh u v he,pair_scale _ _ _ w.mesh.upos]
  have hs := w.mesh.upos
  have hl := mul_le_mul_of_nonneg_right (lag_step he) hs.le
  have hr := (le_div_iff₀ hs).mp (right_lag w u v)
  have ht : Optic.length m δ = 80*Optic.unit m δ := by rw [Optic.unit];ring
  refine ((held_of_block (A.pairShot_cost w.mesh x)).bound
    (held_of_block (A.pairShot_cost w.mesh y)) (F.total_sym g)
    (by linarith only [ht,hl]) (by linarith only [ht,hr,hs])).trans ?_
  exact (show (10:ℝ)^23*10^23 ≤ (4*10^20)^6 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [thousand w]) 6)


theorem long_pair (hg : 0 < g) (hi : g ≤ 1/10^1000) {u v : Fin N}
    (hfar : 4176 ≤ Surface.lag u v) (x y : Grid n d) :
    |A.readings (F.total g) β δ m N u v x y -
      Time.pair (Optic.unit m δ • F.total g) (β/Optic.unit m δ) (Surface.lag u v)
        (A.adjust g x) (A.adjust g y)| ≤ 1/10^10 := by
  have he : u ≠ v := by rintro rfl;rw [lag_zero] at hfar;norm_num at hfar
  have hs := w.mesh.upos
  have hl := mul_le_mul_of_nonneg_right hfar hs.le
  have hr := (le_div_iff₀ hs).mp (right_lag w u v)
  have ht : Optic.length m δ = 80*Optic.unit m δ := by rw [Optic.unit];ring
  have h₀ := (ArrayData.relax_more hi).trans (by norm_num : ((1:ℝ)/10^120)^4 ≤ 1/10^120)
  rw [A.read_pair (F.total_sym g) β w.mesh u v he,pair_scale _ _ _ hs,pair_scale _ _ _ hs]
  let t := Surface.lag u v * Optic.unit m δ
  have hx := (A.exposure_replace F hg.le h₀ w.mesh x).bound
    (held_of_block (A.pairShot_cost w.mesh y)) (F.total_sym g) (t:=t) (β:=β)
    (by unfold t;linarith only [ht,hl,hs]) (by unfold t;linarith only [ht,hr,hs])
  have hy := (Held.instant (H:=F.total g) (A.east_norm x)).bound
    (A.exposure_replace F hg.le h₀ w.mesh y) (F.total_sym g) (t:=t) (β:=β)
    (by unfold t;linarith only [hl,hs]) (by unfold t;linarith only [hr,hs])
  have hz := (Held.instant (H:=F.total g) (A.adjust_error hg.le x)).bound
    (Held.instant (A.adjust_norm hg.le (h₀.trans (by norm_num)) y)) (F.total_sym g)
    (t:=t) (β:=β) (by unfold t;linarith only [hl,hs]) (by unfold t;linarith only [hr,hs])
  have hk := (Held.instant (H:=F.total g) (A.east_norm x)).bound
    (Held.instant (A.adjust_error hg.le y)) (F.total_sym g)
    (t:=t) (β:=β) (by unfold t;linarith only [hl,hs]) (by unfold t;linarith only [hr,hs])
  change |Time.pair _ _ _ _ (A.exposure (F.total g) m δ y)| ≤ _ at hx
  simp only [t,Time.pair,Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_div,abs_le] at hx hy hz hk ⊢
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,hk.1,hk.2,h₀]

end Fold


end Dimer
end Mol
end Plaquette
