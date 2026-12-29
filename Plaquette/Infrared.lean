module

public import Plaquette.HalfCharge
public import Plaquette.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A maximum on a finite set of real potentials proves the full microscopic infrared bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


theorem locate_jump {f : Grid n d → ℝ} {a : Fin n} {x : Grid n d} (h : f (step a x) ≠ f x) :
    ∃ b, 0 < ∑ p, jump a b f p ^ 2 := by
  obtain ⟨⟨z,t⟩,rfl⟩ := (flat a d).symm.surjective x
  change f (step a (cell a z t)) ≠ f (cell a z t) at h
  rw [along] at h
  refine ⟨z+1,sum_pos' (fun _ _ => sq_nonneg _) ⟨(false,t),mem_univ _,?_⟩⟩
  have hh : jump a (z+1) f (false,t) ≠ 0 := by
    simpa [jump,cells,Surface.rim,bank,Crystal.back,ahead] using sub_ne_zero.mpr h
  exact sq_pos_of_ne_zero hh

theorem maximum_principle (F : (Grid n d → ℝ) → ℝ)
    (hc : ∀ v, F (fun _ => v) ≤ 0)
    (hf : ∀ f a b, F f ≤ (F (duplicate a b f false) + F (duplicate a b f true))/2)
    (u : Grid n d → ℝ) : F u ≤ 0 := by
  classical
  let s := Fintype.piFinset (fun _ : Grid n d => univ.image u)
  have hu : u ∈ s := Fintype.mem_piFinset.mpr fun x => mem_image_of_mem _ (mem_univ x)
  obtain ⟨v,hv,hmax⟩ := exists_max_image s F ⟨u,hu⟩
  let t := s.filter fun w => F w = F v
  obtain ⟨f,hf',hmin⟩ := exists_min_image t (fun f => dir f f)
    ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hfs,hfv⟩ := mem_filter.mp hf'
  have hfix (a : Fin n) (x : Grid n d) : f (step a x) = f x := by
    by_contra h
    obtain ⟨b,hb⟩ := locate_jump h
    have hd (r : Bool) : duplicate a b f r ∈ s := by
      refine Fintype.mem_piFinset.mpr fun y => ?_
      obtain ⟨z,hz⟩ := duplicate_value a b f r y
      rw [hz]
      exact Fintype.mem_piFinset.mp hfs z
    have hm (r : Bool) : dir f f ≤ dir (duplicate a b f r) (duplicate a b f r) := by
      refine hmin _ (mem_filter.mpr ⟨hd r,?_⟩)
      have h1 := hmax _ (hd true)
      have h2 := hmax _ (hd false)
      have h3 := hf f a b
      cases r <;> linarith only [h1,h2,h3,hfv]
    linarith only [hb,hm true,hm false,dir_average a b f]
  have he : f = fun _ => f 0 := funext fun x => fixed_dirs f hfix x 0
  exact (hmax u hu).trans (hfv.symm.le.trans (by rw [he]; exact hc _))

def Dominated (Q : (Grid n d → ℝ) → ℝ) (c : ℝ) := ∀ f, Q (lap f) ≤ c * dir f f

theorem infrared {M N : ℕ} (hd : 0 < d) (hn : M + 2*n ≤ 70)
    (he : Even d) {g β : ℝ} (hg : 0 < g) (hβ : 80*N ≤ β) (hM : 0 < M) (hN : 0 < N) :
    Dominated (responseQ hd hn g β N) (chi M N g) := by
  let F (f : Grid n d → ℝ) := responseQ hd hn g β N (lap f) - chi M N g * dir f f
  have hc (v : ℝ) : F (fun _ => v) ≤ 0 := by
    have hz : lap (fun _ : Grid n d => v) = 0 := by funext x; simp [lap,dir,bondAt]
    simp [F,hz,responseQ,ir_zero,dir,bondAt]
  have hf (f : Grid n d → ℝ) (a : Fin n) (b : Cycle d) :
      F f ≤ (F (duplicate a b f false) + F (duplicate a b f true))/2 := by
    have hh := response_fold a b hd hn he hg hβ hM hN (lap_copies a b f)
    unfold F
    rw [dir_average a b f]
    linarith only [hh]
  intro f
  exact sub_nonpos.mp (maximum_principle F hc hf f)


end Crystal
end Plaquette
