module

public import Plaquette.CanopyCopy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The finite maximum principle with a vector of potentials. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


theorem maximum (F : Field B n d → ℝ) {A : ℝ} (hc : ∀ c : B → ℝ, F (fun i _ => c i) ≤ A)
    (hf : ∀ f a b, F f ≤ (F (copy a b f false) + F (copy a b f true))/2)
    (u : Field B n d) : F u ≤ A := by
  classical
  let s := Fintype.piFinset (fun i : B => Fintype.piFinset
    (fun _ : Grid n d => univ.image (u i)))
  have hu : u ∈ s := Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr
    fun x => mem_image_of_mem _ (mem_univ x)
  obtain ⟨v,hv,hmax⟩ := exists_max_image s F ⟨u,hu⟩
  let t := s.filter fun w => F w = F v
  obtain ⟨f,hf',hmin⟩ := exists_min_image t energy ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hfs,hfv⟩ := mem_filter.mp hf'
  have hfix (i : B) (a : Fin n) (x : Grid n d) : f i (step a x) = f i x := by
    by_contra h
    obtain ⟨b,hb⟩ := gap_pos h
    have hd (r : Bool) : copy a b f r ∈ s := by
      refine Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mpr fun y => ?_
      obtain ⟨z,hz⟩ := duplicate_value a b (f j) r y
      dsimp only [copy]
      rw [hz]
      exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hfs j) z
    have hm (r : Bool) : energy f ≤ energy (copy a b f r) := by
      refine hmin _ (mem_filter.mpr ⟨hd r,?_⟩)
      have h1 := hmax _ (hd true)
      have h2 := hmax _ (hd false)
      have h3 := hf f a b
      cases r <;> linarith only [h1,h2,h3,hfv]
    linarith only [hb,hm true,hm false,doubled a b f]
  have he : f = fun i _ => f i 0 := funext fun i => funext fun x => fixed_dirs _ (hfix i) x 0
  exact (hmax u hu).trans (hfv.symm.le.trans (by rw [he]; exact hc _))

end Canopy
end Crystal
end Plaquette
