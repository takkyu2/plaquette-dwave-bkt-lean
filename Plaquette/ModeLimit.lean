module

public import Plaquette.ModeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Remove the dual frequency cutoff at fixed width interpolation and on a fixed torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

open Filter Topology
variable {u : ℕ → ℝ} {e : ℕ → ℕ} {w : Winding}

def infinite (C : Circuit n α) (a : ℝ) (i : ℕ) (f : α → ℝ) (z : ℝ) (I : Flow n) (φ : Face n) :=
  ∑ A ∈ C.list.powerset, ∑ v ∈ grid (Bond n) (Theta.size i),
    ((C.money f A * width a i z v:ℝ) : ℂ) * ∑' m,
        onScale (Theta.root a z) I φ (C.line A + realJ v) 0 m

theorem Draw.first (g : Draw a z u) (ha : Big a) (he : Tendsto e atTop atTop)
    (C : Circuit n α) (f : α → ℝ) (i : ℕ) (I : Flow n) (φ : Face n) :
    Tendsto (fun j => C.run a i (e j) f (u j) I φ) atTop (𝓝 (C.infinite a i f z I φ)) := by
  simp only [expand,batch,infinite]
  refine tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun v _ => ?_
  obtain ⟨F,hF,h⟩ := bound_mode ha.pos I φ (C.line A + realJ v)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((g.width ha i v).const_mul (C.money f A))).mul (grid_limit he hF
      (fun j => h _ (Theta.Width.root_mem ha (g.within j)).1) (g.mode ha _ _ _))

theorem scale_identity (n : ℕ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x y : Site n) (w : Winding) (A : Flow n),
      (∑' j : Height.Sector x y w, sectorPrice (s^2) A j.val) =
      (c:ℂ)* realWeight (s^2) (Height.field x y w) *
        ∑' m, onScale s (Height.field x y w) (offset x y w) A 0 m := by
  obtain ⟨c,hc,h⟩ := gaussian_sector n (sq_pos_of_pos hs)
  refine ⟨c,hc,fun x y w A => ?_⟩
  rw [h]
  congr 1
  symm
  rw [← tsum_subtype_eq_of_support_subset (s := {m : Site n → ℤ | ∑ x, m x = 0})
    (fun m hm => by by_contra h;exact hm (scale_vanish hs _ _ _ _ h))]
  exact tsum_congr (fun m => on_scale hs _ _ _ _ m)

end Circuit

end Seed
end Plaquette
