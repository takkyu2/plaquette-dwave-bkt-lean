module

public import Plaquette.TideSignal
public import Plaquette.RoseMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Reusing the single-clock mean for every block of a long thermal circle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}
open Rose
variable {Z : ℝ} {G : J → Duo κ α} {e g : I ↪ J}

open Crystal
variable {S : Type} {d : ℕ} {φ : Form J} {V : S → Planes J d}
    {U : Planes I d} {E : I → I → Sq κ} {f : S → (I ↪ J)}

open Lattice.Time (heat heat_zero heat_add heat_tr)
variable {K : Sq κ} {D : α → ℝ} {w : γ → ℝ}
    {A : I → Duo κ γ} {v : List γ}

variable {R : ℕ} {x : Fin R → γ → α} {p : List α} {a : Fin R → (I ↪ J)}

omit [DecidableEq I] in
theorem restrict_act (e : I ↪ J) (u : Line I) (v : Line J) (he : ∀ i, v (e i) = u i)
    (ho : ∀ j, (∀ i, e i ≠ j) → v j = 0) : act v = smear e u := by
  rw [act_eq,smear,← Finset.sum_subset (subset_univ (univ.map e)) (by
    intro j _ hn
    rw [ho j (fun i hi => hn (Finset.mem_map.mpr ⟨i,mem_univ _,hi⟩)),zero_smul])]
  simp only [sum_map,he]

variable {q : List γ} [Nonempty κ]

theorem Series.mean (h : Series G D l A w v a x p) (K : Sq κ) (Z : ℝ)
    (ht : (l.map D).sum = ((q ++ v).map w).sum) (hq : Off A q)
    (s : Fin R) (u t : Line I) :
    obs (stage K D) l G Z (smear (a s) u * smear (a s) t) =
      obs (stage K w) (q ++ v) A Z (act u * act t) := by
  have hx (y : Line I) : act y = smear (Function.Embedding.refl I) y := rfl
  rw [hx u,hx t,smear_mul,smear_mul]
  simp only [weigh,map_sum,map_smul,h.one K Z ht hq,mark_one (stage K w),Function.Embedding.refl_apply]

end Tide
end Surface
end Plaquette
