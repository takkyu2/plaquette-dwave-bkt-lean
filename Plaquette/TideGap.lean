module

public import Plaquette.TideSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The two complementary unmarked arcs yield the required Gram matrices. -/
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

variable (traceData : Series G D l A w v a x p)

include traceData
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype κ] [DecidableEq κ] in
theorem Series.gaps {s t : Fin R} (h : s < t) :
    ∃ b c d, Divided G l (a s) (a t) (v.map (x s)) (v.map (x t)) b c d := by
  obtain ⟨b,c,d,he,hb,hc,ht,hu,hv⟩ := between h
  refine ⟨p ++ series x v b,series x v c,series x v d,traceData.diff s t h.ne,
    ?_, (traceData.gap s).append (traceData.off hb),?_,?_,traceData.off hu,traceData.off hv⟩
  · simp [traceData.order,he,series]
  · simpa [series] using traceData.off hc
  · simpa [series] using (traceData.gap t).append (traceData.off ht)

theorem Series.interval [Nonempty κ] (hk : K.IsSymm) (Z : ℝ) {s t : Fin R} (h : s < t) :
    ∃ M N, Interval (obs (stage K D) l G Z) (a s) (a t) (entry (stage K w) v A) Z M N := by
  obtain ⟨b,c,d,he⟩ := traceData.gaps h
  obtain ⟨M,hm⟩ := root hk (c.map D).sum
  obtain ⟨N,hn⟩ := root hk ((d.map D).sum + (b.map D).sum)
  refine ⟨M,N,?_⟩
  intro i j i' j'
  rw [he.factor,slide K _ (traceData.time s) (traceData.mark s),slide K _ (traceData.time t) (traceData.mark t),
    bare,bare,bare,← heat_add,hm,hn]

def Series.sign [Nonempty κ] (hk : K.IsSymm) (hz : 0 < Z)
    {ρ : γ → γ} (hc : Clock (stage K w) v ρ)
    {V : Fin R → Planes J d} (hf : Transport V a U)
    (h0 : ∀ i, Parity ρ A (U i false) (-1)) (h1 : ∀ i, Parity ρ A (U i true) 1) :
    Positive (obs (stage K D) l G Z) V :=
  positive hf (fun _ _ h => traceData.interval hk Z h) (current_tr hc h0 h1) hz

end Tide
end Surface
end Plaquette
