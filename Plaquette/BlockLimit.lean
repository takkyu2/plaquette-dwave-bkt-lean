module

public import Plaquette.Dilute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Limit of the reflection expansion at fixed volume and fixed inverse temperature. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


variable {C α : Type} [Fintype C] [DecidableEq C]


def subdivide (n : ℕ) (l : List α) := l.flatMap (List.replicate n)

namespace Slice
variable (a : Slice C κ α) (P : Sq κ) (o : ι → ℕ) (A B : ι → α → Sq κ)

def runPair : List α → PairTable (κ × κ) ι
  | [] => startPair (κ × κ) ι
  | u::l => integrate ((a.speed P A B u).operator o) (runPair l)

def meshKernel (l : List α) (n : ℕ) :=
  (a.dilute (dt n)).kernel P o (markScale A (dt n)) (markScale B (dt n)) (subdivide n l)

variable [Nonempty κ] (h : Graded a P) (hx : ∀ i u, Grade P (A i u) (-1))

include h hx in
theorem converge (l : List α) :
    Tendsto (a.meshKernel P o A B l) atTop (𝓝 (a.runPair P o A B l)) := by
  induction l with
  | nil =>
    unfold meshKernel subdivide
    simp only [List.flatMap_nil,kernel_nil,runPair]
    exact tendsto_const_nhds
  | cons u l ih =>
    rw [runPair]
    have he := step_limit ((a.speed P A B u).operator o) ((a.quad P A B u).operator o) ih
    refine he.congr' (Filter.Eventually.of_forall fun n => ?_)
    exact (a.append_n P A B u o h hx (by unfold dt; positivity) (subdivide n l) n).symm

def coefficient (l : List α) (s : Fock ι) (n : ℕ) :=
  (a.dilute (dt n)).vector o (markScale A (dt n)) (subdivide n l) s

include h hx in
theorem trace_limit (l : List α) (s t : Fock ι) (he : Even (s.card+t.card)) :
    Tendsto (fun n => turn s * (a.coefficient o A l s n ⬝ᵥ a.coefficient o B l t n))
      atTop (𝓝 ((a.runPair P o A B l s t).trace)) := by
  have hh := ((a.converge P o A B h hx l).apply_nhds s).apply_nhds t
  have hc : Continuous (fun X : Sq (κ × κ) => X.trace) := continuous_id.matrix_trace
  exact ((hc.tendsto _).comp hh).congr' (Filter.Eventually.of_forall fun n =>
    (a.dilute (dt n)).gram_trace P o (markScale A (dt n)) (markScale B (dt n))
      h.square (subdivide n l) s t he)

end Slice

end Surface
end Plaquette
