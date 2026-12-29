module

public import Plaquette.FoldWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Reflection and the quadratic cost of changing both faces of the microscopic ensemble. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


open Plaquette.Lattice Plaquette.Lattice.Time Local
variable {α : Type} [DecidableEq α]


variable {C I J B : Type} [Fintype C] [DecidableEq C] [Fintype I] [Fintype J]
    [Fintype B] [DecidableEq B] {M N : ℕ}

omit [DecidableEq α] in
theorem reflect_response [Nonempty κ] (a : Slice C κ α) (l : List α)
    (D : I → Duo κ α) (u v : I → ℝ) (P : Sq κ)
    (hg : Graded a P) (hd : ∀ i, OddD P (D i)) :
    a.responseForm l D u v P = a.responseForm l D v u P := by
  have he (m : ℕ) : (a.fullGerm l D u m).gram (a.fullGerm l D v m) =
      (a.fullGerm l D v m).gram (a.fullGerm l D u m) := by
    rw [Germ.gram,Germ.gram,dotProduct_comm,dotProduct_comm (a.fullGerm l D u m).val,
      dotProduct_comm (a.fullGerm l D u m).first,add_comm (_ ⬝ᵥ _) (_ ⬝ᵥ _)]
  exact tendsto_nhds_unique
    ((a.converge_gram l D u v P hg hd).congr' (Eventually.of_forall he))
    (a.converge_gram l D v u P hg hd)

variable {e : ι ⊕ ι ≃ κ} {r : Signs ι} {p : Bool → I → J}
    {σ : I → Fin M → Orb → ι} {τ : J → Fin M → Orb → κ}
    {a : Slice C (Fock ι) (Clock N)} {H : Op κ} {β g : ℝ}

structure Panel (p : Bool → I → J) (s : B → I) (f l r : J → ℝ) (w : B → ℝ) : Prop where
  sameL : l ∘ p false = l ∘ p true
  sameR : r ∘ p true = r ∘ p false
  face : ∃ h, SameSum s h w ∧ f ∘ p false = l ∘ p false + h ∧
    f ∘ p true = r ∘ p true - h

theorem Mount.turn (h : Mount e r p σ τ)
    (hh : ∀ u, thermal H β u = (port e r).push (a.rate u)) (hg : Graded a (Mirror.parity ι))
    (f v : J → ℝ) (h₁ : f ∘ p false = v ∘ p true) (h₂ : f ∘ p true = v ∘ p false) :
    irForm H β τ N f = irForm H β τ N v := by
  rw [irForm,irForm,h.physical_eq hh,h.physical_eq hh,h₁,h₂,
    reflect_response _ _ _ _ _ _ hg (code_odd _)]

theorem Mount.fold (h : Mount e r p σ τ)
    (hh : ∀ u, thermal H β u = (port e r).push (a.rate u)) (hg : Graded a (Mirror.parity ι))
    {s : B → I} {f l v : J → ℝ} {w : B → ℝ} (hp : Panel p s f l v w)
    {F : Index B M N → Bool → Signal C (Clock N)} (hs : Signals (reel N) F (2/(80*g)))
    (hf : ∀ j, Coupled a (F j) (code σ (liftIndex s j)))
    (hM : 0 < M) (hN : 0 < N) (hg' : 0 < g) (hH : H.IsSymm) :
    irForm H β τ N f ≤
      (irForm H β τ N l + irForm H β τ N v)/2 + chi M N g * (∑ j, w j ^ 2) := by
  obtain ⟨k,hk,h₁,h₂⟩ := hp.face
  have hm := Slice.across (weigh (l ∘ p false)) (weigh (v ∘ p true)) hg (code_odd _)
    (spread_seam hk) hf hs
  have hb := route_blank _ (port e r).traceR hh (reel N)
  rw [blank_thermal] at hb
  rw [seam_norm,← hb] at hm
  unfold irForm
  apply chi_cancel hg' (positive hH β) hM hN
  rw [h.physical_eq hh,h.physical_eq hh,h.physical_eq hh,h₁,h₂,weigh_plus,weigh_minus,
    ← hp.sameL,← hp.sameR]
  exact hm


end Surface
end Plaquette
