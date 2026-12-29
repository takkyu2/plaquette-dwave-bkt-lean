module

public import Plaquette.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Coordinate transport for the full quadratic form, including the relative minus between the cuts. -/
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


variable {N M : ℕ} {I J : Type} [Fintype I] [Fintype J]

def Divides (p : Bool → I → J) :=
  ∀ f : J → ℝ, ∑ x, f x = ∑ i, (f (p false i) + f (p true i))

theorem divides_index {p : Bool → I → J} (hp : Divides p) :
    Divides (swing (M := M) (N := N) p) := by
  intro f
  rw [Fintype.sum_prod_type,hp,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · simp [swing]
  · simp only [Fintype.sum_prod_type,swing,Bool.true_xor,Fintype.sum_bool,
      Bool.not_true,Bool.not_false]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro j _
    rw [add_comm]

def chargesAt (u v : I → ℝ) (b : Bool) := if b then v else u

theorem split_charge {p : Bool → I → J} (hp : Divides p)
    {h : J → ℝ} (u v : I → ℝ) (A : J → J → ℝ)
    (hw : ∀ b i, h (p b i) = polarity b * chargesAt u v b i) :
    (∑ i, ∑ j, h i * h j * A i j) =
      quadSum (fun i j b c => A (p b i) (p c j)) u v := by
  rw [hp,quadSum]
  refine sum_congr rfl fun i _ => ?_
  rw [hp,hp,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [hw,polarity,chargesAt,ite_true,Bool.false_eq_true,ite_false]
  ring

variable {e : ι ⊕ ι ≃ κ} {r : Signs ι} {p : Bool → I → J}
    {σ : I → Fin M → Orb → ι} {τ : J → Fin M → Orb → κ}

structure Mount (e : ι ⊕ ι ≃ κ) (r : Signs ι) (p : Bool → I → J)
    (σ : I → Fin M → Orb → ι) (τ : J → Fin M → Orb → κ) : Prop where
  split : Divides p
  place : ∀ b x j k, τ (p b x) j k = e (put b (σ x j k))
  sign : ∀ x j, ∃ t, t*t = 1 ∧ ∀ k, r.val (σ x j k) = t

theorem Mount.track_code (h : Mount e r p σ τ) (b : Bool) (i : Index I M N) :
    ∃ m : ℝ, m*m = 1 ∧ ∀ u v, code τ (swing p b i) u v =
      m • (port e r).push (onSide (Mirror.parity ι) b (code σ i) u v) := by
  obtain ⟨t,ht,he⟩ := h.sign i.1 i.2.1
  refine ⟨_,multiplier_sq ht b i.2.2.2.1,?_⟩
  intro u v
  have hp : τ (p b i.1) i.2.1 = fun k => e (put b (σ i.1 i.2.1 k)) :=
    funext (h.place _ _ _)
  simp only [swing,code,hp]
  exact port_track _ _ _ _ he _ _ _ _ _ _

variable {C : Type} [Fintype C]
    {a : Slice C (Fock ι) (Clock N)} {H : Op κ} {β : ℝ}

theorem Mount.quartet (h : Mount e r p σ τ)
    (hh : ∀ u, thermal H β u = (port e r).push (a.rate u))
    (i j : Index I M N) (b c : Bool) :
    quartet (thermal H β) (reel N) (code τ (swing p b i)) (code τ (swing p c j)) =
      Surface.quartet a.rate (reel N)
        (onSide (Mirror.parity ι) b (code σ i)) (onSide (Mirror.parity ι) c (code σ j)) := by
  obtain ⟨u,hu,hi⟩ := h.track_code b i
  obtain ⟨v,hv,hj⟩ := h.track_code c j
  exact (route_four _ (port e r).traceR hh (reel N) (fun _ => u) (fun _ => v) hi hj).trans
    (by rw [hu,hv,one_mul,one_mul])

theorem Mount.physical_eq (h : Mount e r p σ τ)
    (hh : ∀ u, thermal H β u = (port e r).push (a.rate u)) (f : J → ℝ) :
    physical H β τ N f =
      a.responseForm (reel N) (code σ) (weigh (f ∘ p false)) (weigh (f ∘ p true))
        (Mirror.parity ι) := by
  unfold physical unscaled
  rw [split_charge (divides_index h.split) (weigh (f ∘ p false)) (weigh (f ∘ p true)) _
    (fun b i => (weigh_swing f p b i).trans (by cases b <;> rfl))]
  unfold Slice.responseForm
  refine congrArg (fun K => quadSum K (weigh (f ∘ p false)) (weigh (f ∘ p true))) ?_
  funext i j b c
  exact h.quartet hh i j b c


end Surface
end Plaquette
