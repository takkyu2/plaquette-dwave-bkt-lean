module

public import Plaquette.SiteSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An integration step with relocation. Each choice has an old and a new label. The packet may first appear as a singleton after integration. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


variable [DecidableEq α]

def input (j k : ℕ) (L : α → Label n) (p : α → Packet n) :=
  heatSet j k (graph (reach j) L) p

def mid (k : ℕ) (L : α → Label n) := graph (apart k) L

def survivors (j k : ℕ) (L : α → Label n) (p u : α → Packet n) :=
  renew (mid k L) (input j k L p) u

def errorGas (j k : ℕ) (D : Finset α) (L T : α → Label n) (p u : α → Packet n)
    (w : α → ℂ) :=
  nonlinear (mid k L) D T k w (survivors j k L p u)

structure Stage (s h : ℝ) (j k : ℕ) (D : Finset α) (L T : α → Label n)
    (p u : α → Packet n) (w : α → ℂ) (m : α → ℝ) : Prop where
  next : j ≤ k
  expand : reach j ≤ apart k
  move : ∀ x ∈ D, Move j (L x) (T x)
  allowed : ∀ x ∈ D, T x ∈ labels n k
  old : ∀ x ∈ D, Good s h j (T x) (p x) (m x)
  residual : ∀ x ∈ D, Good s h k (T x) (u x) (m x)
  split : press L (fun x => input j k L p {x}) D =
    press L (u + fun x => algebraMap ℂ (Packet n) (w x)) D

variable (c : Stage s h j k D X₀ Y₀ p u w m)

omit [DecidableEq α] in
theorem no_hit (he : ¬(graph d X₀).hit x y) : Far d (X₀ x) (X₀ y) :=
  Classical.byContradiction fun h => he (Or.inr h)

omit [DecidableEq α] in
theorem hit_le (he : (graph a X₀).hit x y) (ha : a ≤ d) : (graph d X₀).hit x y :=
  he.elim (fun e => Or.inl e) (fun hn => Or.inr fun h => hn (h.le ha))

include c

theorem Stage.factor : Factor (mid k X₀) D (input j k X₀ p) :=
  heat_factor c.next (fun _ hx => (c.old _ hx).larger (c.move _ hx).sub)
    (fun _ _ _ _ he => (no_hit he).le (reach_apart j))
    (fun _ _ _ _ he => hit_le he c.expand)

omit [DecidableEq α] in
theorem Stage.coarser (x : α) (hx : x ∈ D) (y : α) (hy : y ∈ D)
    (h : (mid k X₀).hit x y) : (graph (reach k) Y₀).hit x y :=
  (c.move _ hx).clash (c.move _ hy) c.next h

theorem Stage.remains (A : Finset α) (ha : A ⊆ D) :
    Good s h k (region Y₀ A) (survivors j k X₀ p u A) (flat m A) := by
  have hf (x : α) (hx : x ∈ D) (y : α) (hy : y ∈ D) {d : ℕ} (e : ¬(graph d X₀).hit x y) :
      Far d (Y₀ x) (Y₀ y) := far_sub (no_hit e) (c.move _ hx).sub (c.move _ hy).sub
  refine renew_good ?_ c.residual (fun x hx y hy e => hf _ hx _ hy e) ha
  intro U hu
  exact (select_good (G:=graph (reach j) X₀)
    (fun _ hx _ hy e => (hf _ (hu hx) _ (hu hy) e).le (reach_apart j))
    (fun _ hx => c.old _ (hu hx))).heat c.next

theorem Stage.high (X : Label n) :
    Good s h k X (errorGas j k D X₀ Y₀ p u w X) (mass (mid k X₀) D Y₀ k w m X) :=
  nonlinear_good c.remains _ _ _

end Coarse
end Plaquette
