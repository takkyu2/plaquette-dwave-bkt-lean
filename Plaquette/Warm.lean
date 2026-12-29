module

public import Plaquette.RunDebit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Processing the very first heat interval without any incoming marginal coupling. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {E V W C δ : ℝ} {D : Background n} {G : Batch n} {J : ℕ → ℕ}
    {p : ℝ → State n} {x₀ : ℝ}
variable {M B A C₀ : ℝ} {P₀ : ℝ → Batch n}

def virgin (F : Batch n) : State n := ⟨F,0⟩

def enter (k : ℕ) (p : ℝ → Batch n) (x : ℝ) := (virgin (p x)).advance 0 k

theorem raw_virgin (F : Batch n) : (virgin F).raw 0 = F := by
  funext X
  simp [State.raw,virgin,family,stripe,mode,singleSite]

theorem enter_t (k : ℕ) (p : ℝ → Batch n) (x : ℝ) :
    (enter k p x).t = changeT 0 k (p x) := by simp [enter,virgin,State.advance]

structure Warm (q : ℝ → ℝ) (h B r A M T U : ℝ) (j : ℕ) (P₀ : ℝ → Batch n)
    (l u : ℝ) : Prop where
  order : l ≤ u
  setup : ∀ x ∈ Set.Icc l u, Setup n (q x) h 0 j B r A
  fits : enough B r 1 (2*M)
  step : grow B*A*M + quadRate r B*(2*M)^2 ≤ U
  initial : ∀ x ∈ Set.Icc l u, Sized (q x) h 0 r (P₀ x) M
  sym : ∀ x ∈ Set.Icc l u, Uniform 0 (P₀ x)
  path : Walks (Set.Icc l u) 0 P₀
  left : T ≤ changeT 0 j (P₀ l)
  right : changeT 0 j (P₀ u) ≤ -T

variable (a₀ : Warm q h B r A M T U j P₀ l₀ u₀)

include a₀

theorem Warm.beginning (hx : x₀ ∈ Set.Icc l₀ u₀) :
    (virgin (P₀ x₀)).Live (q x₀) h 0 r M := ⟨a₀.initial _ hx,a₀.sym _ hx,.inl rfl⟩

theorem Warm.affordable (x : ℝ) : enough B r 1 (capacity M (virgin (P₀ x)).t) := by
  simpa [capacity,virgin] using a₀.fits

omit a₀ in
theorem Warm.start (w : Warm q h B r A M T U (J 0) P₀ l₀ u₀) :
    Start q h r T U J (enter (J 0) P₀) l₀ u₀ := by
  refine ⟨w.order,?_,?_,by rw [enter_t]; exact w.left,by rw [enter_t]; exact w.right⟩
  · have t : Tracks (Set.Icc l₀ u₀) 0 (fun x => virgin (P₀ x)) := ⟨w.path,continuousOn_const⟩
    exact t.advance (fun x hx => (w.beginning hx).solvent (w.setup _ hx) (w.affordable x))
  intro x hx
  exact (w.beginning hx).advance (w.setup _ hx) (w.affordable _) (by
    simpa [capacity,virgin] using w.step)

theorem Warm.read (hx : x₀ ∈ Set.Icc l₀ u₀) :
    (virgin (P₀ x₀)).takeOut 0 j ≠ 0 ∧
    Coarse.read 0 (P₀ x₀) = (virgin (P₀ x₀)).takeOut 0 j * Coarse.read j ((enter j P₀ x₀).raw j) := by
  obtain ⟨hn,he⟩ := (a₀.beginning hx).equality (a₀.setup _ hx) (a₀.affordable _)
  have hh := read_step he
  rw [raw_virgin] at hh
  exact ⟨hn,hh⟩

end Coarse
end Plaquette
