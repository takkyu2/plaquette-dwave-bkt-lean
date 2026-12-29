module

public import Plaquette.MovingHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Continuous coefficients and moving modes of the homogeneous plan. -/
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

variable {S T : Set ℝ} {P₀ Q₀ : ℝ → Packet n} {c : ℝ → ℂ}
    {p : ℝ → Batch n} {r : ℝ → ℝ}


def Walks (S : Set ℝ) (j : ℕ) (p : ℝ → Batch n) :=
  ∀ X ∈ labels n j, Moves S (fun x => p x X)

variable (hp : Walks S j p) (hr : ContinuousOn r S)

include hp
theorem Walks.mono (he : T ⊆ S) : Walks T j p :=
  fun X hx => (hp X hx).mono he

theorem Walks.tensor (k : ℕ) (o : Site n) (i l : Bool) :
    ContinuousOn (fun x => Coarse.tensor j k (p x) o i l) S := by
  unfold Coarse.tensor atSite
  apply continuous_sum
  intro X hx
  by_cases hh : valid j X o
  · simp only [funded,hh,ite_true,axisWeight]
    exact continuousOn_const.mul (((hp X hx).roll_on _ _).moment _ _ _)
  simp only [funded,hh,ite_false]
  exact continuousOn_const

theorem Walks.delta (k : ℕ) : ContinuousOn (fun x => changeT j k (p x)) S :=
  (Complex.continuous_re.comp_continuousOn (hp.tensor k 0 false false)).mul continuousOn_const

include hr
omit hp in
theorem moves_stripe (j : ℕ) (X : Label n) :
    Moves S (fun x => stripe j (r x) X) := by
  by_cases hx : ∃ o, X = {o}
  · obtain ⟨o,rfl⟩ := hx
    simp only [stripe,single_value,mode]
    exact (Moves.constant _ _).scale (Complex.continuous_ofReal.comp_continuousOn hr)
  simp only [stripe,single_nil _ hx]
  exact Moves.constant _ _

theorem Walks.source (k : ℕ) (hx : X ∈ labels n j) :
    Moves S (fun x => (basic j k (p x) (r x)).source X) :=
  (hp X hx).add (moves_stripe hr j X)

theorem Walks.cash (k : ℕ) (hx : X ∈ labels n j) :
    ContinuousOn (fun x => (basic j k (p x) (r x)).cash j X) S := by
  unfold Plan.cash
  by_cases ht : tiles j X ≤ 1
  · simp only [ht,ite_true]; exact ((hp.source hr k hx).roll_on j k).clear
  simp only [ht,ite_false]; exact continuousOn_const

theorem Walks.give (k : ℕ) (hx : X ∈ labels n j) (o : Site n) :
    Moves S (fun x => funded j (basic j k (p x) (r x)).give X o) := by
  by_cases ht : valid j X o
  · simp only [funded,ht,ite_true]
    exact ((((hp X hx).roll_on j k).project o).add (moves_stripe hr k X)).scale continuousOn_const
  simp only [funded,ht,ite_false]; exact Moves.constant _ _

theorem Walks.left (k : ℕ) (hx : X ∈ labels n j) :
    Moves S (fun x => (basic j k (p x) (r x)).left j k X) := by
  unfold Plan.left
  refine (((hp.source hr k hx).roll_on j k).sub ((Moves.constant _ _).scale
    (hp.cash hr k hx))).sub ?_
  exact Moves.sum fun o _ => hp.give hr k hx o

end Coarse
end Plaquette
