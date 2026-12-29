module

public import Plaquette.MolProgressFree
public import Plaquette.MolProgressStart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One endpoint of one event. A free cell takes the pulse at the chosen label. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

def update (P : Tuning) (F : V → ℕ → Tag J) (s : V → Seen (Tag J)) (v : V) (i : Tag J) :=
  fun x => if x = v then hit (stash (F v) P.p) i (s v) else s x

def act (P : Tuning) (v : V) (i : Tag J) (a : Note) (on : Bool) :=
  fun x => if x = v then P.moveCell i a on else (1:Sq (Room J))

theorem act_here (P : Tuning) (L : Seating V J ρ) (A : Finset V)
    (v : V) (i : Tag J) (a : Note) (on : Bool) :
    Within L A (act P v i a on) := by
  intro x _
  by_cases h : x = v
  · subst x; simp only [act,ite_true]
    exact P.move_here ..
  rw [act,ite_eq_right h,map_one]
  exact Here.same _ _

theorem just_one {α : Type} [DecidableEq α] {K : Type} [Monoid K] {S : Finset α} {v : α}
    {X : α → K} (hs : Separate S X) (hv : v ∈ S) (ho : ∀ u ∈ S, u ≠ v → X u = 1) :
    pack S X = X v := by
  rw [hs.left hv,pack_congr (g:=fun _ => 1)
    (fun u hu => ho _ (mem_erase.mp hu).2 (mem_erase.mp hu).1),pack_one,mul_one]

theorem act_eq (P : Tuning) (L : Seating V J ρ) (hv : v ∈ A)
    (i : Tag J) (a : Note) (on : Bool) :
    join L A (act P v i a on) 1 = plant L v (P.moveCell i a on) := by
  rw [join,mul_one,just_one (act_here P L A v i a on).separate hv
    (fun u _ hn => by rw [act,ite_eq_right hn,map_one])]
  rw [act,ite_eq_left rfl]

def localSwitch (I : Finset E) (G : RouteMap V E) (v : V) (α : Finset E → Bool) :=
  ∀ U ⊆ I, ∀ W ⊆ I, (∀ e ∈ I, v ∈ G.ends e → (e ∈ U ↔ e ∈ W)) → α U = α W

omit [DecidableEq E] [DecidableEq O] in
theorem Regular.touch (hP : Regular P J O δ R σ) (hd : Disjoint A T)
    (hc : Session P G L F A T I Q t C b s)
    (hv : v ∈ A) (i : Tag J) (a : Note) {α : Finset E → Bool} (hα : localSwitch I G v α) :
    Session P G L F A T I Q t (fun U => plant L v (P.moveCell i a (α U))*C U)
      (3*b) (update P F s v i) := by
  obtain ⟨Y,X,x,hy,hb,hx,he,hp,ht⟩ := hc
  have hn : 0 ≤ b := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans hb
  refine ⟨Y,fun W u => act P v i a (α W) u * X W u,fun u =>
    if u=v then a.sample P.r P.γ * x v else x u, hy,hb.trans (by linarith),
    fun W hw => (act_here P L A v i a (α W)).mul (hx W hw),?_,?_,?_⟩
  · intro W hw
    dsimp only
    rw [← act_eq P L hv,he W hw,(act_here P L A v i a (α W)).join
      ((hx W hw).mul (start_within P L F A)) (Here.same _ T).away hd]
    simp only [one_mul,Matrix.mul_assoc]
  · intro u hu W hw
    by_cases h : u=v
    · subst u
      simp only [update,act,ite_true]
      exact Track.pulse (hp v hv W hw) hP.setting.reference i a (α W)
    simp only [update,act,ite_eq_right h,one_mul]
    exact hp u hu W hw
  intro u hu U hU W hW hk
  by_cases h : u=v
  · subst u
    simp only [hα U hU W hW hk,ht v hv U hU W hW hk]
  simp only [act,ite_eq_right h,ht u hu U hU W hW hk]

end Cellar.Wire
end Mol
end Plaquette
