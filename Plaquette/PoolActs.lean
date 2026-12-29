module

public import Plaquette.PoolFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Every Gaussian shift and every Poisson charge is carried by each required frame at the same cutoff. -/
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

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

variable {u v : Bond n} {w : Word n} {c : Bool}

theorem bonds_act (p : Picture n) (a s z : ℝ) (i : ℕ) :
    (bonds n a i).HasAction p s z := by
  let f (u : Bond n) := direction p u.2
  have hc (x : Bond n × ℤ) :
      ((bonds n a i).value (signedPerm (onBond p) f x)).1 =
        turn p ((bonds n a i).value x).1 := (turn_scalar p x.1 x.2).symm
  refine ⟨signedPerm (onBond p) f,signed_set _ _ (fun _ => Theta.neg_band),fun x =>
    on_seats p x.1,signed_owner _ _,fun _ _ => rfl,?_,?_,fun x _ => hc x⟩
  · intro x _
    change (Theta.coeff a i z (signed (f x.1) x.2):ℂ) = p.value (Theta.coeff a i z x.2)
    rw [p.real]
    have hh : Theta.Small (Theta.size i) (Theta.coeff a i z) := Theta.ratio_small ..
    cases f x.1 <;> simp [signed,hh.reflect]
  intro x _
  exact (congrArg (fun I => key s (I,0)) (hc x)).trans (turn_stamp p _ _)

theorem modes_act (he : Respects π₀) (s z : ℝ) (i : ℕ) :
    (modes n i).HasAction π₀ s z := by
  refine ⟨signedPerm π₀.site (fun _ => π₀.mark),signed_set _ _ (by intro; simp),
    fun x => π₀.point x.1,signed_owner _ _,fun _ _ => rfl,fun _ _ => (map_one π₀.value).symm,
    fun x _ => note_stamp he s x.1 x.2,?_⟩
  intro x _
  funext l u
  simp [modes,note,turn,whirl,signed]

theorem full_act (he : Respects π₀) (hf : F.HasAction π₀ s z) (a : ℝ) (i j : ℕ) :
    (fullSet a i j F).HasAction π₀ s z :=
  (bonds_act π₀ a s z i).join ((modes_act he s z j).join hf)

def Symmetric (F : Pool n α) (s z : ℝ) :=
  (∀ o, F.HasAction (frameOnly (Coarse.relocate o)) s z) ∧
    F.HasAction (frameOnly (exchange n)) s z ∧ F.HasAction (frameOnly (reverseX n)) s z ∧
    F.HasAction (reverseAll n) s z ∧ F.HasAction (conjugate n) s z

theorem full_sym (hf : F.Symmetric s z) (a : ℝ) (i j : ℕ) :
    (fullSet a i j F).BalancedAt s z := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hf
  exact ⟨fun o => (full_act (by rfl) (h₀ o) a i j).named,
    (full_act (by rfl) h₁ a i j).named,(full_act (by rfl) h₂ a i j).named,
    (full_act (by rfl) h₃ a i j).named,
    (full_act (by simp [Respects,conjugate,signed]) h₄ a i j).named⟩

end Pool

end Seed
end Plaquette
