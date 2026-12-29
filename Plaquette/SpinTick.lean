module

public import Plaquette.LotSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! For a retained closed orientation the real current is a rotated gradient. This characterization is intrinsic to the dual frame. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height
variable {u v t : Current n} {F H : Errors n} {N : ℕ}

open Seed.Pool Coarse
variable (σ : Picture n)

theorem rot_as_diff (ψ : Face n) (e : Bond n) :
    rot ψ e.2 e.1 = Coarse.signed (!e.2) (ψ (e.1-step (!e.2)) - ψ e.1) := by
  rcases e with ⟨x,_|_⟩ <;> simp [rot,back_at,Coarse.signed]

theorem turn_arrow {ψ φ : Face n} (h : ∀ x, φ (σ.site x) = Coarse.signed σ.flip (ψ x)) :
    turn σ (rot ψ) = rot φ := by
  funext i x
  obtain ⟨u,hu⟩ := (onBond σ).surjective (x,i)
  change turn σ (rot ψ) (x,i).2 (x,i).1 = rot φ (x,i).2 (x,i).1
  rw [← hu,turn_on,rot_as_diff,rot_as_diff,on_tail,on_head,
    show (onBond σ u).2 = σ.dir u.2 from rfl]
  unfold direction
  cases σ.rev (!u.2) <;>
    simp only [ite_true,Bool.false_eq_true,ite_false,h] <;>
    cases σ.flip <;> cases σ.dir u.2 <;> cases u.2 <;> simp [Coarse.signed] <;> ring

theorem turn_unique : Function.Injective (turn σ) := by
  intro I J he
  funext i x
  have h := congrArg (fun F : Flow n => F (onBond σ (x,i)).2 (onBond σ (x,i)).1) he
  rw [turn_on,turn_on] at h
  cases hh : direction σ i <;> simpa [Coarse.signed,hh] using h

theorem turn_exact (I : Flow n) : (∃ ψ, turn σ I = rot ψ) ↔ ∃ ψ, I = rot ψ := by
  constructor
  · rintro ⟨φ,hφ⟩
    refine ⟨fun x => Coarse.signed σ.flip (φ (σ.site x)),turn_unique σ ?_⟩
    rw [hφ]
    exact (turn_arrow σ (fun x => by simp [sign_sq])).symm
  rintro ⟨ψ,rfl⟩
  exact ⟨fun x => Coarse.signed σ.flip (ψ (σ.site.symm x)),turn_arrow σ (fun x => by simp)⟩

theorem good_iff (hj : j ∈ box A 1) :
    Clear (stains j) ∧ closed j ↔ Clear (stains j) ∧ ∃ ψ, realJ j = rot ψ := by
  refine and_congr_right fun h => ⟨fun hc => ?_,?_⟩
  · have hb : j ∈ box (stains j) 1 := by
      refine mem_box.mpr ⟨?_,(mem_box.mp hj).2⟩
      intro e he
      have hs := (mem_box.mp hj).2 e
      obtain ⟨z,hz⟩ := not_not.mp (mt stain_iff.mpr he)
      obtain ⟨h₁,h₂⟩ := abs_le.mp hs
      omega
    have he := clear_period h hb hc
    refine ⟨Height.lift (realJ j),?_⟩
    have hr := decompose (realJ j)
    have hd : driver (realJ j) = 0 := by rw [driver,closed_net hc,Matrix.mulVec_zero]
    have hf : slope (driver (realJ j)) = 0 := by funext; simp [Height.slope,hd]
    have hp : constant n (flux (realJ j)) = 0 := by
      funext i x
      have hz : winding i j = 0 := congrFun he i
      simp [constant,chart_eq,hc _,hz]
    rw [hf,hp,zero_add,add_zero] at hr
    exact hr
  rintro ⟨ψ,hψ⟩ z
  rw [out_as_net,hψ,net_rot,dotProduct_zero]


end Veil
end Plaquette
