module

public import Plaquette.LoamCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Translation-covariant comparison of two packets, with a Lipschitz cost. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


structure Link (s h t ε : ℝ) (j : ℕ) (X : Label n) (P Q : Packet n) (M : ℝ) : Prop where
  left : Test.Bound s h j X P M
  right : Test.Bound s h j X Q M
  gap : Test.Bound s h j X (P - shiftBy (origin n t) Q) (ε*M)

namespace Link
variable {R S : Packet n} {a b : ℂ}

theorem mono (u : Link s h t ε j X P Q M) (he : 0 ≤ ε) (hl : M ≤ N) :
    Link s h t ε j X P Q N :=
  ⟨u.left.mono hl,u.right.mono hl,u.gap.mono (mul_le_mul_of_nonneg_left hl he)⟩

theorem larger (u : Link s h t ε j X P Q M) (hx : X ⊆ Y) :
    Link s h t ε j Y P Q M :=
  ⟨u.left.enlarge hx,u.right.enlarge hx,u.gap.enlarge hx⟩

theorem zero (s h t ε : ℝ) (j : ℕ) (X : Label n) :
    Link s h t ε j X 0 0 0 :=
  ⟨.zero ..,.zero ..,by rw [map_zero,sub_self,mul_zero];exact .zero ..⟩

theorem unit (he : 0 ≤ ε) (s h t : ℝ) (j : ℕ) (X : Label n) :
    Link s h t ε j X 1 1 1 :=
  ⟨.unit ..,.unit ..,by rw [map_one,sub_self,mul_one];exact (Test.Bound.zero ..).mono he⟩

theorem add (u : Link s h t ε j X P Q M) (w : Link s h t ε j X R S N) :
    Link s h t ε j X (P+R) (Q+S) (M+N) :=
  ⟨u.left.add w.left,u.right.add w.right,by
    rw [map_add,add_sub_add_comm,mul_add];exact u.gap.add w.gap⟩

theorem sub (u : Link s h t ε j X P Q M) (w : Link s h t ε j X R S N) :
    Link s h t ε j X (P-R) (Q-S) (M+N) :=
  ⟨u.left.sub w.left,u.right.sub w.right,by
    rw [map_sub,sub_sub_sub_comm,mul_add];exact u.gap.sub w.gap⟩

theorem heat (u : Link s h t ε j X P Q M) (hj : j ≤ k) :
    Link s h t ε k X (roll j k P) (roll j k Q) M :=
  ⟨u.left.evolve hj,u.right.evolve hj,by
    rw [← shift_roll,roll,roll,← map_sub];exact u.gap.evolve hj⟩

theorem extract (u : Link s h t ε j X P Q M) (hh : 0 ≤ h) :
    Dual ε (fixed P) (fixed Q) M := by
  refine ⟨u.left.fixed_value hh,u.right.fixed_value hh,?_⟩
  have h := u.gap.fixed_value hh
  rw [fixed,act_sub] at h
  rw [← unchanged u.right t]
  exact h

theorem times (u : Link s h t ε j X P Q M) (w : Link s h t ε j Y R S N)
    (ha : Far (apart j) X Y) :
    Link s h t ε j (X∪Y) (P*R) (Q*S) (2*M*N) := by
  have hl : M*N ≤ 2*M*N := by linarith only [mul_nonneg u.left.nonneg w.left.nonneg]
  refine ⟨(u.left.mul w.left ha).mono hl,(u.right.mul w.right ha).mono hl,?_⟩
  let f := shiftBy (origin n t)
  rw [map_mul,show P*R - f Q*f S = (P-f Q)*R + f Q*(R-f S) by ring]
  exact ((u.gap.mul w.left ha).add ((stationary u.right t).mul w.gap ha)).mono (le_of_eq (by ring))

theorem scale (u : Link s h t ε j X P Q M) (w : Dual ε a b N) :
    Link s h t ε j X (a • P) (b • Q) (2*N*M) := by
  have hl : N*M ≤ 2*N*M := by linarith only [mul_nonneg w.nonneg u.left.nonneg]
  refine ⟨(u.left.scale a).mono ((mul_le_mul_of_nonneg_right w.left u.left.nonneg).trans hl),
    (u.right.scale b).mono ((mul_le_mul_of_nonneg_right w.right u.right.nonneg).trans hl),?_⟩
  let f := shiftBy (origin n t)
  rw [map_smul,show a • P - b • f Q = (a-b) • P + b • (P - f Q) by
    rw [sub_smul,smul_sub];abel]
  exact ((u.left.scale (a-b)).add (u.gap.scale b)).mono ((add_le_add
    (mul_le_mul_of_nonneg_right w.gap u.left.nonneg)
    (mul_le_mul_of_nonneg_right w.right u.gap.nonneg)).trans_eq (by ring))

end Link

end Loam
end Coarse
end Plaquette
