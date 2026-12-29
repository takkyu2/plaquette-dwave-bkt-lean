module

public import Plaquette.CrownPress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform estimates for equal-time products by adjoining a charged test power. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

def filterCharge (k : ℤ) (x : ℝ) := if k=0 then x else 0

inductive Line (J : Type) [Fintype J] [DecidableEq J] (r γ : ℝ) :
    ℕ → Double J → ℤ → ℝ → Prop
  | start : Line J r γ 0 1 0 1
  | mark {l : ℕ} {X : Double J} {k : ℤ} {a : ℝ} (h : Line J r γ l X k a)
      (c : Bool) (A : Note) :
      Line J r γ (l+1) (X*group J c A.ink) (k+A.charge) (a*A.sample r γ)

variable {k : ℤ} [Nonempty J]

theorem Line.norm (h : Line J r γ l X k a) : ‖X‖ ≤ 1 := by
  induction h with
  | start => simp
  | mark _ c A ih => simpa using product_le ih (A.simple J c).norm

theorem align {k : ℤ} {x b a : ℝ} {d e : Bool} {n l : ℕ} {A : Note}
    (hc : A.charge + n*degree d = l*degree e)
    (he : A.sample r γ*r^n = b*r^l) (hb : |b| ≤ 1) (h :
    |x - filterCharge (k+l*degree e) (a*r^l)| ≤ ε) :
    |b*x - filterCharge (k+A.charge+n*degree d) (a*A.sample r γ*r^n)| ≤ ε := by
  rw [add_assoc,hc,mul_assoc,he,show a*(b*r^l) = b*(a*r^l) by ring,filterCharge,
    show (if k+l*degree e = 0 then b*(a*r^l) else 0) =
      b*filterCharge (k+l*degree e) (a*r^l) by unfold filterCharge;split <;> simp,
    ← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans h

theorem Line.test (h : Line J r γ l X k a) (ht : Setting t q w r γ)
    (d : Bool) (n : ℕ) (hp : l+n ≤ p) :
    |law J t q γ (X*key J d^n) - filterCharge (k+n*degree d) (a*r^n)| ≤
      l * dropCost (pop J) p := by
  induction h generalizing d n with
  | start =>
    rw [one_mul,charged,filterCharge,zero_add]
    by_cases hn : (n:ℤ)*degree d=0
    · have hz : n = 0 := by cases d <;> simpa [degree] using hn
      simp [hz]
    simp [hn]
  | @mark l X k a h c A ih =>
    obtain ⟨e,j,b,hj,hb,hc,he,hd⟩ := ht.trim h.norm c A d n
    have hh := align hc he hb (ih e j (by omega))
    have hm := move_power (law_ok J t q γ) h.norm (A.simple J c) d n
    refine (abs_sub_le _ _ _).trans ((add_le_add hm
      ((abs_sub_le _ _ _).trans (add_le_add hd hh))).trans ?_)
    have hz := pop_pos J
    have hr := mul_le_mul_of_nonneg_right
      (show (n:ℝ) ≤ p by exact_mod_cast (show n ≤ p by omega)) (by positivity : 0 ≤ 2 / pop J)
    unfold dropCost
    push_cast
    linarith only [hr]

theorem Line.value (h : Line J r γ l X k a) (ht : Setting t q w r γ) (hp : l ≤ p) :
    |law J t q γ X - filterCharge k a| ≤ l * dropCost (pop J) p := by
  simpa using h.test ht false 0 hp

end Crown
end Plaquette
