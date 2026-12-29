module

public import Plaquette.StellarStats
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact scaling of the integer charges and the two commutator moments. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

def liftC (c : Charges ℤ) : Charges ℝ :=
  ⟨c.a,c.z,c.b,c.q,c.t,c.p,c.k,c.h,c.f⟩

theorem move_lift (φ : X → ℤ) (x : X) (a b : Pin) :
    move (fun y => (φ y : ℝ)) x a b = ((move φ x a b : ℤ) : ℝ) := by
  by_cases e : x a = x b <;> simp [move,e]

theorem pair_lift (x : X) (i : Hub) (t : Bool) :
    ((pair x i t : ℤ) : ℝ) = pair x i t := by
  cases t <;> simp [pair]

theorem core_lift (a z : ℤ) (φ : X → ℤ) (x : X) (i : Hub) :
    core (a:ℝ) (z:ℝ) (fun y => (φ y : ℝ)) x i = ((core a z φ x i : ℤ) : ℝ) := by
  simp [core,move_lift,pair_lift]

theorem rim_lift (c : Charges ℤ) (φ : X → ℤ) (x : X) (i : Leg) :
    rim (liftC c) (fun y => (φ y : ℝ)) x i = ((rim c φ x i : ℤ) : ℝ) := by
  simp [rim,liftC,move_lift,core_lift,pair_lift]

theorem test_pay {c : Charges ℤ} {n : ℕ} (h : test c n = true)
    (s : Signs (liftC c)) (S : Table) (g : Gram S) :
    0 ≤ pay (liftC c) (stats S) := by
  apply gram_pay g (φ := fun y => (witness n y : ℝ)) _ s
  · intro x
    have e : row (liftC c) (fun y => (witness n y : ℝ)) x = ((row c (witness n) x : ℤ) : ℝ) := by
      simp only [row,rim_lift]
      simp only [liftC,Int.cast_add,Int.cast_mul,Int.cast_ofNat,core_lift]
    rw [e]
    exact_mod_cast test_ok h x
  · intro x
    simp only [witness,digit]
    positivity

def energy (j v w l : ℝ) (s : Charges ℝ) :=
  l*(1+j)*s.a - l*(v+w)*s.z/2 + s.b + v*s.q/2 + j*s.t + w*s.p/2
def first (j v w l : ℝ) (s : Charges ℝ) :=
  (l*(1+j) + l*(v+w))*(s.a-s.z) + s.b + v*s.q + j*s.t + w*s.p
def second (j v w : ℝ) (s : Charges ℝ) :=
  v*s.b + s.q + w*s.t + j*s.p
def trial (j v w l : ℝ) := 0.21*l*(1+j) - 0.04*l*(v+w) + 0.1088

def balance (j v w l : ℝ) (s : Charges ℝ) :=
  (s.a+s.b)/2 - 0.85 * (energy j v w l s - trial j v w l*s.f)
  - (0.831*first j v w l s + 0.381*second j v w s)/(8*0.62)
  - 0.831*0.62/8*s.f - 0.04*(s.k-s.a) + 0.285*(s.h-s.z) - 0.001*s.f

theorem balanced {j v w l : ℤ} {n : ℕ} (h : test (inputs j v w l) n = true)
    (s : Signs (liftC (inputs j v w l))) {S : Table} (g : Gram S) :
    0 ≤ balance (j/1000) (v/1000) (w/1000) (l/1000) (stats S) := by
  have e : pay (liftC (inputs j v w l)) (stats S) =
      (scale : ℝ) * balance (j/1000) (v/1000) (w/1000) (l/1000) (stats S) := by
    unfold pay liftC inputs scale balance energy first second trial
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_neg]
    ring
  have p := test_pay h s S g
  rw [e] at p
  exact nonneg_of_mul_nonneg_right p (by norm_num [scale])

end Stellar
end Plaquette
