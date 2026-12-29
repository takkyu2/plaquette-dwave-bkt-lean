module

public import Plaquette.StellarSort
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Read the moments and bound a general spin marginal by a positive comparison vector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

def mass (S : Table) := ∑ x, S x x
def hop (S : Table) (a b : Pin) := ∑ x, move (S x) x a b
def band (S : Table) (i : Hub) :=
  (mass S + hop S (i,false) (i,true)) / 8
def square (S : Table) (i : Hub) :=
  (∑ x, pair x i false * pair x i false * S x x) / 4
def bridge (S : Table) (i : Leg) (a b : Bool) :=
  hop S (none,a) (some i,b)
def same (S : Table) (i : Leg) :=
  bridge S i false false + bridge S i true true
def other (S : Table) (i : Leg) :=
  bridge S i false true + bridge S i true false
def across (S : Table) (t : Bool) (i : Leg) :=
  (same S i + (if t then -other S i else other S i)) / 16
def vertical (S : Table) (t : Bool) (i : Leg) :=
  -(∑ x, pair x none t * pair x (some i) t * S x x) / 4

def avg (f : Leg → ℝ) := (∑ i, f i) / 4
def stats (S : Table) : Charges ℝ :=
  ⟨band S none,square S none,avg (across S false),avg (vertical S false),
    avg (across S true),avg (vertical S true),avg (fun i => band S (some i)),
    avg (fun i => square S (some i)),mass S⟩

def pay (c v : Charges ℝ) :=
  c.a*v.a + c.z*v.z + c.b*v.b + c.q*v.q + c.t*v.t + c.p*v.p +
  c.k*v.k + c.h*v.h + c.f*v.f

theorem sum_core (a z : ℝ) (i : Hub) (S : Table) :
    ∑ x, core a z (S x) x i = 8*(a * band S i + z * square S i) := by
  unfold band mass square hop core
  simp only [sum_add_distrib,← mul_sum]
  simp only [mul_assoc,← mul_sum]
  ring

theorem sum_rim (c : Charges ℝ) (i : Leg) (S : Table) :
    ∑ x, rim c (S x) x i = 16*(
    c.k * band S (some i) + c.h * square S (some i) +
    c.b * across S false i + c.t * across S true i +
    c.q * vertical S false i + c.p * vertical S true i) := by
  unfold rim across vertical same other bridge hop
  simp only [add_mul,mul_add]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_core,mul_assoc,ite_true,
    Bool.false_eq_true,ite_false]
  ring

theorem sum_row (c : Charges ℝ) (S : Table) :
    ∑ x, row c (S x) x = 64*pay c (stats S) := by
  unfold row pay stats avg
  simp only [sum_add_distrib,← mul_sum,sum_rim,sum_core,four_sum]
  unfold mass
  ring

structure Signs (c : Charges ℝ) : Prop where
  center : c.a ≤ 0
  near : c.k ≤ 0
  parallel : c.b+c.t ≤ 0
  opposite : c.b-c.t ≤ 0

theorem pay_mono {S T : Table} {c : Charges ℝ} (hc : Signs c)
    (hd : ∀ x, S x x = T x x)
    (hh : ∀ a b, hop S a b ≤ hop T a b) :
    pay c (stats T) ≤ pay c (stats S) := by
  have hm : mass S = mass T := by simp only [mass,hd]
  have hz : square S = square T := by unfold square; simp only [hd]
  have hv : vertical S = vertical T := by unfold vertical; simp only [hd]
  have ha (i : Hub) : band S i ≤ band T i := by
    unfold band
    rw [hm]
    gcongr
    apply hh
  have hk := mul_le_mul_of_nonpos_left (show
      avg (fun i => band S (some i)) ≤ avg (fun i => band T (some i)) by
    unfold avg
    gcongr
    apply ha) hc.near
  have hb (i : Leg) : c.b * across T false i + c.t * across T true i ≤
      c.b * across S false i + c.t * across S true i := by
    have hs : same S i ≤ same T i := add_le_add (hh _ _) (hh _ _)
    have ho : other S i ≤ other T i := add_le_add (hh _ _) (hh _ _)
    simp only [across,Bool.false_eq_true,ite_false,ite_true]
    linarith only [mul_le_mul_of_nonpos_left hs hc.parallel,
      mul_le_mul_of_nonpos_left ho hc.opposite]
  have hu := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hu
  simp only [stats,pay,hz,hm,hv]
  unfold avg at hk ⊢
  linarith only [hk,hu,mul_le_mul_of_nonpos_left (ha none) hc.center]

theorem move_scale (φ : X → ℝ) (r : ℝ) (x : X) (a b : Pin) :
    move (fun y => r * φ y) x a b = r * move φ x a b := by
  by_cases e : x a = x b <;> simp [move,e]

theorem core_scale (φ : X → ℝ) (r a z : ℝ) (x : X) (i : Hub) :
    core a z (fun y => r * φ y) x i = r * core a z φ x i := by
  simp only [core,move_scale]
  ring

theorem rim_scale (φ : X → ℝ) (r : ℝ) (c : Charges ℝ) (x : X) (i : Leg) :
    rim c (fun y => r * φ y) x i = r * rim c φ x i := by
  simp only [rim,core_scale,move_scale]
  ring

theorem gram_pay {S : Table} (g : Gram S) {φ : X → ℝ} (d : ∀ x, 0 < φ x)
    {c : Charges ℝ} (hc : Signs c) (hp : ∀ x, 0 ≤ row c φ x) :
    0 ≤ pay c (stats S) := by
  have de (x : X) : S x x = changeWeight S φ x x :=
    (div_mul_cancel₀ _ (d x).ne').symm
  apply le_trans _ (pay_mono hc de (exchange_cost g d))
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 64 by norm_num)
  rw [← sum_row]
  apply sum_nonneg
  intro x _
  have e : row c (changeWeight S φ x) x = S x x / φ x * row c φ x := by
    simp only [row,show changeWeight S φ x = fun y => S x x / φ x * φ y by rfl,
      core_scale,rim_scale]
    ring
  rw [e]
  exact mul_nonneg (div_nonneg (g.diag x) (d x).le) (hp x)

end Stellar
end Plaquette
