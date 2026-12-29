module

public import Plaquette.NearPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The three alternatives for a single label. Only the near small case uses the unsymmetrized first-order estimate. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}
variable {ρ : ℝ} {q w : Label n → ℝ}
    (c : Setup n s h j k b r ρ) (g : Rates s h j r v.F q M)
    (hd : v.t = 0 ∨ dial j ≤ 1) (a : D.CanLift s h j)
    (u : Rates s (h/2) j r G w N)

def residualFee (D : Background n) (j : ℕ) (l₀ h : ℝ) (q w : Label n → ℝ) (X : Label n) :=
  if tiles j X ≤ 1 then
    if D.remote j X then chargeUp h * q X else l₀*w X
  else w X

def oneLoss (b s h : ℝ) := lossOne b s (h/2)

include c g hd a
theorem Setup.far_fee (m : D.Matches s j (v.raw j) G) (hx : X ∈ labels n j)
    (ht : tiles j X ≤ 1) (hr : D.remote j X) :
    Good s (h/2) k X ((D.tilted s h j k v G).left j k X)
      (chargeUp h * totalFee j v.t q X) := by
  have hg := (c.reference_fee g hd).good X hx
  have hq := hg.cost.nonneg
  obtain ⟨hh,hψ⟩ := a.gives hx ht hr
  have hu : Good s (h/2) j X ((D.tilted s h j k v G).source X) (totalFee j v.t q X) := by
    change Good _ _ _ _ (G X) _
    rw [m X hx hr _ hh]
    exact hg.shift c.pos.le hψ
  have hv : ‖(D.tilted s h j k v G).cash j X‖ ≤ totalFee j v.t q X := by
    rw [Background.tilted_cash _ _ _ _ _ hr,Plan.cash,ite_eq_left ht]
    exact (hg.heat c.wide.scale_lt.le).cost.fixed_value c.pos.le
  have hc := ((Good.unit s (h/2) k X).scale _).mono ((mul_one _).le.trans hv)
  have hs := funded_sum (p:=D.tilted s h j k v G) (mul_nonneg
    (zero_le_one.trans (alloc_one h)) hq)
    (fun o ho => c.shift_alloc g hd a hx ho G) (mem_labels.mp hx).1
  exact (((hu.heat c.wide.scale_lt.le).sub hc).sub hs).mono (by unfold chargeUp; exact le_of_eq (by ring))

include u
theorem Setup.stay_fee (m : D.Matches s j (v.raw j) G) (hx : X ∈ labels n j) :
    Good s (h/2) k X ((D.tilted s h j k v G).left j k X)
      (residualFee D j (oneLoss b s h) h (totalFee j v.t q) w X) := by
  have hu := u.good X hx
  have hv := hu.heat c.wide.scale_lt.le
  by_cases ht : tiles j X ≤ 1
  · rw [residualFee,ite_eq_left ht]
    by_cases hr : D.remote j X
    · rw [ite_eq_left hr]; exact c.far_fee g hd a m hx ht hr
    obtain ⟨o,ho⟩ := (mem_labels.mp hx).1
    have eqn : (D.tilted s h j k v G).left j k X = withoutOne (roll j k (G X)) := by
      simp [Plan.left,Plan.cash,Background.tilted,ht,hr,funded,withoutOne]
    rw [ite_eq_right hr,eqn]
    exact ⟨hv.on.sub ((On.unit ..).scale _),hu.cost.scalar_step c.wide.toZoom
      (by linarith [c.pos]) (by linarith [c.small]) c.root (small_of_tiles ht ho)⟩
  simp only [residualFee,Plan.left,Plan.cash,ht,ite_false,zero_smul,sub_zero,
    funded,valid,false_and,sum_const_zero]
  exact hv

end Coarse
end Plaquette
