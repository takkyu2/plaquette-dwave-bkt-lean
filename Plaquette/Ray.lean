module

public import Plaquette.Low
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rayleigh lower bounds on the positive binding energies X and Y.
We use exact integer input vectors. A linear bound can be optimized locally
without identifying which root of either cubic occurs outside the box. -/

@[expose] public section
namespace Plaquette
namespace Local

structure Trial where
  a : ℤ
  b : ℤ
  c : ℤ

def Trial.s (t : Trial) : Plane :=
  ⟨8*t.b*(t.a+t.c),-t.a^2,4*(t.a*t.c+t.b^2),t.a^2+2*t.b^2+t.c^2⟩

def Trial.bnd (t : Trial) : Plane :=
  ⟨24*t.a*t.b+8*t.b*t.c,-(4*t.b^2+2*t.c^2),0,3*t.a^2+4*t.b^2+t.c^2⟩

def xBottom := Trial.s ⟨3,4,4⟩
def yBottom := Trial.bnd ⟨4,3,2⟩

def planeOff (n g : ℤ) (p q : Plane) : Plane :=
  let s := 1000*(4-n)*q.den
  let t := 1000*(n-2)*p.den
  ⟨s*p.c+t*q.c-2*g*p.den*q.den,s*p.u+t*q.u,s*p.v+t*q.v,2000*p.den*q.den⟩

def coarseS (n : ℤ) := if n ≤ 4 then xBottom else xTop
def coarseB (n : ℤ) := if 2 ≤ n then yBottom else yTop

def floorGap (n : ℤ) : ℤ :=
  if n = 3 then 11 else if n = 4 then 80 else if n = 1 then 1500 else 760

def coarse (n : ℤ) := planeOff n (floorGap n) (coarseS n) (coarseB n)

noncomputable section
variable {U d : ℝ} {l : Levels}

theorem Matches.s_ray (h : Matches l U d) (t : Trial) (ht : 0 < t.s.den) :
    t.s.eval U d ≤ l.X := by
  have hp : 0 < (t.s.den : ℝ) := by exact_mod_cast ht
  have hh := h.posS t.a t.b t.c
  rw [Plane.eval,div_le_iff₀ hp]
  simp only [Trial.s]
  push_cast
  unfold qs ns at hh
  linarith

theorem Matches.b_ray (h : Matches l U d) (t : Trial) (ht : 0 < t.bnd.den) :
    t.bnd.eval U d ≤ l.Y := by
  have hp : 0 < (t.bnd.den : ℝ) := by exact_mod_cast ht
  have hh := h.posB t.a t.b t.c
  rw [Plane.eval,div_le_iff₀ hp]
  simp only [Trial.bnd]
  push_cast
  unfold qb nb at hh
  linarith

theorem plane_eval (n g : ℤ) (p q : Plane) (hp : 0 < p.den) (hq : 0 < q.den)
    (U d : ℝ) : (planeOff n g p q).eval U d =
      off n (p.eval U d) (q.eval U d) (g/1000) := by
  have hp' : 0 < (p.den : ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q.den : ℝ) := by exact_mod_cast hq
  simp only [Plane.eval,planeOff,off]
  push_cast
  field_simp
  ring

theorem Matches.X_bottom (h : Matches l U d) : xBottom.eval U d ≤ l.X :=
  h.s_ray ⟨3,4,4⟩ (by decide)
theorem Matches.Y_bottom (h : Matches l U d) : yBottom.eval U d ≤ l.Y :=
  h.b_ray ⟨4,3,2⟩ (by decide)

theorem Matches.coarse_eval (h : Matches l U d) (n : ℤ) :
    (coarse n).eval U d ≤ off n l.X l.Y (floorGap n / 1000) := by
  have hp : 0 < (coarseS n).den := by unfold coarseS; split <;> decide
  have hq : 0 < (coarseB n).den := by unfold coarseB; split <;> decide
  rw [coarse,plane_eval _ _ _ _ hp hq]
  have hx : (4-(n:ℝ))*(coarseS n).eval U d ≤ (4-n)*l.X := by
    unfold coarseS
    split
    · next hn =>
      have ht : (n:ℝ) ≤ 4 := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_left h.X_bottom (sub_nonneg.mpr ht)
    · next hn =>
      have ht : (4:ℝ) ≤ n := by exact_mod_cast le_of_not_ge hn
      exact mul_le_mul_of_nonpos_left h.X_top (sub_nonpos.mpr ht)
  have hy : ((n:ℝ)-2)*(coarseB n).eval U d ≤ (n-2)*l.Y := by
    unfold coarseB
    split
    · next hn =>
      have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_left h.Y_bottom (sub_nonneg.mpr ht)
    · next hn =>
      have ht : (n:ℝ) ≤ 2 := by exact_mod_cast le_of_not_ge hn
      exact mul_le_mul_of_nonpos_left h.Y_top (sub_nonpos.mpr ht)
  unfold off
  linarith

theorem floor_min (n : ℤ) : (11:ℝ)/1000 ≤ (floorGap n : ℝ)/1000 := by
  unfold floorGap
  split_ifs <;> norm_num

end
end Local
end Plaquette
