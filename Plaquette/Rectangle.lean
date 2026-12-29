module

public import Plaquette.Positive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extend integer matrix inequalities at the vertices of a rectangle to
all real onsite interactions and diagonal hoppings within it. -/

@[expose] public section
namespace Plaquette
namespace Local
open Finset

structure Plane where
  c : ℤ
  u : ℤ
  v : ℤ
  den : ℤ

structure Box where
  l : ℤ
  r : ℤ
  a : ℤ
  b : ℤ

def Plane.raw (p : Plane) (i j : ℤ) := 80*p.c + p.u*i + p.v*j

def Band.fixed (b : Band) (p : Plane) (u d : ℤ) : ZForm b.size :=
  fun i j => p.den * (80 * b.t i j + d * b.d i j) +
    if j = i then b.weight i * (u*p.den*b.double i + p.raw u d) else 0

def Band.vertices (b : Band) (p : Plane) (r : Box) : Bool :=
  decide (0 < p.den) &&
    certify (b.fixed p r.l r.a) && certify (b.fixed p r.l r.b) &&
    certify (b.fixed p r.r r.a) && certify (b.fixed p r.r r.b)

def box : Box := ⟨120,240,-8,52⟩

noncomputable section

def Plane.eval (p : Plane) (U d : ℝ) := (p.c + p.u * U + p.v * d) / (p.den : ℝ)
def Box.has (r : Box) (U d : ℝ) : Prop :=
  (r.l : ℝ) / 80 ≤ U ∧ U ≤ r.r / (80:ℝ) ∧ (r.a : ℝ) / 80 ≤ d ∧ d ≤ r.b / (80:ℝ)

theorem box_eq (U d : ℝ) :
    box.has U d ↔ 3/2 ≤ U ∧ U ≤ 3 ∧ -(1/10) ≤ d ∧ d ≤ 13/20 := by
  norm_num [Box.has,box]

def Band.raw (b : Band) (p : Plane) (U d : ℝ) : RForm b.size :=
  fun i j => b.t i j + d * b.d i j +
    if j = i then (b.weight i : ℝ) * (U*b.double i + p.eval U d) else 0

def Band.lowerBound (b : Band) (p : Plane) (U d : ℝ) :=
  ∀ z, 0 ≤ quad (b.raw p U d) z

theorem Band.at_vertex (b : Band) (p : Plane) (h : 0 < p.den) (u d : ℤ)
    (hc : certify (b.fixed p u d) = true) :
    b.lowerBound p (u/80) (d/80) := by
  have hp : 0 < (p.den : ℝ) := by exact_mod_cast h
  refine scale_certified hc (a := 80 * p.den) (by positivity) ?_
  intro i j
  simp only [asReal,fixed,Plane.raw,raw,Plane.eval]
  split <;> push_cast <;> field_simp; ring

theorem quad_affine {n : ℕ} (A B C : RForm n) (t : ℝ)
    (he : ∀ i j, C i j = (1-t) * A i j + t * B i j) (z : Fin n → ℝ) :
    quad C z = (1-t) * quad A z + t * quad B z := by
  simp only [quad,he,add_mul,sum_add_distrib,mul_add,Finset.mul_sum]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem Band.affine (b : Band) (p : Plane) {u v d e t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : b.lowerBound p u d) (h' : b.lowerBound p v e) :
    b.lowerBound p ((1-t)*u+t*v) ((1-t)*d+t*e) := by
  intro z
  rw [quad_affine (b.raw p u d) (b.raw p v e) _ t ?_ z]
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (h z)) (mul_nonneg ht (h' z))
  · intro i j
    unfold raw Plane.eval
    split <;> ring

theorem interp {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a+t*b = x := by
  rcases (ha.trans hb).eq_or_lt with e|e
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  have h := sub_pos.mpr e
  exact ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) h.le,
    (div_le_one h).mpr (by linarith),by field_simp; ring⟩

theorem Band.at_box (b : Band) (p : Plane) (r : Box) {U d : ℝ} (hr : r.has U d)
    (h : b.vertices p r = true) : b.lowerBound p U d := by
  simp only [vertices, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,ha⟩,hb⟩,hc⟩,hd⟩ := h
  have ra := b.at_vertex p hp _ _ ha
  have rb := b.at_vertex p hp _ _ hb
  have rc := b.at_vertex p hp _ _ hc
  have rd := b.at_vertex p hp _ _ hd
  obtain ⟨t,ht,ht',et⟩ := interp hr.1 hr.2.1
  obtain ⟨s,hs,hs',es⟩ := interp hr.2.2.1 hr.2.2.2
  have hh (w y : ℝ) : (1-w)*y+w*y=y := by ring
  have ha' := b.affine p hs hs' ra rb
  have hb' := b.affine p hs hs' rc rd
  rw [hh,es] at ha' hb'
  have h := b.affine p ht ht' ha' hb'
  rwa [hh t d,et] at h

theorem Band.lowerBound.good {b : Band} {p : Plane} {U d X Y δ : ℝ}
    (h : b.lowerBound p U d) (hw : ∀ i, 0 ≤ b.weight i)
    (he : p.eval U d ≤ off b.ne X Y δ) : b.good U d X Y δ := by
  intro z
  refine (h z).trans (sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold raw coe
  split
  · next hj =>
    subst j
    have hp : 0 ≤ (b.weight i : ℝ) := by exact_mod_cast hw i
    linarith [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr he)) (sq_nonneg (z i))]
  · exact le_rfl

end
end Local
end Plaquette
