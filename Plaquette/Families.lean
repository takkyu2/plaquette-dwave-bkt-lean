module

public import Plaquette.Component
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The sum of the weights 2^(-number of forbidden edges) is exactly one.
This identity counts supports only. It uses no signs of quantum matrix elements. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Plaquette
namespace Net

variable {n : ℕ} {s c : Finset (Bond n)} {x y : Site n}

def roots (x : Site n) := (univ : Finset (Bond n)).powerset.filter (fun c => comp c x = c)

@[simp] theorem mem_roots : c ∈ roots x ↔ comp c x = c := by simp [roots]

theorem group {A : Type} [AddCommMonoid A] (x : Site n)
    (g : Finset (Bond n) → Finset (Bond n) → A) :
    ∑ s ∈ (univ : Finset (Bond n)).powerset, g (comp s x) s =
      ∑ c ∈ roots x, ∑ v ∈ (outside x c).powerset, g c (c ∪ v) := by
  have hm (s : Finset (Bond n)) (_ : s ∈ univ.powerset) : comp s x ∈ roots x :=
    mem_roots.mpr (comp_id _ _)
  rw [← sum_fiberwise_of_maps_to (g := fun s => comp s x) hm]
  refine sum_congr rfl fun c hc => Eq.symm ?_
  have h := mem_roots.mp hc
  refine sum_bij (fun v _ => c ∪ v) (fun v hv =>
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),comp_union h (mem_powerset.mp hv)⟩)
    ?_ ?_ (fun v hv => by rw [comp_union h (mem_powerset.mp hv)])
  · intro v hv w hw he
    have e := congrArg (fun u : Finset (Bond n) => u \ c) he
    simpa only [union_sdiff_cancel_left ((disjoint_out x c).mono_right (mem_powerset.mp hv)),
      union_sdiff_cancel_left ((disjoint_out x c).mono_right (mem_powerset.mp hw))] using e
  · intro s hs
    have e := (mem_filter.mp hs).2
    subst c
    exact ⟨s \ comp s x, mem_powerset.mpr (rest_out s x),union_sdiff_of_subset (comp_sub s x)⟩

def mass (x : Site n) (c : Finset (Bond n)) : ℝ := (1/2 : ℝ)^(forbidden x c).card

theorem mass_pos (x : Site n) (c : Finset (Bond n)) : 0 < mass x c := by
  unfold mass; positivity

theorem total_mass (x : Site n) : ∑ c ∈ roots x, mass x c = 1 := by
  have h := group x (fun _ _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset, Nat.cast_pow,
    Nat.cast_ofNat] at h
  apply mul_right_cancel₀ (by positivity : (2 : ℝ)^(univ : Finset (Bond n)).card ≠ 0)
  rw [sum_mul, one_mul, eq_comm]
  refine h.trans (sum_congr rfl (fun c _ => ?_))
  have e : (outside x c).card + (forbidden x c).card = (univ : Finset (Bond n)).card :=
    card_sdiff_add_card_eq_card (subset_univ _)
  rw [← e, pow_add, mass, one_div, inv_pow]
  field_simp

theorem Walk.distance (h : Walk s x y) : R (y-x) ≤ s.card := by
  let r (z : Site n) := R (z-x)
  have sub : range (R (y-x)) ⊆ s.image (fun e => min (r e.1) (r (tip e))) := by
    intro j hj
    have hj' : j < r y := mem_range.mp hj
    have hx : r x = 0 := by simp [r,R_zero]
    by_contra hne
    have hh := h.const (fun z => decide (r z ≤ j)) (by
      intro e he
      have b : r (tip e) ≤ r e.1 + 1 ∧ r e.1 ≤ r (tip e) + 1 := by
        unfold tip r
        rw [add_sub_right_comm]
        exact R_step _ _
      have a : min (r e.1) (r (tip e)) ≠ j := fun a => hne (mem_image.mpr ⟨e,he,a⟩)
      have : (r e.1 ≤ j) = (r (tip e) ≤ j) := propext (by omega)
      simp only [this])
    simp [hx, hj'.not_ge] at hh
  simpa using (card_le_card sub).trans card_image_le

theorem Walk.distance_comp (h : Walk s x y) : R (y-x) ≤ (comp s x).card :=
  h.reduce.distance

theorem separate (h : ¬ Walk s x y) : ∃ f : Site n → ℝ,
    f x = 1 ∧ f y = 0 ∧ ∀ e ∈ s, f (tip e) = f e.1 := by
  refine ⟨fun z => if Walk s x z then 1 else 0, ite_eq_left .refl, ite_eq_right h, ?_⟩
  intro e he
  exact if_congr ⟨Walk.back he,Walk.step he⟩ rfl rfl

def strip (i : Bool) (k : Coord n) (x : Site n) : ℝ :=
  if (coord i x).val ≤ k.val then 1 else 0

theorem strip_diff (i : Bool) (k : Coord n) (e : Bond n) (h : coord i e.1 ≠ k) :
    strip i k (tip e) - strip i k e.1 = cross i (e,false) := by
  have h' : (coord i e.1).val ≠ k.val := by
    intro hw
    apply h
    rw [← ZMod.natCast_zmod_val (coord i e.1), hw,ZMod.natCast_zmod_val]
  unfold strip cross
  rw [coord_tip]
  by_cases he : e.2 = i
  · rw [ite_eq_left he, plus_one_val]
    have := (coord i e.1).val_lt
    have := k.val_lt
    simp only [he, true_and, Bool.false_eq_true, ite_false]
    split_ifs <;> first | omega | norm_num
  · simp [he]

/-- A short cluster misses a whole seam. The potential realizing the original
seam on the cluster can be chosen zero at both ends of every exterior bond. -/
theorem local_seam (i : Bool) (x : Site n) (h : c.card < side n) :
    ∃ f : Site n → ℝ, (∀ e ∈ c, f (tip e) - f e.1 = cross i (e,false)) ∧
      ∀ e ∈ outside x c, f (tip e) - f e.1 = 0 := by
  have hc : (c.image (fun e => coord i e.1)).card < (univ : Finset (Coord n)).card := by
    rw [card_univ, ZMod.card]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨fun z => if z ∈ insert x (vertices c) then strip i k z else 0,?_,?_⟩
  · intro e he
    dsimp only
    rw [ite_eq_left (mem_insert_of_mem (right he)), ite_eq_left (mem_insert_of_mem (left he))]
    exact strip_diff i k e (fun a => hk (mem_image.mpr ⟨e,he,a⟩))
  · intro e he
    obtain ⟨a,b⟩ := mem_outside.mp he
    simp [a,b]

end Net
end Plaquette
