module

public import Plaquette.PacketHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An explicit support predicate and the exact factorization of heat over distant labels. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

inductive On (X : Label n) (a : ℕ) : Packet n → Prop
  | single (m : ℤ) {f g : Face n} (hf : Lives X a f) (hg : Lives X a g) :
      On X a (mon (tag m f g))
  | add {P Q : Packet n} (p : On X a P) (q : On X a Q) : On X a (P+Q)
  | scale {P : Packet n} (p : On X a P) (c : ℂ) : On X a (c • P)

variable {P Q : Packet n} {d r : ℕ}

theorem On.of_paid (d : Paid s j X z m I η p q) :
    On X (margin j + 2) (mon z) := by
  rw [d.write]
  exact .single _ d.realPart.locality d.imagPart.locality

theorem On.unit (X : Label n) (a : ℕ) : On X a 1 := by
  have hz : Lives X a 0 := fun _ h => absurd rfl h
  rw [← mon_zero n,← tag_zero]
  exact .single _ hz hz

theorem On.zero (X : Label n) (a : ℕ) : On X a 0 := by
  simpa using (On.unit X a).scale 0

theorem On.mono (h : On X a P) (hxy : X ⊆ Y) (ha : a ≤ d) : On Y d P := by
  induction h with
  | single m hf hg => exact .single m (hf.mono ha hxy) (hg.mono ha hxy)
  | add _ _ ih ik => exact ih.add ik
  | scale _ c ih => exact ih.scale c

theorem On.mul (h : On X a P) (k : On X a Q) : On X a (P*Q) := by
  induction h with
  | add _ _ ih ik => rw [add_mul]; exact ih.add ik
  | scale _ c ih => rw [smul_mul_assoc]; exact ih.scale c
  | single m hf hg =>
    induction k with
    | add _ _ ih ik => rw [mul_add]; exact ih.add ik
    | scale _ c ih => rw [mul_smul_comm]; exact ih.scale c
    | single l hu hv =>
      rw [mon_mul,← tag_add]
      exact .single _ (hf.add hu) (hg.add hv)

theorem On.diagonal (h : On X a P) (f : Tagged n → ℂ) : On X a (diagon f P) := by
  induction h with
  | single m hf hg => rw [diagon_unit]; exact (On.single m hf hg).scale _
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | scale _ c ih => rw [map_smul]; exact ih.scale c

theorem On.factor {C : Height.Op n} (h : On X a P) (k : On Y a Q)
    (hf : Far d X Y) (hc : Localized r C) (hs : C.IsSymm) (he : a+a+r ≤ d) :
    evolve C (P*Q) = evolve C P * evolve C Q := by
  induction h with
  | add _ _ ih ik => rw [add_mul,map_add,map_add,ih,ik,add_mul]
  | scale _ c ih => rw [smul_mul_assoc,map_smul,ih,map_smul,smul_mul_assoc]
  | single m hx hy =>
    induction k with
    | add _ _ ih ik => rw [mul_add,map_add,map_add,ih,ik,mul_add]
    | scale _ c ih => rw [mul_smul_comm,map_smul,ih,map_smul,mul_smul_comm]
    | single l hu hv =>
      rw [mon_mul,← tag_add,evolve_unit,evolve_unit,evolve_unit,cook_eq hs,
        cook_eq hs,cook_eq hs,heat_factor hs ⟨hx.bil hu hf hc he,hx.bil hv hf hc he,
          hy.bil hu hf hc he,hy.bil hv hf hc he⟩,smul_mul_assoc,mul_smul_comm,smul_smul,
          mon_mul,tag_add]

theorem On.factor_part (hj : j ≤ k) (h : On X (margin j+2) P)
    (u : On Y (margin j+2) Q) (hf : Far (apart k) X Y) :
    evolve (part n j k) (P*Q) = evolve (part n j k) P * evolve (part n j k) Q := by
  refine h.factor u hf (part_local n hj) (part_symm ..) ?_
  unfold margin apart
  have := span_mono hj
  have := span_pos j
  omega

end Test
end Plaquette
