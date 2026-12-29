module

public import Plaquette.WordShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Regroup arbitrary compatible choices of nearby harmonics into the connected initial activities. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} [DecidableEq α] {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}

def block (s : ℝ) (I : Flow n) (φ : Face n) (H : Contact α) (W : α → Word n)
    (c : α → ℂ) (A : Finset α) := term H c A • letter s I φ (∑ i ∈ A, W i)

def bunch (L : α → Label n) (E : Finset α) := zones (graph (reach 0) L) E

def feed (s : ℝ) (I : Flow n) (φ : Face n) (H : Contact α) (L : α → Label n)
    (E : Finset α) (W : α → Word n) (c : α → ℂ) : Batch n :=
  press (region L) (block s I φ H W c) (bunch L E)

structure Layout (H : Contact α) (L : α → Label n) (E : Finset α) (W : α → Word n) : Prop where
  allowed : ∀ i ∈ E, L i ∈ labels n 0
  site : ∀ i ∈ E, Local (L i) (W i)
  close : ∀ i ∈ E, ∀ l ∈ E, H.hit i l → (graph (reach 0) L).hit i l

variable (g : Layout H L E W)
include g

omit [DecidableEq α] in
theorem Layout.localSum (ha : A ⊆ E) : Local (region L A) (∑ i ∈ A, W i) :=
  Local.sum fun i hi => (g.site i (ha hi)).mono (into_region L hi)

theorem Layout.factor (s : ℝ) (I : Flow n) (φ : Face n) (c : α → ℂ) :
    Factor (graph (reach 0) L) E (block s I φ H W c) := by
  refine ⟨by simp [block,letter_zero],?_⟩
  intro A ha B hb hab
  have he : Apart H A B := fun i hi l hl e => hab _ hi _ hl (g.close _ (ha hi) _ (hb hl) e)
  rw [block,block,block,he.term,sum_union he.disjoint,
    sparse_letter (g.localSum ha) (g.localSum hb) (apart_region hab),smul_mul_assoc,
    mul_smul_comm,smul_smul]

omit [DecidableEq α] in
theorem Layout.group (ha : A ∈ bunch L E) : region L A ∈ labels n 0 :=
  mem_labels.mpr (link_region (fun _ hi =>
    mem_labels.mp (g.allowed _ ((mem_zones.mp ha).1 hi))) (mem_zones.mp ha).2)

theorem Layout.join (s : ℝ) (I : Flow n) (φ : Face n) (c : α → ℂ) :
    assembly 0 (feed s I φ H L E W c) = total (block s I φ H W c) E := by
  rw [(g.factor s I φ c).collect]
  exact (gas_press (H:=Coarse.band n (reach 0)) (D:=bunch L E) (p:=region L) (S:=labels n 0)
    (fun A ha _ _ => region_contact (mem_zones.mp ha).2.1 (fun _ hi =>
      (mem_labels.mp (g.allowed _ ((mem_zones.mp ha).1 hi))).1)) (fun _ => g.group) _).symm

theorem Layout.value (hs : 0 < s) (I : Flow n) (φ : Face n) (c : α → ℂ) :
    Coarse.read 0 (feed s I φ H L E W c) =
      ∑ A ∈ E.powerset, term H c A * onScale s I φ (∑ i ∈ A, W i).1 0 (∑ i ∈ A, W i).2 := by
  rw [Coarse.read,g.join,total]
  change Test.collect _ _ = _
  rw [map_sum]
  exact sum_congr rfl fun A _ => (act_smul ..).trans (by rw [read_letter hs])

end Seed
end Plaquette
