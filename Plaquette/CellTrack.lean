module

public import Plaquette.CellTry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Update the physical unmarked vertex by one pulse or a free propagation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

def Track (E : Corner (Deck J) κ) (K : Double J) (r γ c s : ℝ)
    (D : Finset (Tag J)) (z : Seen (Tag J)) (X : Sq κ) (a : ℝ) : Prop :=
  ∃ V, Ride E K c s X V ∧ Recorded K r γ D z s V a

theorem scalar_ride [Nonempty κ] (E : Corner (Deck J) κ) (K : Double J) (c : ℝ)
    (ha : |a| ≤ 1) : Ride E K c 0 (a • 1) (a • 1) := by
  have hh : ‖a • (1:Sq κ)‖ ≤ 1 := by rwa [norm_smul,Real.norm_eq_abs,norm_one,mul_one]
  refine ⟨by rw [Matrix.smul_mul,one_mul,map_smul];rfl,
    (Commute.one_left _).smul_left _,?_,.mark (by
      rwa [norm_smul,Real.norm_eq_abs,norm_one,mul_one])⟩
  rw [mul_zero,Real.exp_zero]
  simpa using product_le hh (short E.proj.compl)

variable [Nonempty κ] {K : Double J}

theorem one_event (E : Corner (Deck J) κ) (K : Double J) (c : ℝ)
    (h : Setting t q w r γ) (i : Tag J) (A : Note) (on : Bool) :
    Ride E K c 0 (event E r γ i A on) (letter r γ i A on) := by
  cases on
  · exact scalar_ride E K c (A.sample_abs h)
  exact Ride.mark ((tag_norm ..).trans A.norm)

omit [Nonempty κ] in
theorem Track.begin (E : Corner (Deck J) κ) (K : Double J) (r γ c : ℝ)
    (D : Finset (Tag J)) : Track E K r γ c 0 D (some ∅) 1 1 :=
  ⟨_,Ride.start _ _ _,Recorded.start _ _ _ _⟩

omit [Nonempty κ] in
theorem Track.free (h : Track E K r γ (a-b) s D z X v) (hx : H.IsSymm)
    (hK : H*E.P = E.op K) (hu : ∀ μ, Law μ → μ (H + b • (1-E.P)) ≤ a) (ht : 0 ≤ u) :
    Track E K r γ (a-b) (s+u) D z (waitFor H u * X) v := by
  obtain ⟨V,hr,hv⟩ := h
  have hh := (Ride.free hx hK hu ht).cat hr
  rw [add_comm u] at hh
  exact ⟨_,hh,hv.free ht⟩

theorem Track.pulse (h : Track E K r γ c s D z X v) (ht : Setting t q w r γ)
    (i : Tag J) (A : Note) (on : Bool) :
    Track E K r γ c s D (hit D i z) (event E r γ i A on * X) (A.sample r γ*v) := by
  obtain ⟨V,hr,hv⟩ := h
  have hh := (one_event E K c ht i A on).cat hr
  rw [zero_add] at hh
  exact ⟨_,hh,hv.pulse ht i A on⟩

end Cellar
end Plaquette
