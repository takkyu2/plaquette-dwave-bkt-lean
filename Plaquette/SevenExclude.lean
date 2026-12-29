module

public import Plaquette.SevenModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Two coordinates exclude a third low mode. Their nonzero overlap with
the respective eigenvectors follows from the same form bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

def bottom : ℝ := -12.47701
def Clear (A : Op Orb) (z : Vec) := bottom * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z)
def Barrier (A : Op Orb) := ∀ z : Vec, readV z first = 0 → readV z second = 0 → Clear A z

variable {A : Op Orb} {x y z : Vec} {E r : ℝ}

theorem six_first : total (occ first) = 6 := by
  rw [total_eq,← count_eq,← count_eq]
  norm_num [show count first false = 3 by decide,show count first true = 3 by decide]

theorem eight_second : total (occ second) = 8 := by
  rw [total_eq,← count_eq,← count_eq]
  norm_num [show count second false = 4 by decide,show count second true = 4 by decide]

theorem zero_other {s : Word} (u : Ground A x r E) (g : total (occ s) ≠ r) :
    readV x s = 0 := by
  by_contra q
  exact g (at_charge u.charge q)

theorem Ground.nonclear (u : Ground A x r E) : ¬Clear A x := by
  rw [Clear,u.unit,u.eigen,dotProduct_smul,smul_eq_mul,u.unit,bottom]
  linarith only [u.upper]

theorem symm_dot (a : A.IsSymm) (u v : Vec) : u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,a.eq]

theorem peel_one (a : A.IsSymm) (u : Ground A x r E) (o : x ⬝ᵥ z = 0)
    (t : ℝ) (h : Clear A (z - t • x)) : Clear A z := by
  have g : x ⬝ᵥ (A *ᵥ z) = 0 := by
    rw [symm_dot a,u.eigen,smul_dotProduct,o,smul_zero]
  have k := dotProduct_comm z x
  rw [o] at k
  simp only [Clear,mulVec_sub,mulVec_smul,u.eigen,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,g,k,o,u.unit] at h
  have m : 0 ≤ (bottom-E)*t^2 :=
    mul_nonneg (by unfold bottom;linarith only [u.upper]) (sq_nonneg _)
  unfold Clear
  linarith only [h,m]

structure Couple (A : Op Orb) (x y : Vec) (E : ℝ) : Prop where
  symm : A.IsSymm
  six : Ground A x 6 E
  eight : Ground A y 8 E
  above (z : Vec) : x ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 → Clear A z

theorem exclude (a : A.IsSymm) (b : Barrier A) (u : Ground A x 6 E)
    (v : Ground A y 8 E) : Couple A x y E := by
  have h := zero_other u (s := second) (by rw [eight_second];norm_num)
  have k := zero_other v (s := first) (by rw [six_first];norm_num)
  have c : readV x first ≠ 0 := fun e => u.nonclear (b _ e h)
  have d : readV y second ≠ 0 := fun e => v.nonclear (b _ k e)
  refine ⟨a,u,v,?_⟩
  intro z p q
  apply peel_one a u p (readV z first / readV x first)
  refine peel_one a v ?_ (readV z second / readV y second) ?_
  swap
  · apply b
    · change readV z first - _ * readV x first - _ * readV y first = _
      rw [k,mul_zero,sub_zero,div_mul_cancel₀ _ c,sub_self]
    · change readV z second - _ * readV x second - _ * readV y second = _
      rw [h,mul_zero,sub_zero,div_mul_cancel₀ _ d,sub_self]
  · rw [dotProduct_sub,q,dotProduct_smul,charge_orth v.charge u.charge (by norm_num),
      smul_zero,sub_zero]

end Seven
end Plaquette
