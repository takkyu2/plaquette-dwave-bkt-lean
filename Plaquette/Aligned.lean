module

public import Plaquette.Preparation
public import Plaquette.Cooling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A trial on all the electron modes, polarized along the physical
real part of the d-wave pair on every square. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


def ray (p : Bool) : Vec := Real.sqrt (1/2) • (atom false + polarity p • atom true)

theorem ray_norm (p : Bool) : ray p ⬝ᵥ ray p = 1 := by
  rw [ray,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← sq,Real.sq_sqrt (by norm_num)]
  cases p <;> norm_num [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    atom,norm_state,polarity]

theorem ray_even (p : Bool) : parity *ᵥ ray p = ray p := by
  rw [ray,mulVec_smul,mulVec_add,mulVec_smul,atom_even,atom_even]

theorem ray_ground (p : Bool) : exactH *ᵥ ray p = 0 := by
  simp only [ray,mulVec_smul,mulVec_add,atom_zero,smul_zero,zero_add]

theorem ray_sieve (p : Bool) : sieve *ᵥ ray p = ray p := by
  simp only [ray,mulVec_smul,mulVec_add,atom_at]

theorem ray_dot (p a : Bool) :
    atom a ⬝ᵥ ray p = Real.sqrt (1/2) * aligned p a := by
  cases a <;> simp [ray,dotProduct_add,dotProduct_smul,atom,norm_state,aligned]

theorem ray_unit (p a b : Bool) :
    ray p ⬝ᵥ (unit a b *ᵥ ray p) = aligned p a * aligned p b / 2 := by
  rw [unit,vecMulVec_mulVec,dotProduct_smul]
  change (ray p ⬝ᵥ atom a) * (atom b ⬝ᵥ ray p) = _
  rw [dotProduct_comm (ray p),ray_dot,ray_dot]
  linarith only [congrArg (fun x => x * aligned p a * aligned p b)
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2))]

def pointing (p : Bool) := vecMulVec (ray p) (ray p)

theorem pointing_even (p : Bool) : Commute parity (pointing p) := by
  rw [Commute,SemiconjBy,pointing,mul_vecMulVec,ray_even,vecMulVec_mul,
    ← mulVec_transpose,parity_sym.eq,ray_even]

theorem pointing_proj (p : Bool) : Projection (pointing p) where
  symm := transpose_vecMulVec _ _
  idem := by rw [pointing,vecMulVec_mul_vecMulVec,ray_norm]; simp

theorem pointing_cut (p : Bool) (X : Op Orb) :
    pointing p * X * pointing p = (ray p ⬝ᵥ (X *ᵥ ray p)) • pointing p := by
  rw [Matrix.mul_assoc,pointing,mul_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_smul]


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


def Aligned (μ : Sq κ →ₗ[ℝ] ℝ) :=
  ∀ i, ∀ {A : Op Orb}, Commute parity A →
    μ ((G.site i).atSite A) = ray (G.odd i) ⬝ᵥ (A *ᵥ ray (G.odd i))

theorem exists_aligned [Fintype I] [Nonempty κ] : ∃ μ, Law μ ∧ G.Aligned μ := by
  suffices ∀ d : Finset I, ∃ μ, Law μ ∧ ∀ i ∈ d, ∀ {A : Op Orb}, Commute parity A →
      μ ((G.site i).atSite A) = ray (G.odd i) ⬝ᵥ (A *ᵥ ray (G.odd i)) by
    obtain ⟨μ,h,h'⟩ := this univ
    exact ⟨μ,h,fun i => h' i (mem_univ i)⟩
  intro d
  induction d using Finset.induction_on with
  | empty => exact ⟨G.avg 0 0,G.law _ _,by simp⟩
  | @insert i d hi ih =>
    obtain ⟨μ,h,h'⟩ := ih
    refine ⟨prepare μ (G.site i) (ray (G.odd i)),h.prepare_pure _ (ray_norm _),?_⟩
    intro j hj A ha
    rcases mem_insert.mp hj with rfl|hj
    · exact h.prepare_at _ _ _
    · rw [prepare_off _ (G.outside (show i ≠ j by rintro rfl; contradiction)) (ray_norm _) ha]
      exact h' _ hj ha

variable {G} {μ : Sq κ →ₗ[ℝ] ℝ} (ha : G.Aligned μ)

include ha

theorem Aligned.at_one (i : I) : μ ((G.site i).atSite (pointing (G.odd i))) = 1 := by
  rw [ha i (pointing_even _),pointing,vecMulVec_mulVec,ray_norm]
  simp [ray_norm]

theorem Aligned.cold (h : Law μ) : G.Cold μ 0 := by
  intro i
  rw [Rep.Q,map_sub,Rep.P,ha i sieve_even,ray_sieve,ray_norm,h.one]
  norm_num

theorem Aligned.factor (h : Law μ) (i : I) (X : Op Orb) (B : Sq κ)
    (hb : Commute ((G.site i).atSite (pointing (G.odd i))) B) :
    μ ((G.site i).atSite X * B) = (ray (G.odd i) ⬝ᵥ (X *ᵥ ray (G.odd i))) * μ B := by
  let P := (G.site i).atSite (pointing (G.odd i))
  have hp : Projection P := (G.site i).proj (pointing_proj _)
  have ht (Y : Sq κ) : μ Y = μ (P*Y*P) := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    have he := h.tail_replace hp Y
    rw [map_sub,h.one,show μ P = 1 from ha.at_one i] at he
    simpa using he
  have hs : μ (P*B) = μ B := by rw [ht B,hb.eq,Matrix.mul_assoc,hp.idem]
  rw [ht,← Matrix.mul_assoc,Matrix.mul_assoc _ B P,hb.symm.eq,← Matrix.mul_assoc _ P]
  unfold P at *
  rw [← map_mul,← map_mul,pointing_cut,map_smul,Matrix.smul_mul,map_smul,hs,smul_eq_mul]

end Net
end Lattice
end Plaquette
