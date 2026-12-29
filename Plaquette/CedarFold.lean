module

public import Plaquette.CedarPull
public import Plaquette.CedarLine
public import Plaquette.CedarSimple
import Mathlib.Tactic.Linarith

/-! A simple ground line with nonzero diagonal amplitudes in the reflected basis. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

open Plaquette.Lattice.Time
variable {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty κ] [Nonempty τ]
  {s : Signed (κ × κ) τ} {H : Sq τ} {a : ℝ}

theorem descend (hp : s.push (lift A T r) = -(H + a • 1)) (h : H.IsSymm)
    (hc : C.PosDef) (he : action A T r C = e • C) :
    e ≤ -(lowest h + a) := by
  obtain ⟨x,hx⟩ := (onto s).2 C.vec
  have hx' : x ≠ 0 := by
    intro hz
    have hv : C.vec = 0 := hx.symm.trans ((pull_zero s x).mpr hz)
    exact hc.isUnit.ne_zero (vec_eq_zero_iff.mp hv)
  have he' : H *ᵥ x = (-e-a) • x := by
    rw [shift_pull s hp,hx,unfold_vec,he,vec_smul,sub_add_cancel,neg_neg]
  have hb := bottom_bound h x
  rw [he',dotProduct_smul,smul_eq_mul] at hb
  have hn := lt_of_le_of_ne (quad_self x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx'))
  linarith only [le_of_mul_le_mul_right hb hn]

theorem coordinates (hp : s.push (lift A T r) = -(H + a • 1)) (h : H.IsSymm)
    (hr : ∀ i, 0 < r i) (hg : Generates A T) (hc : C.PosDef) (he : action A T r C = e • C)
    {x : τ → ℝ} (hx : H *ᵥ x = lowest h • x) :
    ∃ z : ℝ, s.pull x = z • C.vec := by
  by_cases hz : x = 0
  · exact ⟨0,by rw [zero_smul,(pull_zero s x).mpr hz]⟩
  obtain ⟨Y,hy⟩ := vec_bijective.surjective (s.pull x)
  have hu := (shift_pull s hp _ _).mp hx
  rw [← hy,unfold_vec,← vec_smul,vec_inj] at hu
  have hn : Y ≠ 0 := by rw [ne_eq,← vec_eq_zero_iff,hy,pull_zero]; exact hz
  obtain ⟨_,z,rfl⟩ := simple (pull_symm s hp h) hr hg hc he hn hu (descend hp h hc he)
  exact ⟨z,by rw [← hy,vec_smul]⟩

theorem reflected (hp : s.push (lift A T r) = -(H + a • 1)) (h : H.IsSymm)
    (hr : ∀ i, 0 < r i) (hg : Generates A T) :
    ∃ x, Line H x (lowest h) ∧ ∀ i, x (s.perm (i,i)) ≠ 0 := by
  obtain ⟨C,hc,e,he⟩ := exists_positive (pull_symm s hp h) hg hr
  let j := Classical.choose (exists_bottom h)
  let x := mode h j
  have hx : H *ᵥ x = lowest h • x := mode_eigen h j
  have hn : x ⬝ᵥ x = 1 := mode_norm h j
  obtain ⟨z,hz⟩ := coordinates hp h hr hg hc he hx
  have hnz : z ≠ 0 := by
    intro hv
    rw [hv,zero_smul,pull_zero] at hz
    simp [hz] at hn
  refine ⟨x,line_of_unique h hn hx ?_,?_⟩
  · intro y hy
    obtain ⟨t,ht⟩ := coordinates hp h hr hg hc he hy
    refine ⟨t/z,(onto s).1 ?_⟩
    rw [pull_scale,hz,smul_smul,div_mul_cancel₀ _ hnz,ht]
  intro i hi
  have hv := congrFun hz (i,i)
  change s.phase (i,i) * x (s.perm (i,i)) = z * C i i at hv
  rw [hi,mul_zero] at hv
  exact mul_ne_zero hnz hc.diag_pos.ne' hv.symm

end Cedar
end Plaquette
