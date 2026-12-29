module

public import Plaquette.Nut

/-! Triviality of the spin representation on the unique ground line. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Nut

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {v : X → Bool → I} {H G : Op I}

def Pure (v : X → Bool → I) (H : Op I) :=
  ∃ (e : ℝ) (x : Fock I → ℝ), Cedar.Line H x e ∧
    (∀ s, x s ≠ 0 → 2*s.card = Fintype.card I) ∧ ∀ b, L v b *ᵥ x = 0

theorem fixed {e : ℝ} {x : Fock I → ℝ} (hv : Separate v)
    (h : Scalar v H) (hx : Cedar.Line H x e) (b : Bool) : L v b *ᵥ x = 0 := by
  obtain ⟨u,hu⟩ := Plum.symmetry hx (h b).symm
  obtain ⟨w,hw⟩ := Plum.symmetry hx (h (!b)).symm
  have hz : (N v b - N v (!b)) *ᵥ x = 0 := by
    rw [← angular hv,bracket,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      hw,hu,mulVec_smul,mulVec_smul,hu,hw,smul_comm,sub_self]
  have hd := congrArg (fun A => A *ᵥ x) (drift hv b)
  change bracket (L v b) (N v b - N v (!b)) *ᵥ x = ((-2:ℝ) • L v b) *ᵥ x at hd
  rw [bracket,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,hz,mulVec_zero,
    hu,mulVec_smul,hz,smul_zero,sub_zero,smul_mulVec] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_left (by norm_num)

theorem ground_pure (hv : Separate v) (h : Scalar v H) (hh : Plum.Half H) : Pure v H := by
  obtain ⟨e,x,hx,hn⟩ := hh
  exact ⟨e,x,hx,hn,fixed hv h hx⟩

end Nut
end Plaquette
