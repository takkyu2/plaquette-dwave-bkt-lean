module

public import Plaquette.MarkStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Products of absolutely convergent Laurent series on disjoint supports. No positivity of their Fourier coefficients is used. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology Harmonic Seed.Coat
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F G : (E → ℂ) → ℂ} {a b : Freq E → ℂ} {C L c R ξ δ ε x : ℝ} {k : ℕ}

structure LocalSeries (A : Finset E) (F : (E → ℂ) → ℂ) (a : Freq E → ℂ) : Prop where
  series : Laurent F a
  support : ∀ j, a j ≠ 0 → On A j

omit [Fintype E] in
theorem cut_twice (h : D ⊆ A) (j : Freq E) : cut D (cut A j) = cut D j := by
  funext e; by_cases he : e ∈ D
  · simp [cut,he,h he]
  simp [cut,he]

def fuse (a b : Freq E → ℂ) (j : Freq E) :=
  grouped (fun p : Freq E × Freq E => p.1 + p.2) (fun p => a p.1 * b p.2) j

omit [DecidableEq E] in
theorem merge_series (hf : Laurent F a) (hg : Laurent G b) :
    Laurent (fun z => F z * G z) (fuse a b) := by
  intro z
  refine combine_mul (fun p : Freq E × Freq E => p.1 + p.2)
    (fun p => a p.1 * b p.2) (fun j => Complex.exp (phase j z)) ?_
  refine ((hf z).mul (hg z) (summable_mul_of_summable_norm (hf z).summable.norm
    (hg z).summable.norm)).congr_fun fun i => ?_
  rw [phase_add,Complex.exp_add]
  ring

theorem LocalSeries.mul (hf : LocalSeries A F a) (hg : LocalSeries D G b) :
    LocalSeries (A ∪ D) (fun z => F z * G z) (fuse a b) := by
  refine ⟨merge_series hf.series hg.series,?_⟩
  intro j hj e he
  by_contra h
  refine hj (group_zero _ _ ?_)
  rintro ⟨s,t⟩ rfl
  rcases eq_or_ne (a s) 0 with h₁ | h₁
  · exact mul_eq_zero_of_left h₁ _
  rcases eq_or_ne (b t) 0 with h₂ | h₂
  · exact mul_eq_zero_of_right _ h₂
  have hi := hf.support s h₁ e (fun hu => he (mem_union_left _ hu))
  have hi' := hg.support t h₂ e (fun hu => he (mem_union_right _ hu))
  exact (h (by simp [hi,hi'])).elim

theorem LocalSeries.separate (hf : LocalSeries A F a) (hg : LocalSeries D G b)
    (hd : Disjoint A D) {j : Freq E} (hj : On (A ∪ D) j) :
    fuse a b j = a (cut A j) * b (cut D j) := by
  let w : {p : Freq E × Freq E // p.1+p.2=j} := ⟨(cut A j,cut D j),cut_union hd hj⟩
  unfold fuse grouped
  rw [tsum_eq_single w]
  rintro ⟨⟨s,t⟩,h⟩ hne
  rcases eq_or_ne (a s) 0 with h₁ | h₁
  · exact mul_eq_zero_of_left h₁ _
  rcases eq_or_ne (b t) 0 with h₂ | h₂
  · exact mul_eq_zero_of_right _ h₂
  have hp := cut_pair hd (hf.support s h₁) (hg.support t h₂)
  change s+t=j at h
  rw [h] at hp
  exact (hne (Subtype.ext (Prod.ext hp.1.symm hp.2.symm))).elim

end Beads
end Plaquette
