module

public import Plaquette.High
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Differentiate only one connected component at a time.
Each non-empty component has one chosen root, without selecting a preferred
orientation of transfer or tracing out any degrees of freedom. -/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Plaquette
namespace Net

variable {n : ℕ}

def key (s : Finset (Bond n)) : Site n :=
  if h : s.Nonempty then h.choose.1 else 0

def patch (x : Site n) (s : Finset (Bond n)) (d : LinkField n) : LinkField n :=
  fun e => if key s = x ∧ e ∈ s then d e else 0

theorem patch_split (s : Finset (Bond n)) (d : LinkField n) (e : Bond n) (he : e ∈ s) :
    (∑ x, patch x (comp s x) d) e = d e := by
  have hs : (comp s e.1).Nonempty := ⟨e,mem_comp.mpr ⟨he,.refl⟩⟩
  have w : Walk s e.1 (key (comp s e.1)) := by
    rw [key,dite_eq_left hs]
    exact (mem_comp.mp hs.choose_spec).2
  rw [Finset.sum_apply,sum_eq_single_of_mem _ (mem_univ (key (comp s e.1)))]
  · rw [← w.comp_eq,patch,ite_eq_left ⟨rfl,mem_comp.mpr ⟨he,.refl⟩⟩]
  · intro x _ hx
    apply ite_eq_right
    rintro ⟨hk,ha⟩
    exact hx (hk.symm.trans (congrArg key (mem_comp.mp ha).2.comp_eq))

theorem patch_norm (x : Site n) (s : Finset (Bond n)) (d : LinkField n) (e : Bond n) :
    ‖patch x s d e‖ ≤ ‖d e‖ := by unfold patch; split <;> simp

def along (f : LinkField n → ℂ) (a d : LinkField n) : ℂ :=
  fderiv ℂ f a d

theorem line_deriv {f : LinkField n → ℂ} (hf : Differentiable ℂ f) (a d : LinkField n) :
    HasDerivAt (fun z : ℂ => f (a + z • d)) (along f a d) 0 := by
  have h := (hf (a + (0 : ℂ) • d)).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    (((hasDerivAt_id' (0 : ℂ)).smul_const d).const_add a)
  simpa only [Function.comp_def, zero_smul,add_zero,one_smul,along] using h

theorem along_sum {α : Type} (s : Finset α) (g : α → LinkField n → ℂ)
    (hg : ∀ i ∈ s, Differentiable ℂ (g i)) (a d : LinkField n) :
    along (fun b => ∑ i ∈ s, g i b) a d = ∑ i ∈ s, along (g i) a d := by
  exact (line_deriv (Differentiable.fun_sum hg) a d).unique
    (HasDerivAt.fun_sum (A := fun i z => g i (a + z • d))
      fun i hi => line_deriv (hg i hi) a d)

variable {J : Type} [Fintype J] [DecidableEq J]
  (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (B : Matrix J J ℝ)

theorem support_holo (s : Finset (Bond n)) : Differentiable ℂ (support A T B s) := by
  unfold support mob
  exact Differentiable.fun_sum fun _ _ =>
    Differentiable.const_mul (linkTrace_holo A T B (differentiable_const _) differentiable_id) _

theorem piece_holo (x : Site n) (s : Finset (Bond n)) :
    Differentiable ℂ (piece A T B x s) := by
  unfold piece mob
  exact Differentiable.fun_sum fun _ _ =>
    Differentiable.const_mul (linkTrace_holo A T B (differentiable_const _) differentiable_id) _

theorem support_eq (s : Finset (Bond n)) (a b : LinkField n) (h : ∀ e ∈ s, a e = b e) :
    support A T B s a = support A T B s b := by
  refine mob_congr fun t ht => ?_
  rw [linkTrace,linkTrace,gen_eq A T _ a b]
  intro e he
  refine h _ (ht ?_)
  by_contra hh
  simp [mask,hh] at he

theorem along_split (s : Finset (Bond n)) (a d : LinkField n) :
    along (support A T B s) a d =
      ∑ x, along (support A T B s) a (patch x (comp s x) d) := by
  let f := support A T B s
  have hf := support_holo A T B s
  let v := ∑ x, patch x (comp s x) d
  have e : (fun z : ℂ => f (a + z • d)) = (fun z : ℂ => f (a + z • v)) := by
    funext z
    apply support_eq
    intro e he
    simp only [Pi.add_apply,Pi.smul_apply,v,patch_split _ _ _ he]
  have h := line_deriv hf a d
  change HasDerivAt (fun z : ℂ => f (a + z • d)) _ 0 at h
  rw [e] at h
  refine (h.unique (line_deriv hf a v)).trans ?_
  unfold along v
  rw [map_sum]

theorem along_group (a d : LinkField n) :
    along (linkTrace A T B 1) a d =
    ∑ x : Site n, ∑ s ∈ roots x, along (piece A T B x s) a (patch x s d) := by
  have h : linkTrace A T B 1 =
      fun b => ∑ s ∈ univ.powerset, support A T B s b :=
    funext fun b => (support_sum _ _ _ b).symm
  rw [h,along_sum _ _ (fun s _ => support_holo A T B s)]
  simp only [along_split A T B _ a d]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [group x (fun c s => along (support A T B s) a (patch x c d))]
  refine sum_congr rfl fun c _ => ?_
  have hp : piece A T B x c =
      fun b => ∑ v ∈ (outside x c).powerset, support A T B (c ∪ v) b :=
    funext fun b => (piece_sum _ _ _ _ _ b).symm
  rw [hp,along_sum _ _ (fun v _ => support_holo A T B (c ∪ v))]

end Net
end Plaquette
