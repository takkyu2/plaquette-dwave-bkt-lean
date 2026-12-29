module

public import Plaquette.SeamBond

/-! An explicit stack. The layer data specifies every hopping amplitude and
the pairs of opposite spin modes for the onsite interaction. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Mirror

variable {W κ : Type} {d : ℕ} [Fintype W] [DecidableEq W]
  [Fintype κ] [DecidableEq κ]

theorem corr_symm (i j : κ) : (corrHop i j)ᵀ = corrHop i j := by
  simp only [corrHop,hop,transpose_add,transpose_mul,transpose_transpose,add_comm]

theorem hub_symm (i j : κ) : (hub i j)ᵀ = hub i j := by
  simp only [hub,number,diagonal_mul_diagonal,transpose_sub,transpose_add,transpose_smul,
    diagonal_transpose]

variable {P E : Type} [Fintype P] [Fintype E]

structure Layers (d : ℕ) (W P E : Type) where
  on : P → W × W
  edges : E → W × W
  weight : Fin (d+1) → E → ℝ

namespace Layers
variable (a : Layers d W P E) (s : Signs W)

def layer (v : Row d W → κ) (j : Fin (d+1)) : Op κ :=
  (∑ p, hub (v (j,(a.on p).1)) (v (j,(a.on p).2))) +
  ∑ i, a.weight j i • corrHop (v (j,(a.edges i).1)) (v (j,(a.edges i).2))

def stack (v : Row d W → κ) (c : W → ℝ) :=
  (∑ j, a.layer v j) + ∑ j : Fin d, ∑ w, c w • corrHop (v (j.succ,w)) (v (j.castSucc,w))

def reflected : Layers d W P E where
  on := a.on
  edges := a.edges
  weight := fun j i => (-(s.val (a.edges i).1 * s.val (a.edges i).2)) * a.weight j i

def axis (f : Row d W ⊕ Row d W ≃ κ) (g : ℝ) :=
  a.stack (fun i => f (.inl i)) (strength g s) +
    (a.reflected s).stack (fun i => f (.inr i)) (strength g s)

def piece (g : ℝ) := slab order (strength g s) (a.layer id)

theorem piece_eq (g : ℝ) : a.piece s g = a.stack id (strength g s) := rfl

theorem inside (j : Fin (d+1)) : Inside order (localRow j) (a.layer id j) := by
  refine Inside.add (Inside.sum fun p _ => ?_) (Inside.sum fun i _ => ?_)
  · unfold hub
    refine Inside.sub (Inside.add ?_ ?_) (Inside.scale (Inside.mul ?_ ?_) _)
    all_goals apply Inside.occ; rfl
  · unfold corrHop
    refine Inside.scale (Inside.add ?_ ?_) _
    all_goals apply Inside.hopping <;> rfl

theorem symmetric (g : ℝ) : (a.piece s g).IsSymm := by
  simp only [IsSymm,piece_eq,stack,layer,transpose_add,transpose_sum,transpose_smul,hub_symm,
    corr_symm]

variable (f : Row d W ⊕ Row d W ≃ κ)

theorem left_stack (g : ℝ) :
    left f (alternate d s) (a.piece s g) =
      a.stack (fun i => f (.inl i)) (strength g s) := by
  simp only [piece_eq,stack,layer,map_sum,map_add,map_smul,left_corr,left_hub,id_eq]

theorem right_plane (h : ∀ i, (a.edges i).1 ≠ (a.edges i).2) (j : Fin (d+1)) :
    right f (alternate d s) (a.layer id j) =
      (a.reflected s).layer (fun i => f (.inr i)) j := by
  simp only [layer,reflected,map_sum,map_add,map_smul,right_hub,id_eq]
  congr 1
  apply sum_congr rfl
  intro i _
  have hin : (j,(a.edges i).1) ≠ (j,(a.edges i).2) := by simpa using h i
  rw [right_corr _ _ hin,smul_smul]
  simp only [alternate]
  rw [mul_mul_mul_comm,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,mul_comm (a.weight _ _)]

theorem right_between (j : Fin d) (w : W) :
    right f (alternate d s) (corrHop (j.succ,w) (j.castSucc,w)) =
      corrHop (f (.inr (j.succ,w))) (f (.inr (j.castSucc,w))) := by
  have hin : (j.succ,w) ≠ (j.castSucc,w) := by
    intro h
    have he := congrArg (fun p => (p.1 : Fin (d+1)).val) h
    simp at he
  rw [right_corr _ _ hin]
  simp only [alternate,Fin.val_succ,Fin.val_castSucc]
  rw [mul_mul_mul_comm,s.sq,mul_one,pow_succ',mul_assoc,← mul_pow]
  simp

theorem right_stack (h : ∀ i, (a.edges i).1 ≠ (a.edges i).2) (g : ℝ) :
    right f (alternate d s) (a.piece s g) =
      (a.reflected s).stack (fun i => f (.inr i)) (strength g s) := by
  simp only [piece_eq,stack,map_sum,map_add,map_smul,id_eq,a.right_plane s f h,right_between]

end Layers
end Mirror
end Plaquette
