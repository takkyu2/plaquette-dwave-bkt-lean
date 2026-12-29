module

public import Plaquette.PlumRow

/-! One boundary bank and the half-box Hamiltonian generate all matrix units. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Plum

variable {I : Type} [Fintype I] [DecidableEq I]
  {S : Subalgebra ℝ (Op I)} {X Y : Op I} {i j k : I} {g : ℝ}

open Surface Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W] [Fintype P] [Fintype E]
  {R : Subalgebra ℝ (Op (Row d W))}

theorem Past.layer {j : Fin (d+1)} (h : Past R j) (a : Layers d W P E)
    (i : Fin (d+1)) (w : W) : Reach R (j,w) (a.layer id i) := by
  refine Reach.add (Reach.sum fun _ _ => ?_) (Reach.sum fun _ _ => Reach.scale ?_ _)
  · exact (h.in_row i w _ _).repulsion
  exact (h.in_row i w _ _).hopping

theorem Past.advance {j : Fin d} (h : Past R j.castSucc) (a : Layers d W P E)
    (s : Signs W) (hg : 0 < g) (ha : a.piece s g ∈ R) (w : W) :
    Held R (j.succ,w) := by
  have hr := Reach.held (h.present w) (Both.self ha (a.symmetric s g))
  rw [Layers.piece,slab] at hr
  have ht := hr.snd (Reach.sum fun k _ => h.layer a k w)
  have hb : Reach R (j.castSucc,w) (tunnel order (strength g s) j) := by
    apply ht.pick j
    intro i hi
    refine Reach.sum fun v _ => Reach.scale ?_ _
    change Reach _ _ (corrHop (i.succ,v) (i.castSucc,v))
    have hw := h.next i hi w v v
    apply Linked.hopping
    rcases hw with h'|h'
    · exact .inl h'.symm
    exact .inr h'.symm
  rw [Reach,kick order_injective] at hb
  exact Both.unscale (strength_ne s hg w) hb

theorem full (a : Layers d W P E) (s : Signs W) (hg : 0 < g)
    (ha : a.piece s g ∈ R)
    (hc : ∀ w q, modeOp q (0,w) ∈ R) : ∀ X, X ∈ R := by
  refine propagate (fun w => ⟨hc w false,hc w true⟩) ?_
  exact fun _ h => h.advance a s hg ha

theorem generates (a : Layers d W P E) (s : Signs W) (hg : 0 < g) :
    Cedar.Generates (a.piece s g) (post d) :=
  fun _ ha ht => full a s hg ha (fun w q => ht (false,w,q))

end Plum
end Plaquette
