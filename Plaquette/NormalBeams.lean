module

public import Plaquette.Slices
import Mathlib.Tactic.Abel

/-! Exact accounting of all axial links, including the unique seam that
carries exp(i θ/2) on c†_{x+e} c_x. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Crystal
open Mirror
variable {n d : ℕ} (A : Type) [Fintype A] [DecidableEq A]
  (g : ℝ) (a : Fin n) (b : Cycle d) (θ : ℝ)

def outgoing (z : Cycle d) :=
  ∑ t, drive A g a b θ a (cell a z t)

def bundle (v : Row d (Slice a d × A) → Modes n d A) (j : Fin d) :=
  ∑ w, strength g (stripe a A) w • corrHop (v (j.succ,w)) (v (j.castSucc,w))

theorem ahead_ne (j : Fin (d+1)) : ahead b j + 1 ≠ b := by
  intro h
  have he : ahead b j = back b 0 := add_right_cancel (h.trans (behind b).symm)
  exact separate _ _ _ he

theorem back_ne (j : Fin (d+1)) : back b j ≠ b := by
  intro h
  exact separate b 0 j ((in_front b).trans h.symm)

theorem unthreaded (j : Fin (d+1)) (t : Slice a d) :
    thread a b a (cell a (ahead b j) t) = 0 := by
  rw [thread,cell_ax,ite_eq_right (fun h => ahead_ne b j h.2)]

theorem out_middle :
    outgoing A g a b θ (ahead b (Fin.last d)) =
      border (layout a A b) (stripe a A) g 0 θ (Fin.last d) := by
  simp only [outgoing,drive,unthreaded,along,middle,normal,
    border,Fintype.sum_prod_type,layout_l,layout_r,strength,stripe,
    untwist _ _ _ 0 θ (.inl rfl)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [corrHop,corrHop,add_comm]

theorem out_wrap :
    outgoing A g a b θ (back b 0) =
      border (layout a A b) (stripe a A) g (1/2) θ 0 := by
  simp only [outgoing,drive,thread,cell_ax,behind,and_self,ite_true,along,normal,
    border,Fintype.sum_prod_type,layout_l,layout_r,strength,stripe,in_front]

theorem out_left (j : Fin d) :
    outgoing A g a b θ (ahead b j.castSucc) =
      liftR (bundle A g a (fun p => layout a A b (.inl p)) j) := by
  simp only [outgoing,drive,unthreaded,along,next_ahead,normal,
    bundle,Fintype.sum_prod_type,layout_l,strength,stripe,liftR_sum,
    untwist _ _ _ 0 θ (.inl rfl)]

theorem out_right (j : Fin d) :
    outgoing A g a b θ (back b j.succ) =
      liftR (bundle A g a (fun p => layout a A b (.inr p)) j) := by
  simp only [outgoing,drive,thread,cell_ax,next_back,back_ne,and_false,ite_false,along,normal,
    bundle,Fintype.sum_prod_type,layout_r,strength,stripe,liftR_sum,
    untwist _ _ _ 0 θ (.inl rfl)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [corrHop,corrHop,add_comm]

theorem group_normal :
    ∑ x, drive A g a b θ a x =
      liftR ((∑ j, bundle A g a (fun p => layout a A b (.inl p)) j) +
        ∑ j, bundle A g a (fun p => layout a A b (.inr p)) j) +
      borders (layout a A b) (stripe a A) g θ := by
  rw [split_grid a b]
  change (∑ j, outgoing A g a b θ (ahead b j)) + (∑ j, outgoing A g a b θ (back b j)) = _
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (f := fun j => outgoing A g a b θ (back b j))]
  simp only [out_left,out_right,out_wrap,out_middle,liftR_add,liftR_sum,borders]
  abel

variable {A : Type} {P E : Type} [Fintype A] [DecidableEq A] [Fintype P] [Fintype E]
  (u : UnitCell A P E)

theorem fold_H :
    H u g a b θ =
      (spread u g a (ahead b)).ham (stripe a A) (layout a A b) g θ := by
  rw [split_H,group_inner,group_normal,Layers.ham,Layers.axis,Layers.stack,Layers.stack]
  simp only [liftR_add,bundle]
  abel

theorem response [Nonempty A] (hd : Even d)
    (h : ∀ i, (u.localEdge i).1 ≠ (u.localEdge i).2)
    {g β : ℝ} (hg : 0 < g) (hb : 0 < β) :
    StrictResponse β (Z u g β a b) := by
  have he : Z u g β a b =
      (spread u g a (ahead b)).Z (stripe a A) (layout a A b) g β := by
    funext t
    rw [Z,fold_H,Layers.Z]
  rw [he]
  exact Layers.strict_response _ _ _ hd (spread_ne u g a h _) hg hb

end Crystal
end Plaquette
