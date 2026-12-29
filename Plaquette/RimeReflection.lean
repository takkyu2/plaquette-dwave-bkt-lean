module

public import Plaquette.RoseResult

/-! Reflection across any bond identifies the two diagonal entries of the plane form. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}
open Matrix Filter Topology
open Phase (sn cs size)
variable {V : Cut H l F r D a b}


section
open Grove
variable {I J κ C : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype J]
    {G : J → Duo τ α} {L : Slice C κ α} {Q : Sq κ}
    {E : I → Duo κ α} {p : Bool → I → J} {X : Bool → Insert J}

theorem Inside.reflect (hx : Inside p X) (hf : Frame H G L Q E p) (l : List α) (Z : ℝ) :
    obs H l G Z (X false) = obs H l G Z (X true) := by
  have h₀ := Print.blank hf l
  obtain ⟨v,hv⟩ := hx.push h₀
  rw [one_mul] at hv
  have hm := hv.gram h₀ Z
  have hn := h₀.gram hv Z
  simp only [Pi.one_apply,mul_one,one_mul] at hm hn
  refine tendsto_nhds_unique hm (hn.congr' (Eventually.of_forall fun j => ?_))
  rw [dotProduct_comm]

end

theorem adjacent_square (i : Cycle d) (V : Cut H l F r D a (i+1))
    (hr : Function.Involutive r) (ha : Flip r A) (e : Bool) :
    probe (obs H l F Z) (layers a d A) (i+1) (i+1) e =
    probe (obs H l F Z) (layers a d A) i i e := by
  have hx := panel_inside (routed a (i+1) r) (hit a) (pin a d A false e)
  have he := (Inside.mul hx hx).reflect V.frame l Z
  simp only [Pi.mul_apply,pin_left,pin_right a _ hr ha,leftAt,rightAt,
    Bool.false_eq_true,ite_false] at he
  cases e <;> simpa only [ite_true,ite_false,Bool.false_eq_true,neg_l,neg_r,neg_neg,probe] using he

theorem stationary (W : ∀ b, Cut H l F r D a b)
    (hr : Function.Involutive r) (ha : Flip r A) (e : Bool) (i j : Cycle d) :
    probe (obs H l F Z) (layers a d A) i i e =
    probe (obs H l F Z) (layers a d A) j j e := by
  let f := fun i => probe (obs H l F Z) (layers a d A) i i e
  have hs (k : ℕ) : f k = f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (adjacent_square k (W _) hr ha e).trans ih
  simpa only [ZMod.natCast_zmod_val] using (hs i.val).trans (hs j.val).symm

end Rose
end Surface
end Plaquette
