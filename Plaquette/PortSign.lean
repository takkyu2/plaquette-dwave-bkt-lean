module

public import Plaquette.Places
public import Plaquette.Port
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orientation of a local square in the physical one-electron basis.
Negative squares use real particle-hole interchange on all eight orbitals. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Lattice
open Tensor Local


def plusSigns : Mirror.Signs Orb := ⟨fun _ => 1,fun _ => one_mul _⟩
def swap : Signed (Fock Orb) (Fock Orb) :=
  ⟨Mirror.swapHoles Orb, Mirror.shell plusSigns, Mirror.shell_sq plusSigns⟩

theorem swap_down (i : Orb) : swap.push (create order i)ᵀ = create order i := by
  apply swap.ext
  intro s t
  change swap.conjugate _ _ _ = _
  rw [Signed.entry]
  have h := Mirror.hole_entry plusSigns i s t
  rw [show plusSigns.val i = 1 from rfl,one_smul] at h
  exact h

def reorder (u v : Orb → ℕ) := Wedge.change (Equiv.refl Orb) u v

def ph : Op Orb →ₐ[ℝ] Op Orb :=
  (reorder order Fin.val).push.comp (swap.push.comp (reorder Fin.val order).push)

theorem ph_tr (A : Op Orb) : ph Aᵀ = (ph A)ᵀ := by
  simp only [ph,AlgHom.comp_apply,Signed.push_transpose]

theorem ph_C (i : Orb) : ph (C i)ᵀ = C i := by
  have hu : (reorder Fin.val order).push (C i) = create order i :=
    Wedge.up _ Fin.val_injective order_injective i
  rw [ph,AlgHom.comp_apply,AlgHom.comp_apply,Signed.push_transpose,hu,swap_down]
  exact Wedge.up _ order_injective Fin.val_injective i

theorem ph_act (t : Bool) (i : Orb) : ph (act1 t i) = act1 (!t) i := by
  cases t
  · have he := congrArg Matrix.transpose (ph_C i)
    rw [ph_tr,transpose_transpose] at he
    exact he
  · exact ph_C _

def orient (p : Bool) : Op Orb →ₐ[ℝ] Op Orb := if p then ph else AlgHom.id ℝ _

theorem orient_tr (p : Bool) (A : Op Orb) : orient p Aᵀ = (orient p A)ᵀ := by
  cases p
  · rfl
  · exact ph_tr _

theorem orient_act (p t : Bool) (i : Orb) :
    orient p (act1 t i) = act1 (xor p t) i := by
  cases p
  · cases t <;> rfl
  · cases t <;> exact ph_act _ _

theorem orient_twice (p : Bool) (A : Op Orb) : orient p (orient p A) = A := by
  have h : (orient p).comp (orient p) = AlgHom.id ℝ _ := by
    apply fock_ext Fin.val
    · intro i
      change orient p (orient p (act1 false i)) = act1 false i
      rw [orient_act,orient_act]; cases p <;> rfl
    · intro i
      change orient p (orient p (act1 true i)) = act1 true i
      rw [orient_act,orient_act]; cases p <;> rfl
  exact DFunLike.congr_fun h A

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def install (e : Orb ↪ ι) (p : Bool) : Rep (Fock ι) where
  atSite := (Wedge.embed e).comp (orient p)
  tr := by intro A; simp only [AlgHom.comp_apply,orient_tr,Wedge.trans]

def modeOp (t : Bool) (i : ι) : Op ι := if t then (create order i)ᵀ else create order i

theorem install_act (e : Orb ↪ ι) (p t : Bool) (i : Orb) :
    (install e p).atSite (act1 t i) = modeOp (xor p t) (e i) := by
  rw [install,AlgHom.comp_apply,orient_act,act1,modeOp]
  split <;> simp [C,Wedge.trans,Wedge.create_eq]

theorem install_up (e : Orb ↪ ι) (p : Bool) (i : Orb) :
    (install e p).atSite (act1 p i) = create order (e i) := by
  rw [install_act]; cases p <;> rfl

theorem install_down (e : Orb ↪ ι) (p : Bool) (i : Orb) :
    (install e p).atSite (act1 (!p) i) = (create order (e i))ᵀ := by
  rw [install_act]; cases p <;> rfl

theorem anti_mode (t u : Bool) {i j : ι} (h : i ≠ j) :
    modeOp t i * modeOp u j = -(modeOp u j * modeOp t i) := by
  apply eq_neg_iff_add_eq_zero.mpr
  cases t <;> cases u
  · exact car_pp _ order_injective i j
  · rw [add_comm]
    simpa only [ite_eq_right h.symm] using! car_mp _ order_injective j i
  · simpa only [ite_eq_right h] using! car_mp _ order_injective i j
  · have he := congrArg Matrix.transpose (car_pp order order_injective j i)
    rw [transpose_add,transpose_mul,transpose_mul,transpose_zero] at he
    exact he

theorem install_apart {e f : Orb ↪ ι} (p q : Bool) (h : ∀ i j, e i ≠ f j) :
    Apart (install e p) (install f q) := by
  intro i j t u
  rw [install_act,install_act]
  exact anti_mode _ _ (h i j)

end Lattice
end Plaquette
