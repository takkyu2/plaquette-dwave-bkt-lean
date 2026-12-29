module

public import Plaquette.GroundSpace
public import Plaquette.SquareProof

/-! The eight modes of each plaquette, in the order used in the exact
diagonalization. The global order is still that of 'Mode'. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
set_option synthInstance.maxSize 4096

abbrev Face (r m : ℕ) := Bead r × Copy m
abbrev Modes (n r m : ℕ) := Mode n (Orb r m)
abbrev Space (n r m : ℕ) := Fock (Modes n r m)

def enumerate : Fin 4 × Bool ≃ Local.Orb :=
  Equiv.ofBijective (Function.uncurry Local.slot)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Local.slot_injective,by simp [Local.Orb]⟩)

variable {n r m q : ℕ}

def cornerMode (x : Site n) (z : Face r m) (j : Fin 4 × Bool) : Modes n r m :=
  (x,(z.1,z.2,j.1),j.2)

def place (x : Site n) (z : Face r m) : Local.Orb ↪ Modes n r m where
  toFun i := cornerMode x z (enumerate.symm i)
  inj' := by
    intro i j h
    apply enumerate.symm.injective
    simp only [cornerMode,Prod.mk.injEq] at h
    exact Prod.ext h.2.1.2.2 h.2.2

theorem place_eq (x : Site n) (z : Face r m) (i : Fin 4) (s : Bool) :
    place x z (Local.slot i s) = (x,(z.1,z.2,i),s) := by
  change cornerMode x z (enumerate.symm (enumerate (i,s))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem far {x y : Site n} (h : y ≠ x) (z : Face r m) (p : Orb r m) (s : Bool) :
    (y,p,s) ∉ Set.range (place x z) := by
  rintro ⟨i,hi⟩
  exact h (congrArg Prod.fst hi).symm

theorem separate {x y : Site n} {z w : Face r m} (h : (y,w) ≠ (x,z)) (i : Local.Orb) :
    place y w i ∉ Set.range (place x z) := by
  let project : Modes n r m → Site n × Face r m :=
    fun a => (a.1,a.2.1.1,a.2.1.2.1)
  rintro ⟨j,he⟩
  exact h (congrArg project he).symm

theorem distant_move {x y z : Site n} (hy : y ≠ x) (hz : z ≠ x)
    (w : Face r m) (l : Link (Orb r m)) (A : Op Local.Orb) :
    Commute (move y z l) (Wedge.embed (place x w) A) := by
  unfold move
  exact (Commute.sum_left _ _ _ fun s _ =>
    Wedge.off_commute (place x w) (far hz w _ s) (far hy w _ s) A).smul_left _

theorem distant_transpose {x : Site n} {w : Face r m} {V : Op (Modes n r m)}
    (h : ∀ A, Commute V (Wedge.embed (place x w) A)) (A : Op Local.Orb) :
    Commute Vᵀ (Wedge.embed (place x w) A) := by
  have he := congrArg Matrix.transpose (h Aᵀ).eq.symm
  rwa [transpose_mul,transpose_mul,Wedge.trans,transpose_transpose] at he

theorem distant_both {x y z : Site n} (hy : y ≠ x) (hz : z ≠ x)
    (w : Face r m) (l : Link (Orb r m)) (A : Op Local.Orb) :
    Commute (both (move y z l)) (Wedge.embed (place x w) A) :=
  (distant_move hy hz w l A).add_left (distant_transpose (distant_move hy hz w l) A)

end Square
end Plaquette
