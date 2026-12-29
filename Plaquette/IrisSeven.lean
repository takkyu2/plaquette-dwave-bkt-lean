module

public import Plaquette.IrisShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Copy index translation preserves every seven-site molecular hopping. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {β : ℝ}

namespace Sevenfold
open Molecule

variable (p : Copy m ≃ Copy m)
def rename : Channel m ≃ Channel m := p.prodCongr (p.prodCongr (Equiv.refl _))
def arrange : Channel m ≃ Channel m :=
  (Equiv.mk (settle p) (settle p) (settle_twice p) (settle_twice p)).trans (rename p)

theorem numbered (w : ℝ) (x : Bead r) (e : Channel m) :
    act (extend r Atom p) (viaF (factor w e) x x e) =
      viaF (factor w (arrange p e)) x x (arrange p e) ∨
    act (extend r Atom p) (viaF (factor w e) x x e) =
      rev (viaF (factor w (arrange p e)) x x (arrange p e)) := by
  have he : arrange p e = rename p (settle p e) := rfl
  rw [he,settle]
  by_cases h : straight p e.1 e.2.1
  · left
    rw [ite_eq_left h,factor,factor,if_congr h rfl rfl]
    rfl
  right
  rw [ite_eq_right h,show rename p (flip e) = flip (rename p e) from rfl,reverse_via,rev,rev]
  have hf : factor w e = factor w (flip (rename p e)) := if_congr (reversal p h) rfl rfl
  rw [hf]
  rfl

def shuffle (r : ℕ) : Inside r m ≃ Inside r m :=
  (extend r Core p).sumCongr
    (((Equiv.refl _).prodCongr (arrange p)).sumCongr
      ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (rename p))))

theorem perm_fixed (r m : ℕ) (U d μ t α g C ν : ℝ) (w : ZMod (m+1)) :
    Fixed (extend r Atom (relabel false w)) (model r m U d μ t α g C ν) := by
  let u := relabel false w
  refine ⟨fun _ => rfl,?_,rename u,fun _ _ => rfl⟩
  intro n x
  apply links _ (shuffle u r)
  rintro (⟨z,a,e⟩|⟨z,e⟩|⟨a,i,e⟩)
  · left; rfl
  · exact numbered u _ _ e
  left; rfl

end Sevenfold

end Iris
end Plaquette
