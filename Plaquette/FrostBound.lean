module

public import Plaquette.FrostRead
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! A volume-independent bound on the response of a two-molecule crystal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Crystal.Layer (plane)
set_option maxHeartbeats 1000000

theorem bound (S : Solid n) (hd : 0 < d) (he : Even d) (hg : 0 < g) (hb : 0 < β)
    (hm : Mesh m δ) {w : ℝ} (h : Tide.Budget n d (Optic.unit m δ) g β R K w)
    (hu : 0.0007 ≤ Rose.signal (Rose.obs (Bins.run ((S.transfer hd).total g) β δ) (circle K m)
      (ink S.l δ stage) (Fold.Z S hd g β)) (probe S.l δ K m))
    (a : Fin n) (b : Cycle d) :
    1/10^44*g^2*Flow.length d^(n-2) ≤
      Mirror.response β (twistZ (S.physical d g) a b g S.ξ S.ζ β) := by
  let _ : NeZero R := ⟨h.blocks.ne'⟩
  have hw : Window (R*K) m δ β := ⟨hm,Nat.mul_pos h.blocks h.pos,h.fit,h.upper⟩
  apply h.force S.lower hm.upos hb
  obtain ⟨k,rfl⟩ : ∃ k : Cycle d, b = k+1 := ⟨b-1,by abel⟩
  have hs := (S.transfer hd).total_sym g
  have hz := Z_pos S hd g β
  have hdur : ((circle (R*K) m).map (durationAt β δ)).sum =
      (([none] ++ active K m).map (durationAt β δ)).sum := by
    rw [← circle_eq,total_duration _ _ hm,total_duration _ _ hm]
  rw [circle_eq K m] at hu
  exact Tide.assembly (K:=(S.transfer hd).total g) (D:=durationAt β δ) (w:=durationAt β δ)
    (a:=fun s : Fin R => move K m s) (i:=a) (k:=k)
    (cut S hd he hg hw) (uniform S hd _ hs hz hw h.pos) invol
    (Tide.attenuate_flip (flip _ _ _ _)) (fun _ _ => rfl)
    (separate _ _) (block S hm h hg) h.small S.lower (series S.l δ stage R K m β) hs hz
    (reflected hs β δ K m)
    (fun i => Tide.attenuate_parity (parity S hd δ K m (plane a i) false))
    (fun i => Tide.attenuate_parity (parity S hd δ K m (plane a i) true))
    hdur (off S.l δ stage K m) (charge S hd he hg hw a (k+1))
    (loss S hd he hg a (k+1) hb) (twist S hd he hg hw a (k+1))
    (by norm_num [Tide.threshold]) (h.signal hu)

end Mol.Dimer.Fold.Frost
end Plaquette
