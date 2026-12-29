module

public import Plaquette.Glen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Use the actual walk length for the small oscillation of the lifted representative. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Glen
open Harmonic Canopy Background Loam

variable {n j k l d r L N : ℕ} {X Y : Label n} {o x y z : Site n} {F G : Batch n}
    {s h a t ε δ : ℝ} {D H : Background n} {u v : Winding} {b : Bool}


theorem fine (a : D.compatible) (g : D.Tame l o) (x : Site n) :
    ∃ v : ℝ, Zed (v+D.offset x) ∧ (R (x-o) ≤ 150*spanR l →
      |v+D.offset o| ≤ (2*R (x-o):ℝ) * limit l) := by
  by_cases he : R (x-o) ≤ 150*spanR l
  · obtain ⟨d,hd,hp⟩ := nearby_walk x o
    obtain ⟨u,hu,hb⟩ := marched a g hp (by omega)
    exact ⟨u,hu,fun _ => hb.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (limit_pos l).le)⟩
  exact ⟨-D.offset x,⟨0,by simp⟩,fun h => (he h).elim⟩

def anchor (D : Background n) (s : ℝ) (o : Site n) := -(s⁻¹*D.offset o)

theorem local_lift (hc : D.compatible) (g : D.Tame l o) (hs : 0 < s)
    (hl : L ≤ 149*spanR l) (hd : d + margin j + 10 + 1 ≤ L)
    (ht : s⁻¹*(2*(L:ℝ)*limit l) ≤ δ/4*(lengthR k)⁻¹^2) :
    ∃ ψ, Loam.tiny k δ ψ ∧ D.lifted s j (square o d) (ψ+origin n (anchor D s o)) := by
  choose φ hv h using fine hc g
  have hb (x : Site n) (hx : R (x-o) ≤ 150*spanR l) : |φ x+D.offset o| ≤ 1/8 := by
    exact (h x hx).trans ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast show 2*R (x-o) ≤ 300*spanR l by omega)
      (limit_pos l).le).trans (limit_small _))
  let ψ : Face n := fun x => if R (x-o) ≤ L then s⁻¹*(φ x+D.offset o) else 0
  have hψ (x : Site n) (hx : R (x-o) ≤ L) :
      (ψ+origin n (anchor D s o)) x = s⁻¹*φ x := by
    simp only [ψ,origin,anchor,Pi.add_apply,ite_eq_left hx]
    ring
  refine ⟨ψ,?_,?_⟩
  · intro x
    refine le_trans ?_ ht
    unfold ψ
    split
    next hx =>
      rw [abs_mul,abs_of_pos (inv_pos.mpr hs)]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hs).le
      exact (h x (by omega)).trans (mul_le_mul_of_nonneg_right
        (by gcongr) (limit_pos l).le)
    rw [abs_zero]
    have := limit_pos l
    positivity
  intro x hx
  obtain ⟨y,hy,he⟩ := hx
  have hp := (chain_dist x y o).trans (Nat.add_le_add he (mem_square.mp hy))
  have hh : R (x-o) ≤ L := by omega
  refine ⟨rot_of_turn (fun i => ?_),?_⟩
  · have hu := (chain_dist (x-step i) x o).trans (Nat.add_le_add (back_step x i) hp)
    rw [hψ _ (by omega),hψ _ hh,← mul_sub,back_representative hc g hv hb (hh.trans hl)]
  obtain ⟨z,hz⟩ := hv x
  exact ⟨z,by rw [hψ _ hh,mul_inv_cancel_left₀ hs.ne',hz]⟩

end Glen
end Coarse
end Plaquette
