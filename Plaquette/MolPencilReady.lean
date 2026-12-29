module

public import Plaquette.MolWeavePrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The marked-vertex polynomial, with the low block independent of the interpolation variables. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}


open Beads.Region
variable {A : Finset V} {x y : E → Slot V J} {i j : E}
  {m : ℕ} {K L : ℝ}

open Plaquette.Mol.Cellar.Wire.Line
variable [Fintype V]
variable {h : Family M} {G : E → Line V J κ}

variable {x y : Slot V J} {B H : CM κ} {R lam : ℝ} {i j : Tag J}

def pencil (x y : Slot V J) (a : ℝ) (z w : ℂ) (H B : CM κ) : Line V J κ where
  start := x
  finish := y
  z := z
  power := w * a
  ideal := a^2 • B
  surplus := w^2 • (a^2 • (H-B))

theorem pencil_cancel {P D : CM κ} (hp : P * P = P)
    (hb : (H+D)*P = B) (w : ℂ) (a : ℝ) :
    P*(w^2 • (a^2 • (H-B)) + (w*(a:ℂ))^2 • D)*P = 0 := by
  have hq : B*P = B := by rw [← hb,Matrix.mul_assoc,hp]
  rw [mul_pow,mul_smul,← Complex.ofReal_pow,Complex.coe_smul,← smul_add,← smul_add,
    sub_add_eq_add_sub,Matrix.mul_assoc,Matrix.smul_mul,Matrix.smul_mul,sub_mul,hb,hq,
    sub_self,smul_zero,smul_zero,mul_zero]

omit [Fintype V] in
theorem pencil_ready [Nonempty κ] (hl : Matches l U d) (hxy : x ≠ y)
    (ha : |a| ≤ 2) (hz : |z.re| ≤ 2) (hw : ‖w'‖ ≤ R^2)
    (ht : Here M {x.1,y.1} H) (hc : Here M {x.1,y.1} B) (hH : ‖H‖ ≤ taxPrice+806)
    (hb : (H+tilt (single M y) z (link (single M x) (single M y) l U d)) *
      tint κ (gates h l {x.1,y.1}) = B) :
    (pencil x y a z w' H B).Ready h l U d (highRate R) flat := by
  have hB : ‖B‖ ≤ lowRate := by rw [← hb]; exact field_short (h hxy) hl hz hH _
  have hs : ‖a^2‖ ≤ 4 := by
    rw [norm_pow,Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by norm_num)
  have hh : ‖H‖ ≤ lowRate := hH.trans (le_add_of_nonneg_right (mul_nonneg wirePrice_pos.le (by norm_num)))
  have hp : ‖w'^2‖ ≤ R^4 := by
    rw [norm_pow,show R^4 = (R^2)^2 by ring]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _
  refine ⟨hxy,hz,?_,cx_scale hs hB,?_,(hc.scale _).add (((ht.sub hc).scale _).scale _),?_⟩
  · change ‖w'*(a:ℂ)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have := lowRate_pos
    exact (mul_le_mul hw ha (abs_nonneg _) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (cx_scale hp (cx_scale hs ((norm_sub_le H B).trans (add_le_add hh hB)))).trans
      (le_add_of_nonneg_left (by positivity))
  exact pencil_cancel (by rw [← map_mul,(gates_proj h l _).idem]) hb w' a

end Wire

end Cellar
end Mol
end Plaquette
