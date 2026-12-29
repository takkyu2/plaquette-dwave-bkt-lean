module

public import Plaquette.VaporTotal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Vary the real chemical parameter with a common spin length and fixed electronic couplings. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

open Coarse.Sky
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

def vary (P : Tuning) (σ x : ℝ) : Tuning :=
  { P with γ := x, r := Real.sqrt (σ^2-x^2) }

theorem radial (h : Setting P.jxy P.jz σ P.r P.γ) (hx : |x| ≤ 201/500) :
    0.28^2 < σ^2-x^2 := by
  have hv : x^2 ≤ (201/500:ℝ)^2 := (sq_abs x).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx _)
  nlinarith [h.left]

theorem setting (h : Setting P.jxy P.jz σ P.r P.γ) (hx : |x| ≤ 201/500) :
    Setting P.jxy P.jz σ (vary P σ x).r x := by
  have hl := radial h hx
  have he := Real.sq_sqrt (by linarith : 0 ≤ σ^2-x^2)
  exact ⟨⟨h.toSaddle,by simp only [vary,he];ring,by
    simp only [vary]; nlinarith [Real.sqrt_nonneg (σ^2-x^2)],hx⟩,h.cap,h.pos,h.easy⟩

theorem home (h : Setting P.jxy P.jz σ P.r P.γ) : vary P σ P.γ = P := by
  have hh : σ^2-P.γ^2=P.r^2 := by linarith [h.circle]
  rw [vary,hh,Real.sqrt_sq (by linarith [h.radial])]

omit [DecidableEq O] in
theorem adjust (h : Regular P J O δ R σ) (hx : |x| ≤ 201/500) :
    Regular (vary P σ x) J O δ R σ :=
  ⟨h.matchL,setting (P:=P) h.setting hx,h.lam,h.positive,h.temp,h.lower,h.upper,h.cutoff,
    h.polydisk,h.wide,h.length,h.many,h.accurate⟩

theorem factor (h : Setting P.jxy P.jz σ P.r P.γ) (hx : |x| ≤ 201/500) :
    Air.Germ x (fun y => (vary P σ y).r) :=
  ((Air.Germ.const (σ^2)).sub (Air.Germ.id _).sq).sqrt (by linarith [radial h hx])

theorem edge (P : Tuning) (σ : ℝ) (J O : Type) [Fintype J] [Fintype O] :
    Air.Germ x (fun y => edgeShift (vary P σ y) J O) := by
  simp only [edgeShift,vary,sum_const,card_univ,nsmul_eq_mul]
  have hh : Air.Germ x (outside P.l P.U P.d) :=
    ((Air.Germ.const _).add ((Air.Germ.const _).mul (Air.Germ.id _).sq)).add
      ((Air.Germ.const _).mul (Air.Germ.id _))
  exact (Air.Germ.const _).mul ((Air.Germ.const _).mul ((Air.Germ.const _).mul
    ((Air.Germ.const _).mul ((Air.Germ.const _).mul hh.neg))))

theorem link (O : Type) [Fintype O] (h : Setting P.jxy P.jz σ P.r P.γ) (hx : |x| ≤ 201/500) :
    Air.Germ x (fun y => (vary P σ y).linkX O) :=
  (Air.Germ.const (2 * Fintype.card O * (P.b*P.lam^2))).mul
    ((Air.Germ.const (Local.J P.l P.U P.d)).mul (factor h hx).sq)

end Vapor

end Cellar.Wire
end Plaquette
