module

public import Plaquette.MolSparkPad
public import Plaquette.Kirchhoff
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A real signed Laurent expansion of an arbitrary edge subset of the electronic Gibbs trace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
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

open Harmonic
def stepDir (Y : Sq κ) (z : ℂ) :=
  Complex.exp z • tint κ Y + Complex.exp (-z) • tint κ Yᵀ

def lineSum (B : Sq κ) (R : E → Sq κ) (D : Finset E) (z : E → ℂ) :=
  tint κ B + ∑ e ∈ D, stepDir (R e) (z e)

namespace LineSeries
abbrev Symbol (D : Finset E) := Option (↥D × Bool)
def label (D : Finset E) : Symbol D → Freq E
  | none => 0
  | some (e,b) => Pi.single e.val (if b then 1 else -1)

def value (D : Finset E) (B : Sq κ) (R : E → Sq κ) : Symbol D → Sq κ
  | none => B
  | some (e,b) => if b then R e else (R e)ᵀ

def amplitude (D : Finset E) (B : Sq κ) (R : E → Sq κ) (Y : Sq κ) :=
  signed (value D B R) (label D) Y

variable [Fintype E]
theorem phase_label (e : ↥D) (z : E → ℂ) (b : Bool) :
    phase (label D (some (e,b))) z = if b then z e else -z e := by
  rw [phase,sum_eq_single_of_mem e.val (mem_univ _) (fun i _ hi => by
    simp [label,Pi.single_eq_of_ne hi])]
  cases b <;> simp [label]

theorem expansion [Nonempty κ] (D : Finset E) (B : Sq κ) (R : E → Sq κ) (Y : Sq κ) :
    Laurent (fun z => (exp (lineSum B R D z) * tint κ Y).trace)
      (fun j => amplitude D B R Y j) := by
  intro z
  have he : ∑ i, weighted (value D B R) (label D) z i = lineSum B R D z := by
    have hn : phase (label D none) z = 0 := by simp [phase,label]
    rw [lineSum,← sum_attach D (fun e => stepDir (R e) (z e))]
    simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,weighted,
      phase_label,hn,Complex.exp_zero,one_smul,value,stepDir,ite_true,Bool.false_eq_true,ite_false]
    rfl
  simpa only [he,amplitude,tint_agree] using weighted_trace (value D B R) (label D) Y z

theorem away {D : Finset E} {H : (E → ℂ) → ℂ} {f : Freq E → ℂ}
    (hh : Laurent H f) (he : ∀ z w, (∀ e ∈ D, z e = w e) → H z = H w) :
    LocalSeries D H f where
  series := hh
  support j hn e hx := by
    let t : E → ℂ := Pi.single e 1
    have ht : phase j t = (j e:ℂ) := by
      rw [phase,sum_eq_single_of_mem e (mem_univ _) (fun i _ hi => by simp [t,Pi.single_eq_of_ne hi])]
      simp [t]
    have hv := hh.eigen t 1 j (fun z => by
      rw [one_mul]
      exact he _ _ fun i hi => by simp [t,Pi.single_eq_of_ne (show i ≠ e by rintro rfl; contradiction)]) hn
    rw [one_mul,ht,← Complex.ofReal_intCast,← Complex.ofReal_exp,← Complex.ofReal_one,
      Complex.ofReal_inj,Real.exp_eq_one_iff] at hv
    exact_mod_cast hv

end LineSeries

end Cellar.Wire
end Mol
end Plaquette
