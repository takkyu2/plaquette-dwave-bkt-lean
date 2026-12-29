module

public import Plaquette.MolLumenGrand
public import Plaquette.MolElbowFixed
public import Plaquette.MolPanState
public import Plaquette.MolBarkGrand
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Calibrate the chemical potential and fix the microscopic Hamiltonian before choosing the temperature. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}


variable {ν : ℝ}

def limitV (l : Levels) := (rates l).J * (1 + (rates l).v) / 5

theorem limitV_min (l : Levels) : 11 ≤ limitV l := by
  have hj := (rates l).scale
  have hv := (rates l).length
  unfold limitV
  nlinarith

theorem bias_real (hν : |ν| ≤ limitV l) : ∃ γ, |γ| ≤ 2/5 ∧ bias l γ = ν := by
  have hp : 0 < limitV l := by linarith [limitV_min l]
  refine ⟨(ν / limitV l) * (2/5),?_,?_⟩
  · rw [abs_mul,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2/5)]
    exact mul_le_of_le_one_left (by norm_num) ((div_le_one hp).mpr hν)
  rw [bias,show (rates l).J * (1+(rates l).v) = limitV l * 5 by unfold limitV;ring]
  field_simp

def Detailed (c : ℝ) (r m : ℕ) (l : Levels) (ν g β : ℝ) :=
  ∃ γ w s, |γ| ≤ 2/5 ∧ bias l γ = ν ∧
    Twins.Range (β*g^2*(rates l).J) (rates l) w s γ ∧
    Measured c (Molecule.model r m l.U l.d l.μ l.t l.α g c ν)
      β g ((m0 l * s)^2) ((rates l).J*s^2) ∧
    Stem.Limit (fun n => stiffness (Molecule.model r m l.U l.d l.μ l.t l.α g c ν) n none β false) ∧
    Result.Resolved (Molecule.model r m l.U l.d l.μ l.t l.α g c ν)
      (Molecule.corner r) (fun _ => none) β

theorem Provision.cold (B : Provision c r m) (hc : mega^2 ≤ c) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) (l : Levels) (hν : |ν| ≤ limitV l)
    (hg : 0 < g) (ht : g ≤ B.cutoff) (hβ : 0 < β)
    (hb : 1 ≤ β*g^2) (hb' : β*g^2 ≤ 2) : Detailed c r m l ν g β := by
  obtain ⟨γ,hγ,rfl⟩ := bias_real hν
  obtain ⟨w,s,hs⟩ := Twins.ranges (rates l) hb hb' (hγ.trans (by norm_num))
  let P : Tuning := ⟨l,l.U,l.d,γ,coupling c r m,β,g,s,B.p,maximumX c r⟩
  have hv : Regular P (Label m) (Copy m) B.δ B.R₀ w :=
    B.prepared.regular ⟨rfl,rfl⟩ hs (B.unit.trans (by norm_num))
      ((count_unit ((sq_nonneg _).trans hc) r m).le.trans (intensity_le hc r)) hg.le
      (le_min_iff.mp ht).1 hβ.le hb hb'
  have hw : Window P B w := ⟨hc,hr,hN,rfl,ht,hβ,rfl,rfl,hv⟩
  exact ⟨γ,w,s,hγ,rfl,hs,hw.measured,hw.stiffness_limit,hw.resolved⟩

end Track
end Mol
end Plaquette
