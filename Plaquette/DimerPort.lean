module

public import Plaquette.DimerSeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The positive decomposition C = (1-ξ) P_f + ξ I in physical coordinates, including the spin labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


abbrev Port := Channel ⊕ Orb

def source (k : Port) (q : Bool) : Op Orb :=
  match k with
  | .inl j => arm j.1 j.2 q
  | .inr a => act1 q a

def weight (ξ : ℝ) (k : Port) := match k with
  | .inl _ => (1-ξ)/2
  | .inr _ => ξ

def port (i : Index n d) (k : Port) (q : Bool) := (raw i).atSite (source k q)
def crossing (i j : Index n d) (k : Port) :=
  port i k true * port j k false - port i k false * port j k true
def tunnel (i j : Index n d) (ξ : ℝ) := ∑ k, weight ξ k • crossing i j k
def bulk (i j : Index n d) := ∑ a : Orb, crossing i j (.inr a)

theorem source_tr (k : Port) (q : Bool) : (source k q)ᵀ = source k (!q) := by
  cases k
  · exact arm_tr _ _ _
  cases q <;> simp [source,act1]

theorem port_tr (i : Index n d) (k : Port) (q : Bool) :
    (port i k q)ᵀ = port i k (!q) := by rw [port,← Rep.tr,source_tr];rfl

theorem port_swap {i j : Index n d} (h : i ≠ j) (k l : Port) (t u : Bool) :
    port i k t * port j l u = -(port j l u * port i k t) := by
  rcases k with a|a <;> rcases l with b|b
  · exact twisted₂ (apart_raw h) _ _ _ _ _ _
  · rw [port,port,source,source,twisted (apart_raw h.symm),neg_neg]
  · exact twisted (apart_raw h) _ _ _ _ _
  exact apart_raw h _ _ _ _

theorem crossing_sym {i j : Index n d} (h : i ≠ j) (k : Port) :
    (crossing i j k).IsSymm := by
  simp only [IsSymm,crossing,transpose_sub,transpose_mul,port_tr,port_swap h.symm,neg_sub_neg,
    Bool.not_false,Bool.not_true]

theorem crossing_rev {i j : Index n d} (h : i ≠ j) (k : Port) :
    crossing j i k = crossing i j k := by
  rw [crossing,crossing,port_swap h.symm,port_swap h.symm k k false,neg_sub_neg]

theorem tunnel_sym {i j : Index n d} (h : i ≠ j) (ξ : ℝ) : (tunnel i j ξ).IsSymm := by
  simp only [IsSymm,tunnel,transpose_sum,transpose_smul,(crossing_sym h _).eq]

theorem tunnel_rev {i j : Index n d} (h : i ≠ j) (ξ : ℝ) :
    tunnel j i ξ = tunnel i j ξ := sum_congr rfl fun k _ => by rw [crossing_rev h]

theorem beam_eq (i j : Index n d) : beam (seat i) (seat j) =
    ∑ k : Channel, (1/2:ℝ) • crossing i j (.inl k) := by
  simp only [beam,shaft,seat_field,crossing,port,source,smul_sub]

theorem tunnel_eq (i j : Index n d) (ξ : ℝ) :
    tunnel i j ξ = (1-ξ) • beam (seat i) (seat j) + ξ • bulk i j := by
  rw [tunnel,Fintype.sum_sum_type,beam_eq,bulk]
  simp only [weight,Finset.smul_sum,smul_smul,div_eq_mul_inv,one_mul]

theorem tunnel_zero (i j : Index n d) : tunnel i j 0 = beam (seat i) (seat j) := by
  rw [tunnel_eq,sub_zero,one_smul,zero_smul,add_zero]

end Dimer
end Mol
end Plaquette
