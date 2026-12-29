module

public import Plaquette.DimerPort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Physical single-electron fields are odd in the molecular frame, including the auxiliary sites. -/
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


theorem port_image (i : Index n d) (k : Port) (q : Bool) :
    ∃ H, (seat i).atSite H = port i k q ∧ ∀ l, Mol.low l * (H * Mol.low l) = 0 := by
  rcases k with a|a
  · refine ⟨field (seat i) a q,seat_field i a q,fun l => ?_⟩
    rw [field,arm_eq,sub_mul,mul_sub,Duo.low_act1,Duo.low_act1,sub_zero]
  obtain ⟨b,rfl⟩ := (Seven.orbital (switch (sideAt i))).surjective a
  refine ⟨(phase (negative i.1)).val b • act1 q b,?_,fun l => ?_⟩
  · rw [map_smul,seat_act,smul_smul,(phase _).sq,one_smul,port,source,raw_act]
  rw [Matrix.smul_mul,Matrix.mul_smul,Duo.low_act1,smul_zero]

theorem port_clear {i j : Index n d} (h : i ≠ j) (l : Levels) (k : Port) (q t : Bool) :
    Duo.oneP (seat i) l * (port i k q * port j k t) * Duo.oneP (seat i) l = 0 := by
  obtain ⟨H,hH,hP⟩ := port_image i k q
  obtain ⟨K,hK,_⟩ := port_image j k t
  rw [← hH,← hK,Duo.oneP,Matrix.mul_assoc,Matrix.mul_assoc,
    ((apart_seat h).left (Duo.low_pass l) _).symm.eq,← Matrix.mul_assoc ((seat i).atSite _),
    ← Matrix.mul_assoc _ _ ((seat j).atSite _),← map_mul,← map_mul,
    Matrix.mul_assoc (Mol.low l),hP,map_zero,zero_mul]

theorem tunnel_clear {i j : Index n d} (h : i ≠ j) (l : Levels) (ξ : ℝ) :
    Duo.oneP (seat i) l * tunnel i j ξ * Duo.oneP (seat i) l = 0 := by
  simp only [tunnel,crossing,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.sub_mul,port_clear h,sub_self,smul_zero,sum_const_zero]

theorem port_far {i j : Index n d} (h : i ≠ j) (a : Orb) (t : Bool) (k : Port) (q : Bool) :
    (raw i).atSite (act1 t a) * port j k q = -(port j k q * (raw i).atSite (act1 t a)) := by
  cases k
  · exact twisted (apart_raw h) _ _ _ _ _
  exact apart_raw h _ _ _ _

theorem tunnel_far {i j z : Index n d} (hl : z ≠ i) (hr : z ≠ j) (ξ : ℝ) (X : Op Orb) :
    Commute ((seat z).atSite X) (tunnel i j ξ) := by
  rw [seated,tunnel]
  apply Commute.sum_right
  intro k _
  have hh (t q : Bool) : Commute ((seat z).atSite X) (port i k t * port j k q) := by
    apply Commute.symm
    exact (raw z).comm (fun a b =>
      (turn_mul (port_far hl a b k t) (port_far hr a b k q)).symm) _
  exact ((hh _ _).sub_right (hh _ _)).smul_right _

theorem tunnel_comm {i j : Index n d} {B : Sq (Box n d)}
    (hl : ∀ X, Commute ((seat i).atSite X) B)
    (hr : ∀ X, Commute ((seat j).atSite X) B) (ξ : ℝ) :
    Commute (tunnel i j ξ) B := by
  rw [tunnel]
  apply Commute.sum_left
  intro k _
  have hh (t q : Bool) : Commute (port i k t * port j k q) B := by
    obtain ⟨X,hX,_⟩ := port_image i k t
    obtain ⟨Y,hY,_⟩ := port_image j k q
    rw [← hX,← hY]
    exact (hl X).mul_left (hr Y)
  exact ((hh _ _).sub_left (hh _ _)).smul_left _

end Dimer
end Mol
end Plaquette
