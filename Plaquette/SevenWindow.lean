module

public import Plaquette.SevenApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Uniform perturbation bounds on a fixed open neighborhood, independent of g.
A narrow box suffices for existence. No claim of maximal width is made. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

def rad : ℝ := 1/10^12
structure Region (U d μ t α : ℝ) : Prop where
  rep : |U-2| ≤ rad
  dia : |d-517/1000| ≤ rad
  pot : |μ| ≤ rad
  endpt : |t-1| ≤ rad
  aux : |α| ≤ rad

theorem link_cap (i j : Fin 7) : Bound (link i j).mat 4 := by
  have e := Bound.sum_const (fun b : Bool => hop_bound Fin.val (slot j b) (slot i b))
  rw [link_eq,both]
  exact (e.add e.transpose).neg.mono (by norm_num)

theorem n_cap (i : Fin 7) (b : Bool) : Bound (number (slot i b)) 1 := by
  rw [← occupancy Fin.val]
  exact (create_bound Fin.val _).mul_one (create_bound Fin.val _).transpose

theorem site_cap (i : Fin 7) : Bound (nSite i).mat 2 := by
  rw [nSite_eq]
  exact ((n_cap i _).add (n_cap i _)).mono (by norm_num)

theorem rep_cap : Bound repulsion.mat 28 := by
  rw [repulsion_eq]
  have l (i : Fin 7) := (n_cap i false).mul_one (n_cap i true)
  simpa only [sub_eq_add_neg] using (Bound.sum_const
    (fun i => ((l i).smul 2).add ((n_cap i false).add (n_cap i true)).neg)).mono
    (show (Fintype.card (Fin 7) : ℝ) * (|2| * 1 + (1+1)) ≤ 28 by norm_num)

theorem hub_cap : Bound hub.mat 16 := by
  simp only [hub,Rule.add]
  exact (((link_cap _ _).add (link_cap _ _)).add
    ((link_cap _ _).add (link_cap _ _))).mono (by norm_num)

theorem diag_cap : Bound diagonals.mat 8 := by
  simp only [diagonals,Rule.add,Rule.times,Int.cast_neg,Int.cast_one,neg_one_smul]
  exact ((link_cap _ _).add (link_cap _ _).neg).mono (by norm_num)

theorem pot_cap : Bound corners.mat 8 := by
  simp only [corners,Rule.add,Rule.times,Int.cast_neg,Int.cast_one,neg_one_smul]
  exact (((site_cap _).add (site_cap _)).add ((site_cap _).add (site_cap _)).neg).mono
    (by norm_num)

theorem aux_cap : Bound auxiliary.mat 4 := by
  simp only [auxiliary,Rule.add,Rule.times,Int.cast_neg,Int.cast_one,neg_one_smul]
  exact ((site_cap _).add (site_cap _).neg).mono (by norm_num)

variable {U d μ t α : ℝ}

theorem Region.change (p : Region U d μ t α) :
    Bound (h U d μ t α - core) (5/10^11) := by
  have e : h U d μ t α - core = ((U-2)/2) • repulsion.mat +
      (t-1) • hub.mat + (d-517/1000) • diagonals.mat + μ • corners.mat + α • auxiliary.mat := by
    unfold core h
    module
  rw [e]
  refine (((((rep_cap.smul _).add (hub_cap.smul _)).add (diag_cap.smul _)).add
    (pot_cap.smul _)).add (aux_cap.smul _)).mono ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have a := p.rep
  have b := p.dia
  have c := p.pot
  have j := p.endpt
  have k := p.aux
  unfold rad at a b c j k
  linarith

theorem cs (v w : Vec) : (v ⬝ᵥ w)^2 ≤ (v ⬝ᵥ v)*(w ⬝ᵥ w) := by
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ v w

theorem act_size {A : Op Orb} {r : ℝ} (p : Bound A r) (s : 0 ≤ r) (v : Vec) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ r^2 * (v ⬝ᵥ v) := by
  rw [← gram_quad,sq]
  exact (p.transpose.mul p s s).quad _

end Seven
end Plaquette
