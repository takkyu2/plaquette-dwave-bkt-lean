module

public import Plaquette.Eigen
public import Plaquette.Excited
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local spectral gap of the four-site square, proved on every real occupation vector,
and the projected d-wave order parameter. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse

variable {l : Levels} {U d : ℝ}

def gap : ℝ := 11/1000

theorem energyS (x : Vec) (U d X Y δ : ℝ) :
    let a := run (sc 0) (readV x) / 4
    let b := run (sc 1) (readV x) / 8
    let c := run (sc 2) (readV x) / 4
    f18.energy U d X Y δ x = 576 * (qs U d X a b c - δ * ns a b c) := by
  dsimp only [Frame.energy]
  erw [quad3]
  simp [Band.coe,off,qs,ns,Frame.transform,sc,f18,band18]
  ring

theorem energyB (x : Vec) (U d X Y δ : ℝ) :
    let a := run (bc 0) (readV x) / 12
    let b := run (bc 1) (readV x) / 16
    let c := run (bc 2) (readV x) / 4
    f66.energy U d X Y δ x = 576 * (qb U Y a b c - δ * nb a b c) := by
  dsimp only [Frame.energy]
  erw [quad3]
  simp [Band.coe,off,qb,nb,Frame.transform,bc,f66,band66]
  ring

theorem projectionS (x : Vec) (l : Levels) :
    let a := run (sc 0) (readV x) / 4
    let b := run (sc 1) (readV x) / 8
    let c := run (sc 2) (readV x) / 4
    (sUnit l ⬝ᵥ x)^2 = 4 * (ls l a b c ^ 2 / sLen l) := by
  dsimp only
  have hp := sLen_pos l
  simp only [sUnit,sVec,combine,add_dotProduct,smul_dotProduct,ket_dot,smul_eq_mul,ls]
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem projectionB (x : Vec) (l : Levels) :
    let a := run (bc 0) (readV x) / 12
    let b := run (bc 1) (readV x) / 16
    let c := run (bc 2) (readV x) / 4
    (bUnit l ⬝ᵥ x)^2 = 4 * (lb l a b c ^ 2 / bLen l) := by
  dsimp only
  have hp := bLen_pos l
  simp only [bUnit,bVec,combine,add_dotProduct,smul_dotProduct,ket_dot,smul_eq_mul,lb]
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem Matches.controlS (h : Matches l U d) {δ : ℝ} (hd : 0 ≤ δ) (hD : δ ≤ 1) (x : Vec) :
    0 ≤ f18.energy U d l.X l.Y δ x + 144 * δ * (sUnit l ⬝ᵥ x)^2 := by
  have e (a b c : ℝ) : 0 ≤ 576 * (qs U d l.X a b c - δ * ns a b c) +
      144 * δ * (4 * (ls l a b c ^ 2 / sLen l)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hD) (h.posS a b c),
      mul_le_mul_of_nonneg_left (h.gapS a b c) hd]
  rw [energyS,projectionS]
  exact e _ _ _

theorem Matches.controlB (h : Matches l U d) {δ : ℝ} (hd : 0 ≤ δ) (hD : δ ≤ 1) (x : Vec) :
    0 ≤ f66.energy U d l.X l.Y δ x + 144 * δ * (bUnit l ⬝ᵥ x)^2 := by
  have e (a b c : ℝ) : 0 ≤ 576 * (qb U l.Y a b c - δ * nb a b c) +
      144 * δ * (4 * (lb l a b c ^ 2 / bLen l)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hD) (h.posB a b c),
      mul_le_mul_of_nonneg_left (h.gapB a b c) hd]
  rw [energyB,projectionB]
  exact e _ _ _

theorem split_energy (l : Levels) (U d δ : ℝ) (x : Vec) :
    (highFrames.map (fun f => f.energy U d l.X l.Y δ x)).sum +
      f18.energy U d l.X l.Y δ x + f66.energy U d l.X l.Y δ x =
      144 * (x ⬝ᵥ (shifted U d l.X l.Y 0 *ᵥ x) - δ * (x ⬝ᵥ x)) := by
  have e := full_energy U d l.X l.Y δ x
  rw [split_frames] at e
  simp only [highFrames,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    shifted,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    add_zero] at e ⊢
  linarith

theorem projection_dot (l : Levels) (x : Vec) :
    x ⬝ᵥ project l x = (sUnit l ⬝ᵥ x)^2 + (bUnit l ⬝ᵥ x)^2 := by
  rw [project,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_comm x,
    dotProduct_comm x,smul_eq_mul,smul_eq_mul,sq,sq]

theorem Matches.at_gap (h : Matches l U d) {δ : ℝ} (hd : 0 ≤ δ) (hD : δ ≤ 1)
    (hF : ∀ f ∈ highFrames, f.b.good U d l.X l.Y δ) (x : Vec) :
    δ * (x ⬝ᵥ x - x ⬝ᵥ project l x) ≤ x ⬝ᵥ (shifted U d l.X l.Y 0 *ᵥ x) := by
  have hh : 0 ≤ (highFrames.map (fun f => f.energy U d l.X l.Y δ x)).sum :=
    high_nonneg U d l.X l.Y δ x hF
  rw [projection_dot]
  linarith [split_energy l U d δ x,h.controlS hd hD x,h.controlB hd hD x]

theorem Matches.fock_gap (h : Matches l U d) (x : Vec) :
    gap * (x ⬝ᵥ x - x ⬝ᵥ project l x) ≤ x ⬝ᵥ (shifted U d l.X l.Y 0 *ᵥ x) :=
  h.at_gap (by norm_num [gap]) (by norm_num [gap]) (excited_gap h) x

theorem projection_error (l : Levels) (x : Vec) :
    x ⬝ᵥ x - x ⬝ᵥ project l x = (x - project l x) ⬝ᵥ (x - project l x) := by
  have hh : project l x ⬝ᵥ project l x = x ⬝ᵥ project l x := by
    have ht : ∀ y z, project l y ⬝ᵥ z = y ⬝ᵥ project l z := by
      intro y z
      simp only [project,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
        dotProduct_comm y (sUnit l),dotProduct_comm y (bUnit l),smul_eq_mul]
      ring
    rw [ht,project_twice]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hh,dotProduct_comm (project l x) x]
  ring

theorem Matches.kernel_iff (h : Matches l U d) (x : Vec) :
    shifted U d l.X l.Y 0 *ᵥ x = 0 ↔ project l x = x := by
  constructor
  · intro hx
    have he := h.fock_gap x
    rw [hx,dotProduct_zero,projection_error,gap] at he
    suffices he' : x - project l x = 0 from (sub_eq_zero.mp he').symm
    apply dotProduct_self_eq_zero.mp
    have hpos : 0 ≤ (x - project l x) ⬝ᵥ (x - project l x) :=
      sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  · intro he
    rw [← he,project,mulVec_add,mulVec_smul,mulVec_smul,h.s_zero,h.b_zero]
    simp

/-- Isolated square crossing with a quantitative gap and a charge-two matrix element. -/
theorem local_doublet (U d : ℝ) (hU : 3/2 ≤ U) (hU' : U ≤ 3)
    (hd : -(1/10) ≤ d) (hd' : d ≤ 13/20) :
    ∃ l : Levels,
      sUnit l ⬝ᵥ sUnit l = 1 ∧ bUnit l ⬝ᵥ bUnit l = 1 ∧ sUnit l ⬝ᵥ bUnit l = 0 ∧
      singletXY (sUnit l) ∧ singletXY (bUnit l) ∧
      electrons.mat *ᵥ sUnit l = (2:ℝ) • sUnit l ∧
      electrons.mat *ᵥ bUnit l = (4:ℝ) • bUnit l ∧
      bare U d *ᵥ sUnit l = (-l.X) • sUnit l ∧ bare U d *ᵥ bUnit l = (-l.Y) • bUnit l ∧
      shifted U d l.X l.Y 0 *ᵥ sUnit l = 0 ∧ shifted U d l.X l.Y 0 *ᵥ bUnit l = 0 ∧
      (∀ x, (11/1000:ℝ) * (x ⬝ᵥ x - x ⬝ᵥ project l x) ≤
        x ⬝ᵥ (shifted U d l.X l.Y 0 *ᵥ x)) ∧
      (∀ x, shifted U d l.X l.Y 0 *ᵥ x = 0 ↔ project l x = x) ∧
      8/25 < m0 l ∧
      ∀ x, project l (pairD *ᵥ project l x) = (m0 l * (sUnit l ⬝ᵥ x)) • bUnit l := by
  obtain ⟨l,h⟩ := exists_levels ((box_eq _ _).mpr ⟨hU,hU',hd,hd'⟩)
  exact ⟨l,s_normal _,b_normal _,sb_orth _,s_singlet _,b_singlet _,s_charge _,b_charge _,
    h.s_energy,h.b_energy,h.s_zero,h.b_zero,h.fock_gap,h.kernel_iff,h.lower_overlap,compressed_d _⟩

end Local
end Plaquette
