module

public import Plaquette.WaveRatio
public import Plaquette.PoleDist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Local compactness on the integer lattice for every fixed array of observables. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


variable {X : Type} {n : ℕ} {V : Boxes X} {φ : ℕ → ℕ} {G : Kernel X}

theorem rad_int (j : ℤ) (h : 2*j.natAbs ≤ side n) : rad (j : Coord n) = j.natAbs := by
  cases j with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast,Int.cast_natCast,Int.natAbs_natCast] at *
    exact small_rad h
  | negSucc k =>
    simp only [Int.cast_negSucc,Int.natAbs_negSucc] at *
    simpa [rad_neg] using (show rad (-((k:Coord n)+1)) = k+1 by
      rw [rad_neg,← Nat.cast_succ,small_rad h])

theorem radius_eq (x y : Point) : ∀ᶠ n in atTop,
    R (place n x - place n y) = radius x y := by
  filter_upwards [eventually_ge_atTop (2*radius x y)] with n hn
  simp only [R,place,Prod.fst_sub,Prod.snd_sub,← Int.cast_sub]
  unfold side radius at *
  rw [rad_int _ (by unfold side;omega),rad_int _ (by unfold side;omega)]

theorem radius_pos {x y : Point} (h : x ≠ y) : 0 < radius x y := by
  contrapose! h
  unfold radius at h
  exact Prod.ext (by omega) (by omega)

theorem place_ne {x y : Point} (h : x ≠ y) :
    ∀ᶠ n in atTop, place n x ≠ place n y := by
  filter_upwards [radius_eq x y] with n hn he
  rw [he,sub_self,R_zero] at hn
  exact (radius_pos h).ne hn

theorem compact [Countable X] (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (h : ∀ᶠ n in atTop, ∀ x y : Site n, x ≠ y → ∀ a, |V n a x y| ≤ 1) :
    ∃ (ψ : ℕ → ℕ) (G : Kernel X), StrictMono ψ ∧ Local V (φ ∘ ψ) G := by
  let W (i : ℕ) (u : X × Point × Point) :=
    if place (φ i) u.2.1 = place (φ i) u.2.2 then 0
    else V (φ i) u.1 (place (φ i) u.2.1) (place (φ i) u.2.2)
  let B : Set (X × Point × Point → ℝ) := {v | ∀ u, v u ∈ Set.Icc (-1:ℝ) 1}
  have hc : IsCompact B := isCompact_pi_infinite fun _ => isCompact_Icc
  have ht : ∀ᶠ i in atTop, W i ∈ B := by
    filter_upwards [hφ.tendsto_atTop.eventually h] with i hi u
    unfold W
    split
    · exact ⟨by norm_num,by norm_num⟩
    next he => exact abs_le.mp (hi _ _ he _)
  obtain ⟨g,_,ψ,hψ,hl⟩ := hc.tendsto_subseq' ht.frequently
  refine ⟨ψ,fun a x y => g (a,x,y),hψ,?_⟩
  intro x y hxy a
  apply ((tendsto_pi_nhds.mp hl) (a,x,y)).congr'
  filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (place_ne hxy)] with i hi
  exact ite_eq_right hi

end SpinWave
end Plaquette
