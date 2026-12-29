module

public import Plaquette.VeilRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Orient all odd edges, allowing two boundary vertices during the induction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height

def ray (x y z : Site n) : ℤ := (if x=z then 1 else 0) - (if y=z then 1 else 0)
def balance (j : Current n) (z : Site n) : ℤ := ∑ e, ray e.1 (tip e) z * j e

theorem net_eq (j : Current n) (z : Site n) : net (realJ j) z = (balance j z:ℝ) := by
  rw [← dot_eq z (net (realJ j)),← out_as_net,outflow,balance,Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp [ray,dot,Pi.single_apply]

theorem source_eq (x y z : Site n) : source x y z = (ray x y z:ℝ) := by
  simp [source,dot,Pi.single_apply,ray,eq_comm]

theorem balance_add (j k : Current n) (z : Site n) :
    balance (j+k) z = balance j z + balance k z := by
  simp [balance,mul_add,sum_add_distrib]

theorem balance_sub (j k : Current n) (z : Site n) :
    balance (j-k) z = balance j z - balance k z := by
  simp [balance,mul_sub,sum_sub_distrib]

theorem balance_one (e : Bond n) (s : ℤ) (z : Site n) :
    balance (Pi.single e s) z = ray e.1 (tip e) z * s := by
  simp [balance,Pi.single_apply]

def Tame (j : Current n) (x y : Site n) := ∀ z, Even (balance j z - ray x y z)
def Arrows (A : Part n) (p : Current n) := ∀ e, |p e| = if e ∈ A then 1 else 0

theorem even_incident (hj : Tame j x y) (h : x ≠ y) :
    ∃ e ∈ stains j, e.1 = x ∨ tip e = x := by
  by_contra! he
  have hb : Even (balance j x) := by
    rw [even_iff_two_dvd,balance]
    refine Finset.dvd_sum ?_
    intro e _
    rw [← even_iff_two_dvd]
    by_cases h' : Even (j e)
    · exact h'.mul_left _
    obtain ⟨h₁,h₂⟩ := he e (stain_iff.mpr h')
    simp [ray,h₁,h₂]
  have hp := hj x
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hb
  simp [ray,Ne.symm h] at hu
  omega

theorem Tame.next (hj : Tame j x y) (h : (stains j).Nonempty) :
    ∃ (e : Bond n) (s : ℤ) (u v : Site n),
      e ∈ stains j ∧ |s| = 1 ∧
      ∀ z, ray u v z + ray e.1 (tip e) z * s = ray x y z := by
  by_cases he : x=y
  · obtain ⟨e,he'⟩ := h
    exact ⟨e,1,tip e,e.1,he',by simp,fun z => by simp [he,ray]⟩
  obtain ⟨e,he',he₀|he₀⟩ := even_incident hj he
  · exact ⟨e,1,tip e,y,he',by simp,fun z => by rw [← he₀];unfold ray;ring⟩
  exact ⟨e,-1,e.1,y,he',by simp,fun z => by rw [← he₀];unfold ray;ring⟩


end Veil
end Plaquette
