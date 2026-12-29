module

public import Plaquette.SeedTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A one-dimensional alternating Gaussian sum suffices for the first step, with identical bounds for all torus sizes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}

variable {i l : Bool} {u v : Bond n} {m₀ : ℤ}


variable {V : Finset ℤ} {f₀ : ℤ → ℝ} {κ : Bond n × ℤ ↪ α}

structure Leading (L : α → Label n) (E : Finset α) (W : α → Word n) (c : α → ℂ)
    (e : α → ℕ) (κ : Bond n × ℤ ↪ α) (V : Finset ℤ) (f : ℤ → ℝ) : Prop where
  top_eq : top e E = (univ ×ˢ V).map κ
  loc : ∀ u m, L (κ (u,m)) = seats u
  word : ∀ u m, W (κ (u,m)) = digit u m
  coeff : ∀ u, ∀ m ∈ V, c (κ (u,m)) = f m

def slopeSum (s y : ℝ) (V : Finset ℤ) (f : ℤ → ℝ) :=
  ∑ m ∈ V, f m * (m:ℝ)^2 * gaussian s y m / (2*s^2)

def backwards (n : ℕ) : Bond n := (0,true)
def onwards (n : ℕ) : Bond n := (step false,true)

theorem contributing (u : Bond n) :
    (0 ∈ seats u ∧ u.2 = true) ↔ (u = backwards n ∨ u = onwards n) := by
  rcases u with ⟨x,_|_⟩ <;>
    simp [backwards,onwards,seats]
  rw [eq_comm (a:=(0:Site n)) (b:=x),eq_comm (a:=(0:Site n)) (b:=x-step false),sub_eq_zero]

theorem Leading.tensor_first (g : Leading L E W c e κ V f₀) (hs : 6 < side n)
    (s : ℝ) (k : ℕ) :
    tensor 0 k (first s L E W c e) 0 false false =
      ((↑(slopeSum s (edgeRate k (backwards n)) V f₀ +
       slopeSum s (edgeRate k (onwards n)) V f₀ : ℝ)):ℂ) := by
  have ha (i : α) (hi : i ∈ top e E) : L i ∈ labels n 0 := by
    rw [g.top_eq] at hi
    obtain ⟨⟨u,m⟩,_,rfl⟩ := mem_map.mp hi
    rw [g.loc];exact seats_label _
  rw [first,tensor_press k ha,g.top_eq,sum_map,sum_product]
  have hh (u : Bond n) :
      ∑ m ∈ V, partAt k (L (κ (u,m))) (c (κ (u,m)) • letter s 0 0 (W (κ (u,m)))) =
        if u = backwards n ∨ u = onwards n then (slopeSum s (edgeRate k u) V f₀:ℂ) else 0 := by
    unfold slopeSum
    rw [Complex.ofReal_sum,ite_sum_zero]
    refine sum_congr rfl fun m hm => ?_
    rw [g.loc,g.word,g.coeff u m hm,partAt_edge k hs]
    simp only [contributing]
  simp_rw [hh]
  rw [← sum_filter]
  have he : univ.filter (fun u : Bond n => u = backwards n ∨ u = onwards n) =
      {backwards n,onwards n} := by ext; simp
  have hn : backwards n ≠ onwards n := by
    simp [backwards,onwards,Ne.symm (step_ne_zero (n:=n) false)]
  rw [he,sum_insert (mt mem_singleton.mp hn),sum_singleton,Complex.ofReal_add]

end Seed
end Plaquette
