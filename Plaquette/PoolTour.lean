module

public import Plaquette.PoolMerge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The Poisson and Gaussian inputs pay all costs and provide the two signed endpoints, for every pair of cutoffs. -/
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

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

open Theta.Width

def Ready (a s z : ℝ) (F : Pool n α) :=
  Catalogue a s F.gate F.label F.list F.value (F.wt z) F.degree

def BalancedAt (s z : ℝ) (F : Pool n α) :=
  Symmetries s F.gate F.label F.list F.value (F.wt z) F.degree

def GoodPath (a : ℝ) (k : ℕ) (F : Pool n α) :=
  Tour a k (-Theta.change a) (Theta.change a) (Theta.root a)
    F.gate F.label F.list F.value F.wt F.degree

def keyBond (n : ℕ) (α : Type) : Bond n × ℤ ↪ Combo n α :=
  ⟨Sum.inl,Sum.inl_injective⟩

theorem front (hf : F.Higher) (a z : ℝ) (i j : ℕ) :
    let B := fullSet a i j F
    Leading B.label B.list B.value (B.wt z) B.degree
      (keyBond n α) (Theta.band (Theta.size i)) (Theta.coeff a i z) := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  ext u
  rcases u with v|v
  · rw [top,mem_filter];simp [fullSet,join,bonds,keyBond]
  have hh := Higher.join (modes_higher (n:=n) (i:=j)) hf
  have hv : ∀ h : v ∈ ((modes n j).join F).list, ((modes n j).join F).degree v ≠ 1 := by
    intro h; have := hh _ h;omega
  rw [top,mem_filter]
  have hf' : Sum.inr v ∉ ((univ ×ˢ Theta.band (Theta.size i)).map (keyBond n α)) := by
    simp [keyBond]
  exact iff_of_false (fun h => hv (by simpa [fullSet,join] using h.1) h.2) hf'

theorem ready (ha : Big a) (hx : z ∈ Theta.interval a)
    (hf : F.Safe a (Theta.root a z) z spare) (hp : F.Plain) (i j : ℕ) :
    (fullSet a i j F).Ready a (Theta.root a z) z :=
  (full_safe ha hx hf hp i j).book (by norm_num [spare,tiny])

theorem tour (ha : Big a) (hv : 6 < side n)
    (hp : F.Plain) (hd : F.Higher) (hm : F.Smooth (Theta.interval a))
    (hf : ∀ z ∈ Theta.interval a, F.Safe a (Theta.root a z) z spare)
    (hb : ∀ z ∈ Theta.interval a, (fullSet a i j F).BalancedAt (Theta.root a z) z)
    (k : ℕ) : (fullSet a i j F).GoodPath a k := by
  refine ⟨Theta.Width.order ha,fun _ hx => root_mem ha hx,root_cont ha,full_smooth ha hm _ _,
    fun _ hx => ready ha hx (hf _ hx) hp _ _,fun _ hx => (Symmetries.both (hb _ hx)).1,
    fun _ hx => (Symmetries.both (hb _ hx)).2,?_,?_⟩
  · exact (front hd a _ i j).left hv ha (fun _ hy => Theta.Width.left ha hy i) k
  exact (front hd a _ i j).right hv ha (fun _ hy => Theta.Width.right ha hy i) k

end Pool

end Seed
end Plaquette
