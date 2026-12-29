module

public import Plaquette.HypDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Symmetric finite integer kernels. The second argument of convolution can be any sequence, including a full Gaussian. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


def con (n : ℕ) (f g : ℤ → ℝ) (k : ℤ) := ∑ i ∈ band n, f i * g (k-i)
def cut (n : ℕ) (f : ℤ → ℝ) (k : ℤ) := if k ∈ band n then f k else 0
def point (k : ℤ) : ℝ := if k = 0 then 1 else 0

structure Small (n : ℕ) (f : ℤ → ℝ) : Prop where
  vanish : ∀ k ∉ band n, f k = 0
  reflect : ∀ k, f (-k) = f k

theorem point_small (n : ℕ) : Small n point := by
  refine ⟨fun k hk => ite_eq_right fun h : k = 0 => hk (h.symm ▸ zero_band n),fun k => ?_⟩
  simp [point]

theorem cut_small (h : ∀ k, f (-k) = f k) (n : ℕ) : Small n (cut n f) :=
  ⟨fun _ hk => ite_eq_right hk,fun k => by simp only [cut,neg_band,h]⟩

theorem Small.raise (hf : Small n f) (hi : n ≤ i) : Small i f :=
  ⟨fun k hk => hf.vanish k (fun h => hk (band_mono hi h)),hf.reflect⟩

theorem Small.plus (hf : Small n f) (hg : Small n g) : Small n (fun i => f i+g i) :=
  ⟨fun k hk => by rw [hf.vanish _ hk,hg.vanish _ hk,zero_add],
    fun k => by rw [hf.reflect,hg.reflect]⟩

theorem Small.scale (hf : Small n f) (x : ℝ) : Small n (fun i => x*f i) :=
  ⟨fun k hk => by rw [hf.vanish _ hk,mul_zero],fun k => by rw [hf.reflect]⟩

theorem Small.sub (hf : Small n f) (hg : Small n g) : Small n (fun i => f i-g i) :=
  ⟨fun k hk => by rw [hf.vanish _ hk,hg.vanish _ hk,sub_zero],
    fun k => by rw [hf.reflect,hg.reflect]⟩

theorem Small.con (hf : Small n f) (hg : Small i g) : Small (n+i) (con n f g) := by
  constructor
  · intro k hk
    refine sum_eq_zero fun m hm => ?_
    have hw : k-m ∉ band i := by
      intro hu
      simp only [band,mem_Icc,Nat.cast_add] at hk hm hu
      omega
    rw [hg.vanish _ hw,mul_zero]
  intro k
  refine sum_bij (fun m _ => -m) (fun _ h => neg_band.mpr h)
    (fun _ _ _ _ h => neg_injective h) (fun m hm => ⟨-m,neg_band.mpr hm,neg_neg _⟩) ?_
  intro m _
  rw [hf.reflect,show -k-m = -(k- -m) by omega,hg.reflect]

theorem con_point (n : ℕ) (g : ℤ → ℝ) : con n point g = g := by
  funext k
  simp [con,point,ite_mul]

theorem con_raise (hf : Small n f) (h : n ≤ i) (g : ℤ → ℝ) : con i f g = con n f g := by
  funext k
  exact (sum_subset (band_mono h) fun l _ hl => by rw [hf.vanish l hl,zero_mul]).symm

end Theta
end Plaquette
