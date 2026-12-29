module

public import Plaquette.BirchEig
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Analytic continuation of a finite simple eigenpair, with a fixed linear normalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {A : ℂ → Matrix ι ι ℂ} {x : ι → ℂ} {e : ℂ}

structure Branch (A : ℂ → Matrix ι ι ℂ) (x : ι → ℂ) (e : ℂ)
    (u : ℂ → ℂ) (v : ℂ → ι → ℂ) : Prop where
  base : u 0 = e
  first : v 0 = x
  level : AnalyticAt ℂ u 0
  column : AnalyticAt ℂ v 0
  fixed : ∀ᶠ t in 𝓝 (0:ℂ), x ⬝ᵥ v t = x ⬝ᵥ x
  eig : ∀ᶠ t in 𝓝 (0:ℂ), A t *ᵥ v t = u t • v t

def Regular (A : ℂ → Matrix ι ι ℂ) :=
  ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0

theorem Regular.system_smooth (h : Regular A) (x : ι → ℂ) (e : ℂ) :
    ContDiffAt ℂ ω (system A x) (0,(e,x)) := by
  unfold system
  apply ContDiffAt.prodMk
  · simp only [dotProduct]
    fun_prop
  apply ContDiffAt.sub _ (by fun_prop)
  rw [contDiffAt_pi]
  intro i
  simp only [mulVec,dotProduct]
  apply ContDiffAt.sum
  intro j _
  refine ContDiffAt.mul ?_ (by fun_prop)
  exact ((h i j).contDiffAt (n:=ω)).comp (0,e,x) contDiffAt_fst

theorem branch (ha : Regular A) (h : Simple (A 0) x e) :
    ∃ u v, Branch A x e u v := by
  obtain ⟨g,hg,hd,he⟩ := solve (ha.system_smooth x e) h.kernel
  refine ⟨fun t => (g t).1,fun t => (g t).2,congrArg Prod.fst hg,congrArg Prod.snd hg,
    (contDiffAt_fst.comp 0 hd.contDiffAt).analyticAt,(contDiffAt_snd.comp 0 hd.contDiffAt).analyticAt,
    he.mono fun _ ht => congrArg Prod.fst ht,?_⟩
  filter_upwards [he] with t ht
  have hh := congrArg Prod.snd ht
  simp only [system,h.eig,sub_self,sub_eq_zero] at hh
  exact hh

end Birch
end Plaquette
