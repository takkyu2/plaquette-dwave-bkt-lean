module

public import Plaquette.HaloFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The far-field estimate for an arbitrary sequence of chemical potentials and directions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open SpinWave
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
    {G : ℝ → Cell P I E} {v : Copy m → Fin 4 → P} {β c : ℝ} {K a : ℝ → ℝ} {S : Set ℝ}
    {W : ℝ → Kernel (Option (Copy m × Copy m))} {s : ℝ} {u : ℕ → ℝ}
    {X Y : ℕ → Point} {i j : Copy m}

def Spans (G : ℝ → Cell P I E) (v : Copy m → Fin 4 → P) (β : ℝ) (S : Set ℝ) :=
  ∀ θ : ℕ → ℝ, (∀ n, θ n ∈ S) → ∃ p M, Lumen.Coverage (G ∘ θ) v β p M

def AtAll (G : ℝ → Cell P I E) (v : Copy m → Fin 4 → P) (β : ℝ) (K a : ℝ → ℝ)
    (W : ℝ → Kernel (Option (Copy m × Copy m))) (S : Set ℝ) :=
  ∀ s ∈ S, AtField (G s) v β (K s) (a s) (W s)

theorem field_ready (h : UniformPhase G v β K S) (hc : Spans G v β S) (hs : s ∈ S)
    (hw : AtAll G v β K a W S)
    (hu : ∀ n, u n ∈ S) (ht : Tendsto u atTop (𝓝 s)) :
    Halo.Prepared (G ∘ u) v β (K s) (a s) := by
  refine ⟨hc u hu,?_,entries (W s),field_tracks (W:=W) (a:=a) h hs (hw s hs) hu ht,(hw s hs).leads⟩
  refine follow_uniform (f:=fun n x => stiffness (G x) n none β false)
    (g:=fun x => PairLimit.variance (K x)/β) (u:=u) (h.2.1 false) ?_ hs hu ht
  intro r hr
  have hp : 0 < K r := lt_of_lt_of_le (by norm_num) (hw r hr).lower
  exact (SpinWave.response_limit hp (h.1 r hr)).div_const _

theorem distant_pair (hβ : 0 < β) (h : UniformPhase G v β K S) (hc : Spans G v β S)
    (hw : AtAll G v β K a W S) (hs : s ∈ S)
    (hu : ∀ n, u n ∈ S) (ht : Tendsto u atTop (𝓝 s)) (hf : Alder.far X Y) (i j : Copy m) :
    Tendsto (fun d => Alder.scale (K (u d)) (X d) (Y d) * entries (W (u d)) i j (X d) (Y d))
      atTop (𝓝 (a s)) := by
  have hl := (h.1 s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hu⟩)
  apply Halo.ray (A:=fun d => entries (W (u d))) (Y:=G ∘ u) (V:=v)
    (i:=i) (j:=j) hf (hw s hs).lower hβ (hw s hs).positive hl
  · refine Eventually.of_forall fun d => ?_
    have hd := hw (u d) (hu d)
    refine ⟨hd.width,hc (fun _ => u d) (fun _ => hu d),?_⟩
    exact fun b c _ _ hx => hd.limit _ _ hx (some (b,c))
  · exact fun φ hφ => field_ready h hc hs hw (fun n => hu (φ n)) (ht.comp hφ)
  exact hf.apart.mono fun d hd => (hw (u d) (hu d)).nonnegative hd i j

end Result
end Plaquette
