module

public import Plaquette.HaloRay
public import Plaquette.VaneLaw
public import Plaquette.LumenMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Follow the width, fixed-separation correlations and diagonal amplitude through a compact field family. -/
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

structure AtField (F : Cell P I E) (v : Copy m → Fin 4 → P) (β K a : ℝ)
    (W : Kernel (Option (Copy m × Copy m))) : Prop where
  lower : 1344000 ≤ K
  positive : 0 < a
  limit : SpinWave.Local (values F v (fun _ => none) β) id W
  nonnegative : ∀ {x y : Point}, x ≠ y → ∀ i j, 0 ≤ entries W i j x y
  leads : ∀ i, Alder.Leads K (entries W i i) a
  width : Alder.Reads F β K

theorem one_field {F : Cell P I E} {k : ℝ} (hc : 1344000 ≤ c)
    (hm : Macroscopic F v (fun _ => none) β c k) :
    ∃ W a, AtField F v β k a W := by
  obtain ⟨κ,_,hi,_,⟨W,hW,A,ha,_,ht,_⟩,hd,_⟩ := hm
  refine ⟨W,A,hc.trans hi.1,ha,hW,?_,diagonal_leads ht,hi.2.2.2.2.2 false⟩
  intro x y hxy i j
  refine le_trans ?_ ((hd id W strictMono_id hW).1 x y hxy (some (i,j))).1
  positivity

theorem follow_uniform {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : TendstoUniformlyOn f g atTop S) (hg : ContinuousOn g S)
    (hs : s ∈ S) (hu : ∀ n, u n ∈ S) (ht : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => f n (u n)) atTop (𝓝 (g s)) := by
  have he := (hg s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall hu⟩)
  refine Metric.tendsto_nhds.mpr fun ε hp => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2) (by positivity),
    Metric.tendsto_nhds.mp he (ε/2) (by positivity)] with n hn hn'
  have ha : dist (f n (u n)) (g (u n)) < ε/2 := by rw [dist_comm]; exact hn _ (hu n)
  exact (dist_triangle _ (g (u n)) _).trans_lt ((add_lt_add ha hn').trans_eq (add_halves _))

theorem field_tracks (h : UniformPhase G v β K S) (hs : s ∈ S)
    (hw : AtField (G s) v β (K s) (a s) (W s))
    (hu : ∀ n, u n ∈ S) (ht : Tendsto u atTop (𝓝 s)) :
    Lumen.Tracks (G ∘ u) v β (entries (W s)) := by
  intro i j x y hx
  obtain ⟨g,hg,he⟩ := h.2.2 x y hx (some (i,j))
  have hid : g s = W s (some (i,j)) x y :=
    tendsto_nhds_unique (he.tendsto_at hs) (hw.limit x y hx _)
  have hy := follow_uniform he hg hs hu ht
  rw [hid] at hy
  exact hy

end Result
end Plaquette
