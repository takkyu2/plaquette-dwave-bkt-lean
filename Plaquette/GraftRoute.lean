module

public import Plaquette.GraftTrace
public import Plaquette.TrackRigid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Incidence and support for an embedding of an active edge set. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Graft
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Cellar Cellar.Wire Beads
open Harmonic Seed.Coat Arbor
open scoped Matrix.Norms.L2Operator Classical
variable {E D V W ι ρ κ ν J O : Type}

variable [DecidableEq V] [DecidableEq W]
  {G : RouteMap V E} {H : RouteMap W D} {v : V ↪ W} {p : E ↪ D} {A : Finset E}

structure Route (G : RouteMap V E) (H : RouteMap W D) (v : V ↪ W) (p : E ↪ D)
    (A : Finset E) : Prop where
  src : ∀ e ∈ A, H.src (p e) = v (G.src e)
  dst : ∀ e ∈ A, H.dst (p e) = v (G.dst e)

theorem Route.ends (h : Route G H v p A) (e : E) (he : e ∈ A) :
    H.ends (p e) = (G.ends e).map v := by
  rw [RouteMap.ends,h.src e he,h.dst e he,RouteMap.ends,map_insert,map_singleton]

theorem Route.support (h : Route G H v p A) :
    H.support (A.map p) = (G.support A).map v := by
  ext w
  constructor
  · intro hw
    obtain ⟨u,hu,h₁⟩ := mem_biUnion.mp hw
    obtain ⟨e,he,rfl⟩ := mem_map.mp hu
    rw [h.ends e he] at h₁
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h₁
    exact mem_map.mpr ⟨x,mem_biUnion.mpr ⟨e,he,hx⟩,rfl⟩
  intro hw
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
  obtain ⟨e,he,h₁⟩ := mem_biUnion.mp hx
  refine mem_biUnion.mpr ⟨p e,mem_map.mpr ⟨e,he,rfl⟩,?_⟩
  rw [h.ends e he]
  exact mem_map.mpr ⟨x,h₁,rfl⟩

variable [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
theorem mapped_pack (L : Sq κ →ₐ[ℝ] Sq ν) {u : V → Sq κ} {w : W → Sq ν}
    (A : Finset V) (hu : ∀ S, Separate S u) (hw : ∀ S, Separate S w)
    (h : ∀ i, L (u i) = w (v i)) :
    L (pack A u) = pack (A.map v) w := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have h' : v x ∉ A.map v := by
      intro ht
      obtain ⟨y,hy,he⟩ := mem_map.mp ht
      exact hx ((v.injective he) ▸ hy)
    rw [(hu _).insert_head hx,map_mul,h,ih,map_insert,(hw _).insert_head h']

end Graft
end Plaquette
