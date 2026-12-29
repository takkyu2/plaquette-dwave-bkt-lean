module

public import Plaquette.MolVaporItem
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Obtain one radius and one bound for the table, then slide the center. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

open Coarse.Sky
open Plaquette.Cellar.Wire.Vapor
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

omit [DecidableEq O]
theorem table [Nonempty J] (h : Regular P J O δ R σ) (hx : |x| ≤ 201/500) :
    Table (Air.Germ x) P σ J O := by
  have hr := adjust h hx
  have hv : Air.Germ x (fun y => ampD P.l (vary P σ y).r) :=
    (Air.Germ.const (m0 P.l)).mul (factor h.setting hx)
  have he := edge (x:=x) P σ J O
  have hz := (Air.Germ.bessel (link O h.setting hx)).inv (Circle.center_pos hr.linkX_nn).ne'
  have hl := hz.mul (germ_exp he)
  have hn := home_germ (x:=x) P σ J h.matchL
  exact ⟨voltage_germ _,rest_germ ..,he,normalize J P σ h.matchL,
    hv.inv (ne_of_gt (lt_trans (by norm_num) (ampD_min h.matchL (setting h.setting hx).reference))),hz,hn,
    hn.inv (node_pos _ _).ne',hl,hl.inv (edge_pos hr).ne',hv.sq⟩

theorem Table.map {T Z : (ℝ → ℝ) → Prop} (h : Table T P σ J O) (f : ∀ u, T u → Z u) :
    Table Z P σ J O :=
  ⟨f _ h.volt,f _ h.off,f _ h.shift,f _ h.unit,f _ h.source,f _ h.zero,
    f _ h.node,f _ h.nodeInv,f _ h.link,f _ h.linkInv,f _ h.scale⟩

theorem Table.take {α : Type} {l : Filter α} {T : α → (ℝ → ℝ) → Prop}
    (h : Table (fun u => ∀ᶠ i in l, T i u) P σ J O) : ∀ᶠ i in l, Table (T i) P σ J O := by
  filter_upwards [h.volt,h.off,h.shift,h.unit,h.source,h.zero,h.node,h.nodeInv,h.link,h.linkInv,h.scale]
    with i a b c d e f j k m n p
  exact ⟨a,b,c,d,e,f,j,k,m,n,p⟩

abbrev Board (P : Tuning) (σ : ℝ) (J O : Type) [Fintype J] [DecidableEq J] [Fintype O]
    (x R K : ℝ) := Table (Air.Holds x R K) P σ J O

theorem Table.hold (h : Table (Air.Germ x) P σ J O) :
    ∃ K ≥ 1, ∀ᶠ r : ℝ in 𝓝[>] 0, Board P σ J O x r K := by
  have hh (u : ℝ → ℝ) (hu : Air.Germ x u) :
      ∀ᶠ K : ℝ in atTop, ∀ᶠ r : ℝ in 𝓝[>] 0, Air.Holds x r K u := by
    obtain ⟨k,_,hk⟩ := hu.hold
    exact (eventually_ge_atTop k).mono fun _ h => hk.mono fun _ h' => bigger h' h
  have ht := (h.map hh).take (T:=fun k u => ∀ᶠ r : ℝ in 𝓝[>] 0, Air.Holds x r k u)
  obtain ⟨K,hK,hk⟩ := ((eventually_ge_atTop 1).and ht).exists
  exact ⟨K,hK,hk.take (T:=fun r => Air.Holds x r K)⟩

theorem slide (h : Board P σ J O x R K) (hy : |y-x| + r ≤ R) : Board P σ J O y r K :=
  h.map fun _ hu => by simpa only [add_sub_cancel] using hu.slide hy

end Vapor

end Cellar.Wire
end Mol
end Plaquette
