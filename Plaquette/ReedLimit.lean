module

public import Plaquette.ReedCoat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Two more limits give the determinant bound for the full array of local errors. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
namespace Reed
open Harmonic Coarse.Background Coarse.Choices Coarse.Firth Coarse.Glen Circuit Filter Topology

variable {n j k l d r L N m : ℕ} {X Y : Label n} {o x y : Site n}
    {s h a t z ε δ E : ℝ} {D : Background n} {u v : Winding} {b : Bool}
    {α : Type} {C : Circuit n α} {f g : α → ℝ}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding} {G : Bool → Bool → α → ℝ}

open Coat
variable {F H : Errors n} {U : Bool → Bool → Errors n}


theorem Marked.limit {Y : ℕ → ModelSum n} {Z : ModelSum n}
    (ha : Big a) (hf : Inputs F) (hB : Coat.budget a F)
    (h : ∀ i, ∃ z ∈ Theta.interval a, Marked a E t k N l F z (Y i))
    (ht : ∀ H, Inputs H → Coat.budget a H → ∀ x y w,
      Tendsto (fun i => Y i H x y w) atTop (𝓝 (Z H x y w))) :
    ∃ z ∈ Theta.interval a, Marked a E t k N l F z Z := by
  obtain ⟨z,u,e,hz,he,hk⟩ := pick h
  have h₀ := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((ht F hf hB 0 0 0).comp he)
  refine ⟨z,hz.target,?_,?_⟩
  · intro x y v H hw hxy hh hb hq
    have hr := (hz.pay ha x y v).mul h₀
    have hp := Complex.continuous_ofReal.continuousAt.tendsto.comp ((ht H hh hb x y v).comp he)
    have hu (i : ℕ) := (hk i).1 x y v H hw hxy hh hb hq
    exact ⟨Gap.pass hp hr (fun i => (hu i).1),fun hy => Gap.pass hp hr (fun i => (hu i).2 hy)⟩
  intro X₀ Y₀ w U hq
  refine det.pass (fun i => (hk i).2 X₀ Y₀ w U hq) ?_ h₀
  intro i j
  have hp := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((ht _ (hq.input i j) (hq.ok i j) (X₀ i) (Y₀ j) (w i j)).comp he)
  exact hp.div (hz.pay ha _ _ _) (pay_ne _ _ _ _ _)

theorem exact_mark (hf : Inputs F) (hB : Coat.budget a F) (hs : Coat.Symm F)
    (ha : Stretch a (lengthR d)) (ho : Firth.Order a d t ε N l)
    (hb : Calibrated n d m u (Choices.tiny a) (other a) E) (he : E ≤ ε) :
    ∃ z ∈ Theta.interval a, Marked a E t (levels d m) N l F z (exactSum a) := by
  refine Marked.limit (Y:=partialSum a) ha.big hf hB ?_ (fun _ _ h => h.take ha.big)
  intro D
  refine Marked.limit (Y:=setup a D) ha.big hf hB ?_ (fun _ h _ => h.take ha.big D)
  intro i
  obtain ⟨z,hz,h,h₁⟩ := fixed (localized n D (Theta.breadth i)) (V:=load) ha ho hb he
    (hB.kit_bound ha.big _ _) (hs.acts _ _ _ _) (fun _ _ => rfl)
  refine ⟨z,hz,fun x y v H hw hxy _ hg hh =>
    h x y v _ hw hxy (hg.kit_bound ha.big D i) (hh.agrees _ _ _ _),?_⟩
  intro X₀ Y₀ w U hg
  refine h₁ X₀ Y₀ w (fun r b => Coat.store (U r b) (Coat.inverse a i)) ?_
  exact ⟨hg.distant,hg.short,hg.narrow,(fun a b => (hg.ok a b).kit_bound ha.big D i),
    (fun a b => (hg.same a b).agrees _ _ _ _),(fun a => (hg.rows a).agrees _ _ _),
    fun b => (hg.cols b).agrees _ _ _⟩

end Reed
end Seed
end Plaquette
