module

public import Plaquette.ReadLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Conditional implication for the grand-canonical electronic model, requiring only a bare expansion in a single divergence class for each of the two traces. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Odd
open scoped symmDiff
open Matrix Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}
variable {τ b γ : ℝ}
open Flux Harmonic

open Veil Seed.Coat Coarse.Choices Filter Topology
variable {a K L : ℝ} {F G : Errors n} {x y : Site n} {D : ℕ}
  {c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)} {B : Sq (RealIndex n r m)}

variable {X Y : ∀ n, Site n}
variable {u v : ℕ → Fin 4 → Square.Orb r m}

def BareLoop (a : ℝ) (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (β : ℝ) :=
  ∀ᶠ n in atTop, ∃ (F : Errors n) (L : ℝ), Inputs F ∧ Seed.Coat.budget a F ∧
    Symm F ∧ Draw a L 0 0 F (loops c none β)

def BarePair (a K : ℝ) (D : ℕ) (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q))
    (β : ℝ) (u v : ℕ → Fin 4 → Square.Orb r m) (X Y : ∀ n, Site n) :=
  Close a K D c β X Y (fun n => block none (observable (u n) (v n) (X n) (Y n)))

theorem BarePair.loop (h : BarePair a K D c β u v X Y) : BareLoop a c β := by
  filter_upwards [h] with n hn
  obtain ⟨_,_,F,_,L,hf,h₀,_⟩ := hn
  exact ⟨F,L,hf.1,hf.2.1,hf.2.2.1,h₀⟩

theorem BareLoop.closes (h : BareLoop a c β) : Close a 1 0 c β 0 0 (fun _ => 1) := by
  filter_upwards [h] with n hn
  obtain ⟨F,L,h₁,h₂,h₃,he⟩ := hn
  exact ⟨Or.inl rfl,by simp [R_zero],F,F,L,⟨h₁,h₂,h₃,h₁,h₂,fun _ _ _ _ _ => rfl⟩,he,
    by rw [one_mul];exact he⟩

theorem read_axis (hl : Local.Matches l U d) (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b cap) (hβ : 0 < β) (hb : β*g^2 ≤ b)
    (ha : Big a) (i : Bool) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    BareLoop a c β →
    ∀ᶠ n in atTop, least (bare c β) * (reward a 1 1 0 / 2) <
        β * stiffness c n none β i := by
  intro c h
  refine LiftsAt.axis (c:=c) (k₀:=fun _ => none) (fun n => grand n r m) hβ ha
    (closed_vanish hl hlam hγ hg hg' hβ.le hb cap_pos cap_lt) ?_ i
  exact read_lift hl hlam hγ hg hg' hβ.le hb ha (fun _ => test_id)
    (fun n => unit_source c n β) h.closes

theorem read_pair (hl : Local.Matches l U d) (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b cap) (hβ : 0 ≤ β) (hb : β*g^2 ≤ b)
    (ha : Big a) (hK : 0 < K) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    BarePair a K D c β u v X Y →
    ∀ᶠ n in atTop, amplitude (bare c β) a K * (1+(D:ℝ))^(-Seed.Coat.exponent a) <
      corr c none β (u n) (v n) (X n) (Y n) ∧
      |corr c none β (u n) (v n) (X n) (Y n)| ≤
        (1+(R (Y n-X n):ℝ))^(-eta c β) := by
  intro c h
  refine LiftsAt.pair (c:=c) (k₀:=fun _ => none) (u:=u) (v:=v) (x₀:=X) (y₀:=Y)
    (fun n => grand n r m) hβ hK ha
    (pair_vanish hl hlam hγ hg hg' hβ hb cap_pos cap_lt u v X Y) ?_
  exact read_lift hl hlam hγ hg hg' hβ hb ha
    (fun n => test_pair (u n) (v n) (X n) (Y n))
    (fun n _ he => Height.charged_net (source_pair c none β (grand n r m) _ _ _ _ he)) h


end Odd
end Plaquette
