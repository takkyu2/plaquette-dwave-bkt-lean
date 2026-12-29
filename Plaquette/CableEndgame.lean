module

public import Plaquette.CableJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Composition with the two electronic observables. The only estimate requested of the raw electronic activities is on the small segments. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads Harmonic Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Part n} {u v : Current n}

open Square
variable {r m q D : ℕ} {β g d U lam γ b₀ : ℝ} {l : Local.Levels}
  {c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)}
  {X Y : ∀ n, Site n} {P T : ℕ → Fin 4 → Square.Orb r m}

def Raw (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q))
    (β a ε K : ℝ) (P T : Fin 4 → Square.Orb r m) (x y : Site n) :=
  ∃ (F H : Errors n) (L : ℝ), Inputs F ∧ Inputs H ∧ Symmetric F ∧ Agrees x y F H ∧
    control a ε (Fin (r+1)) F ∧ control a ε (Fin (r+1)) H ∧
    (∀ j, Source 0 0 j → loops c none β j = L * F univ j) ∧
    (∀ j, Source x y j → pairWeight c none β P T x y j = K*L * H univ j)

theorem raw_pair (ha : Big a) (hab : a ≤ b) (hc : ChainFits b (r+1))
    (h : ∀ᶠ n in atTop, (X n=Y n ∨ 13440000 ≤ R (X n-Y n)) ∧ R (X n-Y n) ≤ D ∧
      Raw c β a (tolerance b (Fin (r+1))) K (P n) (T n) (X n) (Y n)) :
    Odd.BarePair a K D c β P T X Y := by
  have hc' : ChainFits b (Fintype.card (Fin (r+1))) := by simpa using hc
  filter_upwards [h] with n hn
  obtain ⟨hxy,hD,F,H,L,hF,hH,hS,hC,hf,hh,h₁,h₂⟩ := hn
  exact ⟨hxy,hD,coat a F,coat a H,L,coat_fair ha hab hc' hf hh hF hH hS hC,
    draws a F h₁,draws a H h₂⟩

theorem observables (hl : Local.Matches l U d) (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ Odd.threshold r m q b₀ cap) (hβ : 0 < β) (hb : β*g^2 ≤ b₀)
    (ha : Big a) (hab : a ≤ b) (hc : ChainFits b (r+1)) (hK : 0 < K) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    (∀ᶠ n in atTop, (X n=Y n ∨ 13440000 ≤ R (X n-Y n)) ∧ R (X n-Y n) ≤ D ∧
      Raw c β a (tolerance b (Fin (r+1))) K (P n) (T n) (X n) (Y n)) →
    ∀ᶠ n in atTop, amplitude (bare c β) a K * (1+(D:ℝ))^(-Seed.Coat.exponent a) <
      corr c none β (P n) (T n) (X n) (Y n) ∧
      |corr c none β (P n) (T n) (X n) (Y n)| ≤
        (1+(R (Y n-X n):ℝ))^(-eta c β) ∧
      ∀ i, least (bare c β) * (reward a 1 1 0 / 2) < β * stiffness c n none β i := by
  intro c h
  have hp := raw_pair ha hab hc h
  have hs := eventually_all.mpr (fun i => Odd.read_axis hl hlam hγ hg hg' hβ hb ha i hp.loop)
  filter_upwards [Odd.read_pair hl hlam hγ hg hg' hβ.le hb ha hK hp,hs] with n hn hf
  exact ⟨hn.1,hn.2,hf⟩

end Cable
end Plaquette
