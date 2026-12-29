module

public import Plaquette.StemSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reindex the simultaneous marks by an embedding before comparing currents. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

theorem sum_groups {α β : Type} (e : α ↪ β) (S : Finset α) (f : Finset β → ℝ) :
    ∑ T ∈ (S.map e).powerset, f T = ∑ P ∈ S.powerset, f (P.map e) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x S hx ih =>
    have he : e x ∉ S.map e := by
      intro h
      obtain ⟨y,hy,h⟩ := mem_map.mp h
      exact hx ((e.injective h) ▸ hy)
    rw [map_insert,sum_powerset_insert he,sum_powerset_insert hx,ih f,
      ih (fun T => f (insert (e x) T))]
    simp only [map_insert]

theorem reindex {G : Errors d} {S : Part d} {v : Current d}
    (φ : Mark d ↪ Mark n) (he : available D A = (available D S).map φ)
    (h : ∀ P ⊆ available D S, F A (u + shift D (P.map φ)) = G S (v + shift D P)) :
    addPaths D F t A u = addPaths D G t S v := by
  rw [addPaths,he,sum_groups,addPaths]
  exact sum_congr rfl fun P hp => by rw [card_map,h _ (mem_powerset.mp hp)]

def change (π : Bond d ↪ Bond n) (g h : Bond d → Bool) : Mark d ↪ Mark n where
  toFun p := (π p.1,g p.1 ^^ p.2.1,h p.1 ^^ p.2.2)
  inj' := by
    rintro ⟨e,b,s⟩ ⟨f,c,r⟩ he
    simp only [Prod.mk.injEq,π.injective.eq_iff] at he
    obtain ⟨rfl,hb,hs⟩ := he
    have h₁ : b = c := by cases h : g e <;> simp [h] at hb <;> exact hb
    have h₂ : s = r := by cases he : h e <;> simp [he] at hs <;> exact hs
    rw [h₁,h₂]

theorem change_active {S : Part d} {π : Bond d ↪ Bond n} {g h : Bond d → Bool}
    (he : A ⊆ univ.map π)
    (hx : ∀ p, change π g h p ∈ available D A ↔ p ∈ available D S) :
    available D A = (available D S).map (change π g h) := by
  ext p
  constructor
  · intro hp
    obtain ⟨e,_,heq⟩ := mem_map.mp (he (active.mp hp (anchor _ _)))
    let q : Mark d := (e,g e ^^ p.2.1,h e ^^ p.2.2)
    have hq : change π g h q = p := by
      apply Prod.ext heq
      exact Prod.ext (by change (g e ^^ (g e ^^ p.2.1)) = p.2.1;cases g e <;> simp)
        (by change (h e ^^ (h e ^^ p.2.2)) = p.2.2;cases h e <;> simp)
    exact mem_map.mpr ⟨q,(hx q).mp (hq.symm ▸ hp),hq⟩
  intro hp
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  exact (hx q).mpr hq

end Stem
end Plaquette
