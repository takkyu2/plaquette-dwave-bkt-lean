module

public import Plaquette.IrisArray
public import Plaquette.SignedAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Trace identities for symmetries acting on all copies of an electron pair. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {β : ℝ}

variable {ι P I E : Type} [Fintype ι] [DecidableEq ι]
  [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {v : Copy m → Fin 4 → P}
  {G : Cell P I E} {p : P ≃ P} {x y : Site n}

theorem raw_thermal (H A : Op ι) (β : ℝ) :
    thermal none H β A = (exp ((-β) • H) * A).trace / Z none H β := by
  let s : Signed (Sector ι none) (Fock ι) :=
    ⟨Equiv.subtypeUnivEquiv fun _ => Or.inl rfl,fun _ => 1,fun _ => one_mul _⟩
  have he (B : Op ι) : s.push (block none B) = B := by
    ext i j
    change (1:ℝ) * 1 * B i j = _
    simp
  rw [thermal,← s.traceR,map_mul,s.push_exp,map_smul,he,he]

theorem invariant (h : Fixed p G) (A : Op (Mode n P)) :
    thermal none (H G n) β (induced p n A) = thermal none (H G n) β A := by
  have ht (B : Op (Mode n P)) : (induced p n B).trace = B.trace := Signed.traceR _ _
  have he (B : Op (Mode n P)) : induced p n (exp B) = exp (induced p n B) :=
    Signed.push_exp _ _
  rw [raw_thermal,raw_thermal,← ht (exp ((-β) • H G n) * A),map_mul,he,map_smul,hamiltonian _ _ h]

def EqualDiagonal (G : Cell P I E) (v : Copy m → Fin 4 → P) (β : ℝ) :=
  ∀ n, ∀ x y : Site n, ∀ i j : Copy m,
    corr G none β (v i) (v i) x y = corr G none β (v j) (v j) x y

theorem diagonal_move (h : Fixed p G) {i j : Copy m}
    (he : ∀ (z : Site n), induced p n (pair (v i) z) = pair (v j) z) :
    corr G none β (v i) (v i) x y = corr G none β (v j) (v j) x y := by
  rw [corr,corr,observable,observable,← invariant h,map_mul,tr,he,he]

end Iris
end Plaquette
