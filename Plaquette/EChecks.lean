module

public import Plaquette.EData

/-! Jointly checked Gram matrices, three-particle actions and
electron addition/removal amplitudes for the two E orbitals. -/

@[expose] public section

namespace Plaquette.Local

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def gE : Fin 5 → ℤ := ![12,4,12,4,6]

def fromS (s : Bool) : Fin 3 → Fin 5 → ℤ :=
  if s then ![![0,0,-2,0,1], ![-3,0,0,-3,0], ![0,-3,-1,0,-1]]
  else ![![0,0,2,0,-1], ![3,0,0,3,0], ![0,3,1,0,1]]

def fromB : Fin 3 → Fin 5 → ℤ :=
  ![![-3,0,0,0,0], ![0,-3,-3,0,0], ![0,0,0,-3,0]]

def skip0 : Band :=
  ⟨4, 3, fun i => band57.weight i.succ, fun i => band57.double i.succ,
    fun i j => band57.t i.succ j.succ, fun i j => band57.d i.succ j.succ⟩

theorem skip0_fast : skip0.fast = true := by decide +kernel

theorem e_inter (s a : Bool) : (ef s a).interAll = true := by
  cases s <;> cases a <;> decide +kernel

theorem eS_ok (s a : Bool) : represents false s (kE a) sc (ef s a) (fromS s) = true := by
  cases s <;> cases a <;> decide +kernel

theorem eB_ok (s a : Bool) : represents true (!s) (kE (!a)) bc (ef s a) fromB = true := by
  cases s <;> cases a <;> decide +kernel

def eTest (s a t b : Bool) : Bool :=
  allFin fun i => allFin fun j => decide
    (zdot (eRows s a i) (eRows t b j) = if s = t ∧ a = b ∧ i = j then gE i else 0)

theorem e_test (s a t b : Bool) : eTest s a t b = true := by
  cases s <;> cases a <;> cases t <;> cases b <;> decide +kernel

def darkAt (s a t : Bool) : Bool :=
  allFin fun i => allFin fun j =>
    decide (zdot (transmit false t k0 (sc j)) (eRows s a i) = 0) &&
    decide (zdot (transmit true t kπ (bc j)) (eRows s a i) = 0)

theorem dark_ok (s a t : Bool) : darkAt s a t = true := by
  cases s <;> cases a <;> cases t <;> decide +kernel

end Plaquette.Local
