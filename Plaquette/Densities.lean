module

public import Plaquette.Density

/-! Integer certificates for the one-body Gram matrices and for the three
terms in their energy-weighted versions. Superscript A adds an electron,
D removes it. Orbital blocks are listed for equal, nearest, opposite
vertices within a spin. All other entries are zero in the number matrices. -/

@[expose] public section
namespace Plaquette.Local

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def sd0 : ZForm 3 := ![![1,0,0],![0,2,0],![0,0,1]]
def sd1 : ZForm 3 := ![![0,1,0],![1,0,1],![0,1,0]]
def sd2 : ZForm 3 := ![![0,0,1],![0,2,0],![1,0,0]]
def bd0 : ZForm 3 := ![![6,0,0],![0,8,0],![0,0,2]]
def bd1 : ZForm 3 := ![![0,3,0],![3,0,1],![0,1,0]]
def pairing : ZForm 3 := ![![0,2,0],![3,0,1],![0,2,0]]

def pattern : ZForm 8 := ![
  ![0,0,0,0,0,-1,0,1], ![0,0,0,0,-1,0,1,0],
  ![0,0,0,0,0,1,0,-1], ![0,0,0,0,1,0,-1,0],
  ![0,1,0,-1,0,0,0,0], ![1,0,-1,0,0,0,0,0],
  ![0,-1,0,1,0,0,0,0], ![-1,0,1,0,0,0,0,0]]

theorem sD_ok : densities none true true sc sc (stripe sd0 sd1 sd2) = true := by
  decide +kernel
theorem sA_ok : densities none false false sc sc
    (stripe ((3:ℤ) • sd0) (-sd1) (-sd2)) = true := by decide +kernel
theorem bD_ok : densities none true true bc bc (stripe bd0 bd1 0) = true := by
  decide +kernel
theorem bA_ok : densities none false false bc bc (stripe bd0 (-bd1) 0) = true := by
  decide +kernel
theorem m_ok : densities none false true sc bc
    (fun i j => pattern i j • pairing) = true := by decide +kernel

def t0 : ZForm 3 := ![![0,-18,0],![-18,0,-6],![0,-6,0]]
def t1 : ZForm 3 := ![![-3,0,-3],![0,-8,0],![-3,0,1]]
def t2 : ZForm 3 := ![![0,6,0],![6,0,2],![0,2,0]]

def ud0 : ZForm 3 := ![![0,0,0],![0,4,0],![0,0,2]]
def ud1 : ZForm 3 := ![![0,0,0],![0,0,1],![0,1,0]]
def ud2 : ZForm 3 := ![![0,0,0],![0,-2,0],![0,0,0]]
def ua0 : ZForm 3 := ![![6,0,0],![0,12,0],![0,0,4]]
def ua1 : ZForm 3 := ![![0,-3,0],![-3,0,-2],![0,-2,0]]

theorem tD_ok : densities (some unitEdges) true true bc bc (stripe t0 t1 t2) = true := by
  decide +kernel
theorem tA_ok : densities (some unitEdges) false false bc bc (stripe t0 (-t1) t2) = true := by
  decide +kernel
theorem dD_ok : densities (some diagEdges) true true bc bc (stripe 0 bd1 bd0) = true := by
  decide +kernel
theorem dA_ok : densities (some diagEdges) false false bc bc (stripe 0 bd1 (-bd0)) = true := by
  decide +kernel
theorem uD_ok : densities (some doubles) true true bc bc (stripe ud0 ud1 ud2) = true := by
  decide +kernel
theorem uA_ok : densities (some doubles) false false bc bc (stripe ua0 ua1 ud2) = true := by
  decide +kernel

end Plaquette.Local
