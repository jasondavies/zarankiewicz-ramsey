module

public import ZarRamsey.Basic

@[expose] public section

/-! Finite check for the order-six supplement. The bit at 8i+j represents the edge ij for i<j. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace ThirtySix

def idx (i j : ℕ) := 8 * min i j + max i j

def factors : ℕ → List ℕ → List ℕ
  | 0, _ => [0]
  | _+1, [] => [0]
  | n+1, i::l => l.flatMap fun j =>
    (factors n (l.erase j)).map fun m => (2^idx i j) ||| m

def vertices : List ℕ := [0,1,2,3,4,5,6,7]
def fixed : ℕ := 2^1 ||| 2^19 ||| 2^37 ||| 2^55
def allFactors := factors 4 vertices
def through := allFactors.filter fun m => m &&& fixed == 2
def outside := allFactors.filter fun m => m &&& fixed == 0

def compatible (x y : ℕ) : Bool :=
  let d := x &&& y
  d == 0 || d == 2^d.log2

def fits (a b : List ℕ) : Bool :=
  a.all fun x => b.all (compatible x)

def triples : List (List ℕ) :=
  through.flatMap fun x =>
    (through.filter fun y => x ≤ y && (x &&& y == 2)).flatMap fun y =>
      (through.filter fun z => y ≤ z && (x &&& z == 2) && (y &&& z == 2)).map fun z => [x,y,z]

/-- Try the unique factor through vertex 0 and its largest remaining partner, then remove all factors meeting it. -/
def covers : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, pool => (pool.filter (fun m => m.testBit (n+2))).flatMap fun x =>
    (covers n (pool.filter fun y => x &&& y == 0)).map (x :: ·)

def allowed (t : List ℕ) := outside.filter fun x => t.all (compatible x)
def check (t : List ℕ) : Bool :=
  let c := covers 6 (allowed t)
  c.all fun a => c.all fun b => !(fits a b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 40000 in
theorem obstruction : triples.all check = true := by decide +kernel

end ThirtySix
end ZarRamsey
