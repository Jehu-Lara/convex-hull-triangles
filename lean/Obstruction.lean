import Init
open Lean Grind
set_option maxHeartbeats 1800000
namespace Reperta
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

-- Explicit seven-vertex graph. The two centers are a,b. Its triangles
-- are hab, hac, had, hbe, hbf. Each of c,d,e,f is a private leaf in G-h.
structure Point (R : Type) where
  h : R
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
def bit (x : R) := x = 0 ∨ x = 1
def binary (x : Point R) :=
  bit x.h ∧ bit x.a ∧ bit x.b ∧ bit x.c ∧ bit x.d ∧ bit x.e ∧ bit x.f
def cost (x : Point R) : R :=
  x.h*x.a + x.h*x.b + x.a*x.b + x.h*x.c + x.a*x.c + x.h*x.d +
  x.a*x.d + x.h*x.e + x.b*x.e + x.h*x.f + x.b*x.f

theorem cut (x : Point R) (hx : binary x) :
    x.h+x.h+x.h+x.a+x.a+x.b+x.b+x.c+x.d+x.e+x.f ≤ cost x + (1+1+1+1) := by
  simp only [binary, bit] at hx
  rcases hx with ⟨hh,ha,hb,hc,hd,he,hf⟩
  have bounds (z : R) (hz : z = 0 ∨ z = 1) : 0 ≤ z ∧ z ≤ 1 := by grind
  have bc := bounds _ hc
  have bd := bounds _ hd
  have be := bounds _ he
  have bf := bounds _ hf
  clear hc hd he hf
  unfold cost
  rcases hh with h|h <;> rcases ha with a|a <;> rcases hb with b|b <;>
    rw [h,a,b] <;> grind

-- Any normalized finite linear expectation on the binary cube, including
-- distributions of arbitrary real weights. Only monotonicity on binary
-- inputs is needed.
structure Law (R : Type) [CommRing R] [LE R] where
  E : (Point R → R) → R
  unit : E (fun _ => 1) = 1
  add (f g : Point R → R) : E (fun x => f x + g x) = E f + E g
  mono (f g : Point R → R) : (∀ x, binary x → f x ≤ g x) → E f ≤ E g
def half (L : Law R) (u : R) :=
  L.E Point.h = u ∧ L.E Point.a = u ∧ L.E Point.b = u ∧ L.E Point.c = u ∧
  L.E Point.d = u ∧ L.E Point.e = u ∧ L.E Point.f = u
theorem trueLower (L : Law R) (u : R) (eq : u+u = 1) (m : half L u) :
    1 + u ≤ L.E cost := by
  have k := L.mono (fun x => x.h+x.h+x.h+x.a+x.a+x.b+x.b+x.c+x.d+x.e+x.f)
    (fun x => cost x + (1+1+1+1)) cut
  simp only [L.add, L.unit] at k
  unfold half at m
  grind

def halfLaw (u : R) (eq : u+u = 1) : Law R where
  E F := u * F ⟨1,1,1,0,0,0,0⟩ + u * F ⟨0,0,0,1,1,1,1⟩
  unit := by grind
  add := by intros; grind
  mono := by
    intro f g h
    have hu : 0 ≤ u := by grind
    have scale (p : Point R) (hp : binary p) : u*f p ≤ u*g p := by
      have k := h p hp
      have := OrderedRing.mul_nonneg hu (show 0 ≤ g p - f p by grind)
      grind
    have a := scale ⟨1,1,1,0,0,0,0⟩ (by simp [binary,bit])
    have b := scale ⟨0,0,0,1,1,1,1⟩ (by simp [binary,bit])
    grind

theorem attain (u : R) (eq : u+u = 1) :
    half (halfLaw u eq) u ∧ (halfLaw u eq).E cost = 1+u := by
  simp only [half, halfLaw, cost]
  grind

structure Overlap (R : Type) where
  ha : R
  hb : R
  ab : R
  hc : R
  ac : R
  hd : R
  ad : R
  he : R
  be' : R
  hf : R
  bf : R
def total (y : Overlap R) :=
  y.ha+y.hb+y.ab+y.hc+y.ac+y.hd+y.ad+y.he+y.be'+y.hf+y.bf
def box (u y : R) := 0 ≤ y ∧ y ≤ u ∧ u+u-1 ≤ y
def feasible (u : R) (y : Overlap R) :=
  box u y.ha ∧ box u y.hb ∧ box u y.ab ∧ box u y.hc ∧ box u y.ac ∧
  box u y.hd ∧ box u y.ad ∧ box u y.he ∧ box u y.be' ∧ box u y.hf ∧ box u y.bf ∧
  u+u+u-1 ≤ y.ha+y.hb+y.ab ∧ u+u+u-1 ≤ y.ha+y.hc+y.ac ∧
  u+u+u-1 ≤ y.ha+y.hd+y.ad ∧ u+u+u-1 ≤ y.hb+y.he+y.be' ∧ u+u+u-1 ≤ y.hb+y.hf+y.bf

theorem relaxation (u : R) (eq : u+u = 1) :
    (∃ y, feasible u y ∧ total y = 1) ∧ (∀ y, feasible u y → 1 ≤ total y) := by
  constructor
  · refine ⟨⟨u,u,0,0,0,0,0,0,0,0,0⟩, ?_⟩
    simp only [feasible,box,total]
    repeat' apply And.intro
    all_goals grind
  · intro y hy
    simp only [feasible,box] at hy
    unfold total
    grind

theorem obstruction (u : R) (eq : u+u = 1) :
    ∃ y, feasible u y ∧ (∀ L : Law R, half L u → total y < L.E cost) := by
  obtain ⟨y,hy,v⟩ := (relaxation u eq).1
  refine ⟨y,hy,?_⟩
  intro L m
  have := trueLower L u eq m
  grind

-- Vertices 0,...,6 stand for h,a,b,c,d,e,f in that order. Each pair
-- is stored once with its smaller endpoint first.
def verts : List Nat := [0,1,2,3,4,5,6]
def edges : List (Nat × Nat) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(2,5),(0,6),(2,6)]
def color (i : Nat) : Bool := [1,5,6].contains i
def coneTest : Bool :=
  (verts.tail.all fun v => edges.contains (0,v)) &&
  (edges.all fun e => e.1 == 0 || color e.1 != color e.2)
def earlier (v : Nat) : List Nat := verts.filter fun w => edges.contains (w,v)
def attaches (v : Nat) : Bool :=
  match earlier v with
  | [a,b] => edges.contains (a,b)
  | _ => false
def twoTreeTest : Bool :=
  edges.all (fun e => e.1 < e.2 && e.2 < 7) &&
  edges.contains (0,1) && (verts.drop 2).all attaches
def triangles := verts.flatMap fun i => verts.flatMap fun j =>
  (verts.filter fun k => edges.contains (i,j) && edges.contains (i,k) &&
      edges.contains (j,k)).map fun k => (i,j,k)
theorem graphChecks :
    edges.Nodup ∧ coneTest = true ∧ twoTreeTest = true ∧
    triangles = [(0,1,2),(0,1,3),(0,1,4),(0,2,5),(0,2,6)] := by decide +kernel
def coordinate (x : Point R) : Nat → R
  | 0 => x.h
  | 1 => x.a
  | 2 => x.b
  | 3 => x.c
  | 4 => x.d
  | 5 => x.e
  | _ => x.f
def countEdges (x : Point R) : List (Nat × Nat) → R
  | [] => 0
  | (i,j)::es => coordinate x i * coordinate x j + countEdges x es
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem costMatches (x : Point R) : countEdges x edges = cost x := by
  simp only [edges, countEdges, coordinate, cost]
  grind
#print axioms graphChecks
#print axioms costMatches
#print axioms cut
#print axioms trueLower
#print axioms attain
#print axioms relaxation
#print axioms obstruction
end Reperta
