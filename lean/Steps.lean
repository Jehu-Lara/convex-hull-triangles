import Init
open Lean Grind
set_option maxHeartbeats 1800000
namespace Reperta
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

-- All scalar statements work over any linearly ordered commutative ring.
-- Nonlinear order facts are proved explicitly using positivity of products.
theorem scale {a b z : R} (h : a ≤ b) (hz : 0 ≤ z) : z*a ≤ z*b := by
  have := OrderedRing.mul_nonneg hz (show 0 ≤ b-a by grind)
  grind

theorem tie (c d c' d' eps : R) (pos : 0 < eps) (spoke : d' = d - eps)
    (change : c' ≤ c + eps) (opt : c + d ≤ c' + d')
    (least : c + d = c' + d' → d ≤ d') : False := by grind

theorem forced (u v x y r h : R) (bx : 0 ≤ x ∧ x ≤ h) (by' : 0 ≤ y ∧ y ≤ h)
    (bu : 0 ≤ u ∧ u ≤ r) (bv : 0 ≤ v ∧ v ≤ r)
    (lo : u = r ∨ x = 0) (lo' : v = r ∨ y = 0) :
    (0 < x+y-h → u+v-r = r) ∧ (u+v-r < 0 → x+y-h = -h) := by grind

-- An alternating binary labeling cannot close on an odd rim.
def walk (f : Nat → Bool) (n : Nat) := ∀ i, i < n → f i ≠ f (i+1)
theorem evenWalk (f : Nat → Bool) (k : Nat) (w : walk f (2*k)) : f (2*k) = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (fun i hi => w i (by omega))
    have a := w (2*k) (by omega)
    have b := w (2*k+1) (by omega)
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    have two : ∀ x y z : Bool, x ≠ y → y ≠ z → z = x := by decide
    exact (two _ _ _ a b).trans h
theorem oddRim (f : Nat → Bool) (k : Nat) (closed : f (2*k+1) = f 0) :
    ∃ i, i < 2*k+1 ∧ f i = f (i+1) := by
  apply Classical.byContradiction
  intro h
  have w : walk f (2*k+1) := by
    intro i hi eq
    exact h ⟨i,hi,eq⟩
  exact w (2*k) (by omega) ((evenWalk f k (fun i hi => w i (by omega))).trans closed.symm)

variable [DecidableLE R]
def hi (a b : R) := if a ≤ b then b else a
-- K=kr, H=kh. F is the sum of the two conditional cycle minima plus D.
def F (S D P Q K H : R) := D + hi P (S-D-K) + hi Q (D-H)
def G (S K H r : R) := 2*S-2*K-r-H
theorem wheelCases (S D P N Q B K H r h : R)
    (absent : P-N = 2*(S-D)-2*K-r) (present : Q-B = 2*D-2*H-h)
    (n : 0 ≤ N) (q : 0 ≤ Q)
    (x : P+N < r → Q = 0) (y : Q+B < h → N = 0)
    (one : r ≤ P+N ∨ h ≤ Q+B) :
    F S D P Q K H = hi (D+P+Q) (hi (S-K) (G S K H r)) := by
  unfold F G hi
  grind (splits := 24)

-- Along the descent N=Q=0. L is D at the lower endpoint of the spoke box.
theorem wheelStop (S D L K H r : R) (first : S-K-r < D) (second : H < D)
    (endpoint : L ≤ S-K-r ∨ L ≤ H) :
    ∃ d : R, L ≤ d ∧ d < D ∧
      F S d (2*(S-d)-2*K-r) 0 K H = hi (S-K) (G S K H r) := by
  refine ⟨hi (S-K-r) H, ?_⟩
  unfold F G hi
  grind (splits := 20)

-- Cap one edge at the smaller endpoint. z is the remaining third edge.
omit [DecidableLE R] in
theorem cap (a b c y z : R) (mc : b+c-1 ≤ y) (nz : 0 ≤ z) :
    a+b+c-1 ≤ a+y+z := by grind

-- A list of nonnegative slacks, each paired with an arbitrary mass.
-- Tightness for the uniform measure forces tightness for all reweightings.
def unif : List (R × R) → R
  | [] => 0
  | (s,_)::xs => s + unif xs
def weighted : List (R × R) → R
  | [] => 0
  | (s,w)::xs => w*s + weighted xs
omit [DecidableLE R] in
theorem transfer (xs : List (R × R)) (nn : ∀ p ∈ xs, 0 ≤ p.1) :
    0 ≤ unif xs ∧ (unif xs = 0 → weighted xs = 0) := by
  induction xs with
  | nil => simp [unif,weighted]; grind
  | cons p xs ih =>
    obtain ⟨s,w⟩ := p
    have h : 0 ≤ s := nn (s,w) (by simp)
    have k := ih (fun p hp => nn p (by simp [hp]))
    simp only [unif, weighted]
    grind

-- Mixture argument for the uniform grid test. a is the amount removed
-- per support member, u and v are sums over the original and replacement list.
omit [DecidableLE R] in
theorem improvement (old a u v : R) (ha : 0 < a) (hv : v < u) :
    old - a*u + a*v < old := by
  have := OrderedRing.mul_pos ha (show 0 < u-v by grind)
  grind

-- Coordinatewise min/max preserves directed difference constraints.
def lo (a b : R) := if a ≤ b then a else b
theorem uncross (a b c d y : R) (h : a-b ≤ y) (k : c-d ≤ y) :
    lo a c - lo b d ≤ y ∧ hi a c - hi b d ≤ y ∧ lo a c + hi a c = a+c := by
  unfold lo hi
  grind
omit [DecidableLE R] in
theorem squares (t u a b : R) (ht : t < u) (h : b < a) :
    (2*b-t)*(2*b-t) + (2*a-u)*(2*a-u) < (2*a-t)*(2*a-t) + (2*b-u)*(2*b-u) := by
  have := OrderedRing.mul_pos (show 0 < u-t by grind) (show 0 < a-b by grind)
  grind

-- The earliest endpoint can receive mass and the later one can donate it.
omit [DecidableLE R] in
theorem room (a b c d l r : R) (low : 0 ≤ a ∧ 0 ≤ b) (up : c ≤ r ∧ d ≤ r)
    (fall : a+b < l) (rise : r < c+d) : a < l ∧ b < l ∧ 0 < c ∧ 0 < d := by grind

-- The secondary objective prohibits a flat-cost transfer as well.
omit [DecidableLE R] in
theorem valley (s s' y y' z z' eps : R) (pos : 0 < eps)
    (saving : s' ≤ s-eps) (extra : y' ≤ y+eps) (gain : z+eps ≤ z')
    (opt : s+y ≤ s'+y') (tie' : s+y = s'+y' → z' ≤ z) : False := by grind

def positiveSum : List R → R
  | [] => 0
  | a::as => hi 0 a + positiveSum as
def maxPrefix : List R → R
  | [] => 0
  | a::as => hi 0 (a + maxPrefix as)
def noRise : List R → Prop
  | [] => True
  | a::as => (a < 0 → ∀ b ∈ as, b ≤ 0) ∧ noRise as
theorem prefixFormula (xs : List R) (good : noRise xs) :
    maxPrefix xs = positiveSum xs ∧ 0 ≤ positiveSum xs ∧
    ((∀ b ∈ xs, b ≤ 0) → positiveSum xs = 0) := by
  induction xs with
  | nil => simp [maxPrefix,positiveSum]; grind
  | cons a xs ih =>
    have h := ih good.2
    have g : a < 0 → ∀ b ∈ xs, b ≤ 0 := good.1
    have k : (∀ b ∈ a::xs, b ≤ 0) → a ≤ 0 ∧ (∀ b ∈ xs, b ≤ 0) := by simp
    simp only [maxPrefix, positiveSum, hi]
    grind

-- Cross-multiplied comparison of the two trigger multipliers.
omit [DecidableLE R] in
theorem boost (a b u v : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (au : a ≤ u) (bv : b ≤ v) (hu : u ≤ 1) (hv : v ≤ 1) :
    (1-u-v)*(1-a)*(1-b) ≤ (1-a-b)*(1-u)*(1-v) := by
  have x := OrderedRing.mul_nonneg (show 0 ≤ u-a by grind)
    (OrderedRing.mul_nonneg hb (show 0 ≤ 1-v by grind))
  have y := OrderedRing.mul_nonneg (show 0 ≤ v-b by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ 1-a by grind))
  grind

#print axioms scale
#print axioms tie
#print axioms forced
#print axioms oddRim
#print axioms wheelCases
#print axioms wheelStop
#print axioms cap
#print axioms transfer
#print axioms improvement
#print axioms uncross
#print axioms squares
#print axioms room
#print axioms valley
#print axioms prefixFormula
#print axioms boost
end Reperta
