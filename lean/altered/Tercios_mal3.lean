import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The marginals `0` and `1/2` do not decide equality. The graph has eight vertices: a cycle
`4 5 7 6` and, for each vertex of it, one more vertex joined to the other three. -/

namespace Tercios
open Finset

def E : List (ℕ × ℕ) := [(0,4),(0,5),(0,6),(1,4),(1,5),(1,7),(2,4),(2,6),(2,7),(3,5),(3,6),(3,7),
  (4,5),(4,6),(5,7),(6,7),(4,7)]
def T : List (ℕ × ℕ × ℕ) := [(0,4,5),(0,4,6),(1,4,5),(1,5,7),(2,4,6),(2,6,7),(3,5,7),(3,6,7)]
/-- three times the marginals -/
def x : List ℕ := [1,1,2,2,1,1,2,2]
/-- three times the point of the relaxation, in the order of `E` -/
def y : List ℕ := [0,0,0,0,0,0,0,1,1,0,1,1,0,1,1,1]
def X (i : ℕ) : ℕ := x.getD i 0
def Y (a b : ℕ) : ℕ := y.getD (E.idxOf (a, b)) 0

/-- edges inside the set coded by `S` -/
def dentro (S : ℕ) : ℕ := (E.filter fun e => S.testBit e.1 && S.testBit e.2).length

/-- `T` is the full list of triangles. -/
theorem lista : ∀ a b c : Fin 8, a < b → b < c →
    ((a.val, b.val, c.val) ∈ T ↔
      (a.val, b.val) ∈ E ∧ (a.val, c.val) ∈ E ∧ (b.val, c.val) ∈ E) := by decide +kernel

/-- The point satisfies all inequalities of the relaxation, scaled by three, and has sum `7/3`. -/
theorem punto : (∀ e ∈ E, X e.1 + X e.2 ≤ Y e.1 e.2 + 3 ∧ Y e.1 e.2 ≤ X e.1 ∧ Y e.1 e.2 ≤ X e.2) ∧
    (∀ t ∈ T, X t.1 + X t.2.1 + X t.2.2 ≤ Y t.1 t.2.1 + Y t.1 t.2.2 + Y t.2.1 t.2.2 + 3 ∧
      Y t.1 t.2.1 + Y t.1 t.2.2 ≤ X t.1 + Y t.2.1 t.2.2 ∧
      Y t.1 t.2.1 + Y t.2.1 t.2.2 ≤ X t.2.1 + Y t.1 t.2.2 ∧
      Y t.1 t.2.2 + Y t.2.1 t.2.2 ≤ X t.2.2 + Y t.1 t.2.1) ∧ y.sum = 7 := by decide +kernel

def bit (S i : ℕ) : ℕ := if S.testBit i then 1 else 0

lemma funcional : ∀ S < 256, bit S 0 + bit S 1 + 2 * bit S 2 + 2 * bit S 3 + 2 * bit S 4
    + 2 * bit S 5 + 3 * bit S 6 + 3 * bit S 7 ≤ dentro S + 6 := by decide +kernel

/-- Every law with these marginals has at least `8/3` expected edges. -/
theorem ley (μ : Fin 256 → ℝ) (h0 : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S = 1)
    (hx : ∀ i : Fin 8, ∑ S : Fin 256, μ S * (bit S i : ℝ) = (X i : ℝ) / 3) :
    8 / 3 ≤ ∑ S : Fin 256, μ S * (dentro S : ℝ) := by
  have k : ∑ S : Fin 256, μ S * ((bit S 0 + bit S 1 + 2 * bit S 2 + 2 * bit S 3 + 2 * bit S 4
      + 2 * bit S 5 + 3 * bit S 6 + 3 * bit S 7 : ℕ) : ℝ)
      ≤ ∑ S : Fin 256, μ S * ((dentro S + 6 : ℕ) : ℝ) :=
    sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast funcional S S.2) (h0 S)
  have e1 : ∑ S : Fin 256, μ S * ((dentro S + 6 : ℕ) : ℝ)
      = ∑ S : Fin 256, μ S * (dentro S : ℝ) + 6 := by
    push_cast; simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul]
  have e2 : ∑ S : Fin 256, μ S * ((bit S 0 + bit S 1 + 2 * bit S 2 + 2 * bit S 3 + 2 * bit S 4
      + 2 * bit S 5 + 3 * bit S 6 + 3 * bit S 7 : ℕ) : ℝ) =
      ∑ S : Fin 256, μ S * (bit S 0 : ℝ) + ∑ S : Fin 256, μ S * (bit S 1 : ℝ)
      + 2 * ∑ S : Fin 256, μ S * (bit S 2 : ℝ) + 2 * ∑ S : Fin 256, μ S * (bit S 3 : ℝ)
      + 2 * ∑ S : Fin 256, μ S * (bit S 4 : ℝ) + 2 * ∑ S : Fin 256, μ S * (bit S 5 : ℝ)
      + 3 * ∑ S : Fin 256, μ S * (bit S 6 : ℝ) + 3 * ∑ S : Fin 256, μ S * (bit S 7 : ℝ) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    push_cast; ring
  have v : ∀ i : Fin 8, (X i : ℝ) / 3 = ![1/3,1/3,2/3,2/3,1/3,1/3,2/3,2/3] i := by
    intro i; fin_cases i <;> norm_num [X, x]
  have a0 : ∑ S : Fin 256, μ S * (bit S 0 : ℝ) = 1 / 3 := (hx 0).trans (v 0)
  have a1 : ∑ S : Fin 256, μ S * (bit S 1 : ℝ) = 1 / 3 := (hx 1).trans (v 1)
  have a2 : ∑ S : Fin 256, μ S * (bit S 2 : ℝ) = 2 / 3 := (hx 2).trans (v 2)
  have a3 : ∑ S : Fin 256, μ S * (bit S 3 : ℝ) = 2 / 3 := (hx 3).trans (v 3)
  have a4 : ∑ S : Fin 256, μ S * (bit S 4 : ℝ) = 1 / 3 := (hx 4).trans (v 4)
  have a5 : ∑ S : Fin 256, μ S * (bit S 5 : ℝ) = 1 / 3 := (hx 5).trans (v 5)
  have a6 : ∑ S : Fin 256, μ S * (bit S 6 : ℝ) = 2 / 3 := (hx 6).trans (v 6)
  have a7 : ∑ S : Fin 256, μ S * (bit S 7 : ℝ) = 2 / 3 := (hx 7).trans (v 7)
  rw [e1, e2] at k
  linarith

/-- edges of the subgraph on `U` that stay inside a side of the cut `S` -/
def malas (U S : ℕ) : ℕ := (E.filter fun e => U.testBit e.1 && U.testBit e.2 &&
  (S.testBit e.1 == S.testBit e.2)).length
def lados (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ) := [(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]
/-- triangles number `i` with `P.testBit i` -/
def elige (P : ℕ) : List (ℕ × ℕ × ℕ) := (T.zipIdx.filter fun q => P.testBit q.2).map (·.1)

set_option linter.style.longLine false
def cortes : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 0, 1, 2, 3, 8, 9, 10, 11, 8, 9, 10, 11, 16, 1, 2, 3, 16, 5, 6, 7, 24, 9, 10, 11, 24, 13, 14, 15, 0, 1, 0, 1, 4, 5, 4, 5, 8, 9, 8, 9, 12, 13, 12, 13, 16, 1, 16, 3, 4, 5, 6, 7, 24, 9, 24, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 16, 3, 16, 5, 6, 7, 24, 25, 24, 11, 24, 13, 14, 15, 0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 32, 2, 3, 36, 36, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 32, 34, 3, 36, 36, 38, 7, 24, 9, 10, 11, 36, 13, 14, 15, 64, 64, 66, 66, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 64, 64, 66, 66, 68, 5, 70, 7, 24, 9, 66, 11, 12, 13, 14, 15, 96, 96, 66, 96, 36, 96, 6, 7, 96, 96, 10, 11, 12, 13, 14, 15, 96, 96, 98, 98, 100, 100, 102, 102, 96, 96, 98, 98, 100, 100, 102, 15]
def empaques : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 1, 0, 1, 4, 1, 0, 1, 4, 1, 0, 1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 16, 2, 16, 2, 0, 2, 0, 2, 16, 2, 16, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 6, 16, 17, 20, 6, 0, 1, 4, 6, 16, 17, 20, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 8, 8, 64, 64, 8, 8, 64, 64, 8, 8, 0, 1, 4, 9, 0, 1, 4, 9, 64, 65, 68, 9, 64, 65, 68, 9, 0, 0, 0, 0, 32, 32, 32, 32, 128, 128, 128, 128, 32, 32, 32, 32, 0, 2, 0, 2, 16, 34, 16, 34, 128, 130, 128, 130, 144, 34, 144, 34, 0, 0, 8, 8, 32, 32, 40, 40, 64, 64, 136, 136, 96, 96, 40, 40, 0, 1, 4, 6, 16, 17, 20, 25, 64, 65, 68, 70, 80, 81, 84, 102]

/-- For every vertex set `U` some cut leaves `k` bad edges and `U` contains `k` triangles that are
pairwise edge-disjoint. So `bip = ν*` on every induced subgraph. -/
theorem condicion : ∀ U < 256, ∃ S P : ℕ,
    ((elige P).flatMap lados).Nodup ∧
    (∀ t ∈ elige P, U.testBit t.1 ∧ U.testBit t.2.1 ∧ U.testBit t.2.2) ∧
    malas U S = (elige P).length := by
  have h : ∀ U < 256, ((elige (empaques.getD U 0)).flatMap lados).Nodup ∧
      (∀ t ∈ elige (empaques.getD U 0), U.testBit t.1 ∧ U.testBit t.2.1 ∧ U.testBit t.2.2) ∧
      malas U (cortes.getD U 0) = (elige (empaques.getD U 0)).length := by decide +kernel
  exact fun U hU => ⟨cortes.getD U 0, empaques.getD U 0, h U hU⟩

end Tercios
#print axioms Tercios.lista
#print axioms Tercios.punto
#print axioms Tercios.ley
#print axioms Tercios.condicion
