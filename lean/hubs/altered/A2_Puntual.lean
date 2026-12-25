import Mt23.Masa

namespace Mt23
open Finset

/-! ### El ciclo de los índices -/

/-- `i ↦ i+1` módulo `m`. -/
def suc {m : ℕ} (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

theorem suc_inj {m : ℕ} : Function.Injective (suc : Fin m → Fin m) := by
  intro i j h
  have h' : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val h
  have hi := i.2
  have hj := j.2
  apply Fin.ext
  rcases Nat.lt_or_ge (i.val + 1) m with h1 | h1 <;> rcases Nat.lt_or_ge (j.val + 1) m with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'; omega
  · rw [Nat.mod_eq_of_lt h1, show j.val + 1 = m by omega, Nat.mod_self] at h'; omega
  · rw [Nat.mod_eq_of_lt h2, show i.val + 1 = m by omega, Nat.mod_self] at h'; omega
  · omega

theorem suc_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : suc i ≠ i := by
  intro h
  have h' : (i.val + 1) % m = i.val := congrArg Fin.val h
  have hi := i.2
  rcases Nat.lt_or_ge (i.val + 1) m with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h'; omega
  · rw [show i.val + 1 = m by omega, Nat.mod_self] at h'; omega

theorem suma_suc {m : ℕ} (f : Fin m → ℝ) : ∑ i, f (suc i) = ∑ i, f i :=
  (Finite.injective_iff_bijective.1 suc_inj).sum_comp f

/-- Suma sobre los pares `(i, j)` con `c i` adyacente a `d j`. -/
theorem suma_pares {m : ℕ} (hm : 2 ≤ m) (F : Fin m → Fin m → ℝ) :
    (∑ i, ∑ j, if ¬ (j = i ∨ j.val = (i.val + 1) % m) then F i j else 0) =
      ∑ i, ∑ j, F i j - ∑ i, F i i - ∑ i, F i (suc i) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 : F i i = ∑ j, if j = i then F i j else 0 := by simp
  have h2 : F i (suc i) = ∑ j, if j = suc i then F i j else 0 := by simp
  rw [h1, h2, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h3 : j.val = (i.val + 1) % m ↔ j = suc i := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp only [h3]
  have hne := suc_ne hm i
  by_cases e1 : j = i
  · subst e1; simp [hne.symm]
  · by_cases e2 : j = suc i
    · subst e2; simp [e1]
    · simp [e1, e2]

/-- La desigualdad válida: en cada conjunto de vértices, con `H` vértices universales presentes. -/
theorem puntual {m : ℕ} (hm : 2 ≤ m) {α β H : ℝ} {γ δ : Fin m → ℝ} (ha : 0 ≤ α ∧ α ≤ 1) (hb : 0 ≤ β ∧ β ≤ 1)
    (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1) (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1) (hH : 0 ≤ H ∧ H ≤ m - 1) :
    m * (α + β) + (m - 1) * (∑ i, γ i + ∑ j, δ j) + (m + 1) * H ≤
      α * β + α * ∑ i, γ i + β * ∑ j, δ j +
        (∑ i, ∑ j, if ¬ (j = i ∨ j.val = (i.val + 1) % m) then δ j * γ i else 0) +
        H * (α + β + (∑ i, γ i + ∑ j, δ j)) + (m ^ 2 - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set E : ℝ := ∑ i, ∑ j, if ¬ (j = i ∨ j.val = (i.val + 1) % m) then δ j * γ i else 0 with hE
  have E0 : 0 ≤ E := sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hδ j).1 (hγ i).1
  have G0 : 0 ≤ ∑ i, γ i := sum_nonneg fun i _ => (hγ i).1
  have D0 : 0 ≤ ∑ i, δ i := sum_nonneg fun i _ => (hδ i).1
  -- sin vértices universales
  have K0 : 0 ≤ ∑ i, ∑ j, if ¬ (j = i ∨ j.val = (i.val + 1) % m) then (1 - δ j) * (1 - γ i) else 0 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by linarith [(hδ j).2]) (by linarith [(hγ i).2])
  have K1 : (∑ i : Fin m, ∑ j : Fin m, if ¬ (j = i ∨ j.val = (i.val + 1) % m) then (1 - δ j) * (1 - γ i) else 0) =
      m * (m - 2) - (m - 2) * (∑ i, γ i + ∑ j, δ j) + E := by
    rw [hE, suma_pares hm, suma_pares hm]
    have e1 : ∑ i : Fin m, ∑ j : Fin m, (1 - δ j) * (1 - γ i) =
        m * m - m * ∑ i, γ i - m * ∑ j, δ j + ∑ i, ∑ j, δ j * γ i := by
      have : ∀ i, ∑ j : Fin m, (1 - δ j) * (1 - γ i) = m - m * γ i - ∑ j, δ j + ∑ j, δ j * γ i := by
        intro i
        have : ∀ j, (1 - δ j) * (1 - γ i) = 1 - γ i - δ j + δ j * γ i := fun j => by ring
        simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have e2 : ∑ i : Fin m, (1 - δ i) * (1 - γ i) = m - ∑ i, γ i - ∑ i, δ i + ∑ i, δ i * γ i := by
      have : ∀ j, (1 - δ j) * (1 - γ j) = 1 - γ j - δ j + δ j * γ j := fun j => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have e3 : ∑ i : Fin m, (1 - δ (suc i)) * (1 - γ i) = m - ∑ i, γ i - ∑ i, δ i + ∑ i, δ (suc i) * γ i := by
      have : ∀ j, (1 - δ (suc j)) * (1 - γ j) = 1 - γ j - δ (suc j) + δ (suc j) * γ j := fun j => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        suma_suc]
    rw [e1, e2, e3]; ring
  have A0 : 0 ≤ (1 - α) * (m - ∑ i, γ i) := mul_nonneg (by linarith [ha.2]) (by
    have : ∑ i, γ i ≤ ∑ _i : Fin m, (1 : ℝ) := sum_le_sum fun i _ => (hγ i).2
    simp at this; linarith)
  have B0 : 0 ≤ (1 - β) * (m - ∑ i, δ i) := mul_nonneg (by linarith [hb.2]) (by
    have : ∑ i, δ i ≤ ∑ _i : Fin m, (1 : ℝ) := sum_le_sum fun i _ => (hδ i).2
    simp at this; linarith)
  generalize ∑ i, γ i = Γ at *
  generalize ∑ i, δ i = Δ at *
  have ab := mul_nonneg ha.1 hb.1
  have q0 : 0 ≤ α * β + α * Γ + β * Δ + E - m * (α + β) - (m - 1) * (Γ + Δ) + m ^ 2 := by
    rw [K1] at K0; nlinarith
  have q1 : 0 ≤ α * β + α * Γ + β * Δ + E - (α + β) + 1 := by
    have := mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hb.2)
    have h1 := mul_nonneg ha.1 G0
    have h2 := mul_nonneg hb.1 D0
    nlinarith
  have hc : 0 ≤ ((m : ℝ) - 1 - H) * (α * β + α * Γ + β * Δ + E - m * (α + β) - (m - 1) * (Γ + Δ) + m ^ 2) +
      H * (α * β + α * Γ + β * Δ + E - (α + β) + 1) :=
    add_nonneg (mul_nonneg (by linarith [hH.2]) q0) (mul_nonneg hH.1 q1)
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have : 0 ≤ ((m : ℝ) - 1) * (α * β + α * Γ + β * Δ + E + H * (α + β + (Γ + Δ)) + m ^ 2 -
      (m * (α + β) + (m - 1) * (Γ + Δ) + (m + 1) * H)) := by
    refine le_of_le_of_eq hc ?_; ring
  have := nonneg_of_mul_nonneg_right this hm1
  linarith

end Mt23
