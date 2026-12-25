import Mt23.Necesaria

/-! # Con marginales distintas la condición no basta
Un ciclo de cuatro vértices con una hoja en cada uno no contiene ningún `D_m`. Con dos vértices universales de
marginales `2/3` y `1/3` la relajación vale a lo más `11/3` y toda ley cuesta al menos `4`. -/

namespace Mt23
open Finset MeasureTheory Rep

/-- Partes `a₁ a₂ z z'` y `b₁ b₂ w w'`. Aristas: el ciclo `a₁b₁a₂b₂` y las hojas `a₁w`, `zb₁`, `a₂w'`, `z'b₂`. -/
def W (a b : Fin 4) : Prop :=
  (a, b) ∈ ([(0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (2, 0), (1, 3), (3, 1)] : List (Fin 4 × Fin 4))

instance (a b : Fin 4) : Decidable (W a b) := by unfold W; infer_instance

theorem W_dos : ∀ a b d0 d1 c0 c1 : Fin 4, W a b → W a c0 → W a c1 → W d0 b → W d1 b → c0 ≠ c1 → c0 ≠ b → c1 ≠ b →
    d0 ≠ d1 → d0 ≠ a → d1 ≠ a → W d0 c0 ∨ W d0 c1 ∨ W d1 c0 ∨ W d1 c1 := by decide +kernel

theorem W_tres : ∀ a b c0 c1 c2 : Fin 4, W a b → W a c0 → W a c1 → W a c2 → c0 ≠ b → c1 ≠ b → c2 ≠ b →
    c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 → False := by decide +kernel

theorem W_sin_D (m : ℕ) (hm : 2 ≤ m) : ¬ TieneD W m := by
  rintro ⟨a, b, d, c, hab, injd, injc, hda, hcb, hac, hdb, hdc⟩
  rcases Nat.lt_or_ge 2 m with h3 | h2
  · refine W_tres a b (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, h3⟩) hab (hac _) (hac _) (hac _) (hcb _) (hcb _) (hcb _)
      ?_ ?_ ?_ <;> · intro e; have := injc e; simp at this
  · have e : m = 2 := by omega
    subst e
    have no : ∀ i j : Fin 2, ¬ W (d j) (c i) := by
      intro i j h
      refine (hdc i j).1 h ?_
      fin_cases i <;> fin_cases j <;> simp
    have := W_dos a b (d 0) (d 1) (c 0) (c 1) hab (hac _) (hac _) (hdb _) (hdb _)
      (fun e => by have := injc e; simp at this) (hcb _) (hcb _) (fun e => by have := injd e; simp at this) (hda _) (hda _)
    rcases this with h | h | h | h
    · exact no _ _ h
    · exact no _ _ h
    · exact no _ _ h
    · exact no _ _ h

/-- `0` o `1`. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- La desigualdad válida, revisada en los 1024 conjuntos de vértices. -/
theorem W_puntual : ∀ (f g : Fin 4 → Bool) (u : Fin 2 → Bool),
    (∑ a, (![2, 3, 1, 2] a : ℤ) * bit (f a)) + (∑ b, (![2, 3, 1, 2] b : ℤ) * bit (g b)) +
      (∑ k, (![5, 3] k : ℤ) * bit (u k)) ≤
    (∑ a, ∑ b, if W a b then bit (f a) * bit (g b) else 0) + (∑ a, ∑ k, bit (f a) * bit (u k)) +
      (∑ b, ∑ k, bit (g b) * bit (u k)) + 8 := by decide +kernel

theorem ind_bit {Ω : Type} (S : Set Ω) (ω : Ω) [Decidable (ω ∈ S)] : ind S ω = ((bit (decide (ω ∈ S)) : ℤ) : ℝ) := by
  by_cases h : ω ∈ S <;> simp [ind, bit, h]

/-- **Contraejemplo con marginales distintas.** -/
theorem W_no_exacta : ¬ Exacta W 2 ![1/3, 2/3, 1/3, 2/3] ![1/3, 2/3, 1/3, 2/3] ![2/3, 1/3] := by
  classical
  intro hex
  let y : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 1/3, 0, 1/3], ![0, 0, 0, 0], ![0, 1/3, 0, 0]]
  let ya : Fin 4 → Fin 2 → ℝ := ![![1/3, 0], ![1/3, 1/3], ![0, 0], ![1/3, 0]]
  have hrel : Relajado W 2 ![1/3, 2/3, 1/3, 2/3] ![1/3, 2/3, 1/3, 2/3] ![2/3, 1/3] y ya ya := by
    refine ⟨fun a b hR => ?_, fun a k => ?_, fun a k => ?_, fun a b k hR => ?_⟩
    · fin_cases a <;> fin_cases b <;> first
        | exact absurd hR (by decide)
        | (simp [y]; try norm_num)
    · fin_cases a <;> fin_cases k <;> (simp [ya]; try norm_num)
    · fin_cases a <;> fin_cases k <;> (simp [ya]; try norm_num)
    · fin_cases a <;> fin_cases b <;> first
        | exact absurd hR (by decide)
        | (fin_cases k <;> (simp [y, ya]; try norm_num))
  have cT : costo W y ya ya = 11 / 3 := by
    simp only [costo, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [W, y, ya]
    norm_num
  obtain ⟨Ω, _, μ, Xa, Xb, Xh, hley, hle⟩ := hex y ya ya hrel
  haveI := hley.prob
  have ev : ∀ {S T : Set Ω}, MeasurableSet S → MeasurableSet T → Rep μ (ind (S ∩ T)) (μ.real (S ∩ T)) :=
    fun hS hT => de_evento (hS.inter hT)
  have izq := ((Rep.sum univ fun a => (de_evento (μ := μ) (hley.ma a)).mul ((![2, 3, 1, 2] a : ℤ) : ℝ)).add
    (Rep.sum univ fun b => (de_evento (μ := μ) (hley.mb b)).mul ((![2, 3, 1, 2] b : ℤ) : ℝ))).add
    (Rep.sum univ fun k => (de_evento (μ := μ) (hley.mh k)).mul ((![5, 3] k : ℤ) : ℝ))
  have der := (((Rep.sum univ fun a => Rep.sum univ fun b => (ev (hley.ma a) (hley.mb b)).ite (P := W a b)).add
    (Rep.sum univ fun a => Rep.sum univ fun k => ev (hley.ma a) (hley.mh k))).add
    (Rep.sum univ fun b => Rep.sum univ fun k => ev (hley.mb b) (hley.mh k))).add (cte (μ := μ) 9)
  have key := izq.mono der (by
    intro ω
    have := W_puntual (fun a => decide (ω ∈ Xa a)) (fun b => decide (ω ∈ Xb b)) (fun k => decide (ω ∈ Xh k))
    have := (Int.cast_le (R := ℝ)).2 this
    simp only [ind_mul]
    simp only [ind_bit]
    push_cast at this ⊢
    exact this)
  rw [cT] at hle
  simp only [costoLey, costo] at hle
  simp only [hley.pa, hley.pb, hley.ph] at key
  have k2 : (∑ a, ((![2, 3, 1, 2] a : ℤ) : ℝ) * (![1/3, 2/3, 1/3, 2/3] a : ℝ)) +
      (∑ a, ((![2, 3, 1, 2] a : ℤ) : ℝ) * (![1/3, 2/3, 1/3, 2/3] a : ℝ)) +
      (∑ a, ((![5, 3] a : ℤ) : ℝ) * (![2/3, 1/3] a : ℝ)) = 13 := by
    simp [Fin.sum_univ_four, Fin.sum_univ_two]; norm_num
  rw [k2] at key
  linarith

/-- La condición de `marginal_comun` no basta cuando dos vértices universales tienen marginales distintas. -/
theorem no_basta : ∃ R : Fin 4 → Fin 4 → Prop, ∃ _ : ∀ a b, Decidable (R a b), (∀ m, 2 ≤ m → ¬ TieneD R m) ∧
    ∃ (xa xb : Fin 4 → ℝ) (h : Fin 2 → ℝ), (∀ a, 0 ≤ xa a ∧ xa a ≤ 1) ∧ (∀ b, 0 ≤ xb b ∧ xb b ≤ 1) ∧
      (∀ k, 0 ≤ h k ∧ h k ≤ 1) ∧ ¬ Exacta R 2 xa xb h := by
  refine ⟨W, inferInstance, W_sin_D, _, _, _, ?_, ?_, ?_, W_no_exacta⟩
  · intro a; fin_cases a <;> (simp; try norm_num)
  · intro a; fin_cases a <;> (simp; try norm_num)
  · intro a; fin_cases a <;> (simp; try norm_num)

end Mt23
