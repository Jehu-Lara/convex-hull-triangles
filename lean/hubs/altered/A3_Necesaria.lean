import Mt23.Rep
import Mt23.Puntual

/-! # Necesidad
Si `H` contiene `D_m` y `m ≤ p + 1`, se da marginal `1/2` a los vértices de `D_m` y a `m - 1` vértices
universales, y `0` a los demás. La relajación cuesta a lo más `(m²-2)/2` y toda ley al menos `(m²-1)/2`. -/

namespace Mt23
open Finset MeasureTheory Rep

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem suma_parcial {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {u : ι → κ} (hu : Function.Injective u)
    {f : κ → ℝ} (hf : ∀ k, 0 ≤ f k) : ∑ i, f (u i) ≤ ∑ k, f k := by
  rw [← sum_image (s := univ) (g := u) (f := f) hu.injOn]
  exact sum_le_univ_sum_of_nonneg hf

/-- **Necesidad.** -/
theorem no_exacta_de_D (R : A → B → Prop) [∀ a b, Decidable (R a b)] (p : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hmp : m ≤ p + 2) (hD : TieneD R m) :
    ∃ (xa : A → ℝ) (xb : B → ℝ) (h : Fin p → ℝ), (∀ a, 0 ≤ xa a ∧ xa a ≤ 1) ∧ (∀ b, 0 ≤ xb b ∧ xb b ≤ 1) ∧
      (∀ k, 0 ≤ h k ∧ h k ≤ 1) ∧ (∃ τ, ∀ k, h k = 0 ∨ h k = 1 ∨ h k = τ) ∧ ¬ Exacta R p xa xb h := by
  classical
  obtain ⟨a, b, d, c, hab, injd, injc, hda, hcb, hac, hdb, hdc⟩ := hD
  let K : Finset (Fin p) := univ.filter fun k => k.val < m - 1
  have cK : (K.card : ℝ) = m - 1 := by
    have : K.card = m - 1 := by
      have e : K = (univ : Finset (Fin (m - 1))).map (Fin.castLEEmb (by omega)) := by
        ext k
        simp only [K, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        constructor
        · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.2
      rw [e, card_map, card_univ, Fintype.card_fin]
    rw [this, Nat.cast_sub (by omega)]; simp
  let xa : A → ℝ := fun a' => if a' = a ∨ ∃ j, d j = a' then 1 / 2 else 0
  let xb : B → ℝ := fun b' => if b' = b ∨ ∃ i, c i = b' then 1 / 2 else 0
  let h : Fin p → ℝ := fun k => if k ∈ K then 1 / 2 else 0
  have xaa : xa a = 1 / 2 := by simp [xa]
  have xbb : xb b = 1 / 2 := by simp [xb]
  have xad : ∀ j, xa (d j) = 1 / 2 := fun j => if_pos (Or.inr ⟨j, rfl⟩)
  have xbc : ∀ i, xb (c i) = 1 / 2 := fun i => if_pos (Or.inr ⟨i, rfl⟩)
  have hK : ∀ k ∈ K, h k = 1 / 2 := fun k hk => if_pos hk
  have xa2 : ∀ a', xa a' = 0 ∨ xa a' = 1 / 2 := fun a' => by simp only [xa]; split_ifs <;> simp
  have xb2 : ∀ b', xb b' = 0 ∨ xb b' = 1 / 2 := fun a' => by simp only [xb]; split_ifs <;> simp
  have h2 : ∀ k, h k = 0 ∨ h k = 1 / 2 := fun a' => by simp only [h]; split_ifs <;> simp
  refine ⟨xa, xb, h, fun a' => ?_, fun b' => ?_, fun k => ?_, ⟨1 / 2, fun k => ?_⟩, ?_⟩
  · rcases xa2 a' with e | e <;> rw [e] <;> norm_num
  · rcases xb2 b' with e | e <;> rw [e] <;> norm_num
  · rcases h2 k with e | e <;> rw [e] <;> norm_num
  · rcases h2 k with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  intro hex
  let y : A → B → ℝ := fun a' b' => if (∃ j, d j = a') ∧ ∃ i, c i = b' then 1 / 2 else 0
  let ya : A → Fin p → ℝ := fun a' k => if a' = a ∧ k ∈ K then 1 / 2 else 0
  let yb : B → Fin p → ℝ := fun b' k => if b' = b ∧ k ∈ K then 1 / 2 else 0
  have hrel : Relajado R p xa xb h y ya yb := by
    refine ⟨fun a' b' _ => ?_, fun a' k => ?_, fun b' k => ?_, fun a' b' k _ => ?_⟩
    · by_cases e : (∃ j, d j = a') ∧ ∃ i, c i = b'
      · have e1 : xa a' = 1 / 2 := if_pos (Or.inr e.1)
        have e2 : xb b' = 1 / 2 := if_pos (Or.inr e.2)
        simp only [y, e, e1, e2, and_self, if_true]; norm_num
      · simp only [y, e, if_false]
        rcases xa2 a' with e1 | e1 <;> rcases xb2 b' with e2 | e2 <;> rw [e1, e2] <;> norm_num
    · by_cases e : a' = a ∧ k ∈ K
      · simp only [ya, e, and_self, if_true, xaa, hK k e.2]; norm_num
      · simp only [ya, e, if_false]
        rcases xa2 a' with e1 | e1 <;> rcases h2 k with e2 | e2 <;> rw [e1, e2] <;> norm_num
    · by_cases e : b' = b ∧ k ∈ K
      · simp only [yb, e, and_self, if_true, xbb, hK k e.2]; norm_num
      · simp only [yb, e, if_false]
        rcases xb2 b' with e1 | e1 <;> rcases h2 k with e2 | e2 <;> rw [e1, e2] <;> norm_num
    · have n1 : 0 ≤ y a' b' := by simp only [y]; split_ifs <;> norm_num
      have n2 : 0 ≤ ya a' k := by simp only [ya]; split_ifs <;> norm_num
      have n3 : 0 ≤ yb b' k := by simp only [yb]; split_ifs <;> norm_num
      by_cases hk : k ∈ K
      · by_cases e1 : a' = a ∨ ∃ j, d j = a'
        · by_cases e2 : b' = b ∨ ∃ i, c i = b'
          · have g1 : xa a' = 1 / 2 := if_pos e1
            have g2 : xb b' = 1 / 2 := if_pos e2
            rw [g1, g2, hK k hk]
            rcases e1 with e1 | e1
            · have : ya a' k = 1 / 2 := if_pos ⟨e1, hk⟩
              linarith
            · rcases e2 with e2 | e2
              · have : yb b' k = 1 / 2 := if_pos ⟨e2, hk⟩
                linarith
              · have : y a' b' = 1 / 2 := if_pos ⟨e1, e2⟩
                linarith
          · have g2 : xb b' = 0 := if_neg e2
            rcases xa2 a' with e | e <;> rcases h2 k with e' | e' <;> rw [g2, e, e'] <;> linarith
        · have g2 : xa a' = 0 := if_neg e1
          rcases xb2 b' with e | e <;> rcases h2 k with e' | e' <;> rw [g2, e, e'] <;> linarith
      · have g2 : h k = 0 := if_neg hk
        rcases xb2 b' with e | e <;> rcases xa2 a' with e' | e' <;> rw [g2, e, e'] <;> linarith
  -- costo de la relajación
  have cT : costo R y ya yb = ((m : ℝ) ^ 2 - 2) / 2 := by
    have s1 : (∑ a', ∑ b', if R a' b' then y a' b' else 0) = m * (m - 2) / 2 := by
      have e1 : (∑ a', ∑ b', if R a' b' then y a' b' else 0) = ∑ j, ∑ i, if R (d j) (c i) then (1 / 2 : ℝ) else 0 := by
        symm
        refine Fintype.sum_of_injective d injd _ _ (fun a' ha' => ?_) (fun j => ?_)
        · refine sum_eq_zero fun b' _ => ?_
          have : ¬ ((∃ j, d j = a') ∧ ∃ i, c i = b') := fun e => ha' e.1
          simp only [y, this, if_false, ite_self]
        · refine Fintype.sum_of_injective c injc _ _ (fun b' hb' => ?_) (fun i => ?_)
          · have : ¬ ((∃ j', d j' = d j) ∧ ∃ i, c i = b') := fun e => hb' e.2
            simp only [y, this, if_false, ite_self]
          · have : (∃ j', d j' = d j) ∧ ∃ i', c i' = c i := ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
            simp only [y, this, and_self, if_true]
      rw [e1, sum_comm]
      simp only [hdc]
      rw [suma_pares hm (fun _ _ => (1 / 2 : ℝ))]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have s2 : ∑ a', ∑ k, ya a' k = (m - 1) / 2 := by
      rw [sum_eq_single a]
      · simp only [ya, true_and]
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, cK]; ring
      · intro a' _ e; simp [ya, e]
      · intro e; exact absurd (mem_univ a) e
    have s3 : ∑ a', ∑ k, yb a' k = (m - 1) / 2 := by
      rw [sum_eq_single b]
      · simp only [yb, true_and]
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, cK]; ring
      · intro a' _ e; simp [yb, e]
      · intro e; exact absurd (mem_univ b) e
    rw [costo, s1, s2, s3]; ring
  -- toda ley cuesta más
  obtain ⟨Ω, _, μ, Xa, Xb, Xh, hley, hle⟩ := hex y ya yb hrel
  haveI := hley.prob
  have nn : ∀ S : Set Ω, 0 ≤ μ.real S := fun S => measureReal_nonneg
  -- `D_m` con sus vértices numerados
  let u : Option (Fin m) → A := fun o => o.elim a d
  let v : Option (Fin m) → B := fun o => o.elim b c
  have hu : Function.Injective u := by
    rintro (_ | i) (_ | j) e
    · rfl
    · exact absurd e.symm (hda j)
    · exact absurd e (hda i)
    · exact congrArg some (injd e)
  have hv : Function.Injective v := by
    rintro (_ | i) (_ | j) e
    · rfl
    · exact absurd e.symm (hcb j)
    · exact absurd e (hcb i)
    · exact congrArg some (injc e)
  have l1 : μ.real (Xa a ∩ Xb b) + ∑ i, μ.real (Xa a ∩ Xb (c i)) + (∑ j, μ.real (Xb b ∩ Xa (d j)) +
      ∑ i, ∑ j, if ¬ (j = i ∨ j.val = (i.val + 1) % m) then μ.real (Xa (d j) ∩ Xb (c i)) else 0) ≤
      ∑ a', ∑ b', if R a' b' then μ.real (Xa a' ∩ Xb b') else 0 := by
    have nn' : ∀ a' b', 0 ≤ if R a' b' then μ.real (Xa a' ∩ Xb b') else 0 := fun a' b' => by
      split_ifs
      · exact nn _
      · exact le_rfl
    refine le_trans ?_ (suma_parcial hu fun a' => sum_nonneg fun b' _ => nn' a' b')
    refine le_trans ?_ (sum_le_sum fun o _ => suma_parcial hv (nn' (u o)))
    simp only [Fintype.sum_option, u, v, Option.elim, hab, hac, hdb, if_true]
    rw [sum_add_distrib, sum_comm (f := fun j i => if R (d j) (c i) then μ.real (Xa (d j) ∩ Xb (c i)) else 0)]
    simp only [hdc, Set.inter_comm (Xb b)]
    exact le_rfl
  have l2 : ∑ k ∈ K, (μ.real (Xa a ∩ Xh k) + ∑ j, μ.real (Xa (d j) ∩ Xh k)) ≤ ∑ a', ∑ k, μ.real (Xa a' ∩ Xh k) := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun k _ => ?_) (sum_le_univ_sum_of_nonneg fun k => sum_nonneg fun a' _ => nn _)
    have := suma_parcial hu (f := fun a' => μ.real (Xa a' ∩ Xh k)) fun _ => nn _
    simpa only [Fintype.sum_option, u, Option.elim] using this
  have l3 : ∑ k ∈ K, (μ.real (Xb b ∩ Xh k) + ∑ j, μ.real (Xb (c j) ∩ Xh k)) ≤ ∑ a', ∑ k, μ.real (Xb a' ∩ Xh k) := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun k _ => ?_) (sum_le_univ_sum_of_nonneg fun k => sum_nonneg fun a' _ => nn _)
    have := suma_parcial hv (f := fun a' => μ.real (Xb a' ∩ Xh k)) fun _ => nn _
    simpa only [Fintype.sum_option, v, Option.elim] using this
  have ev : ∀ {S T : Set Ω}, MeasurableSet S → MeasurableSet T → Rep μ (ind (S ∩ T)) (μ.real (S ∩ T)) :=
    fun hS hT => de_evento (hS.inter hT)
  have ia := hley.ma
  have ib := hley.mb
  have ih := hley.mh
  have izq := (((de_evento (μ := μ) (ia a)).add (de_evento (ib b))).mul (m : ℝ)).add
    ((((Rep.sum univ fun i => de_evento (μ := μ) (ib (c i))).add
      (Rep.sum univ fun j => de_evento (ia (d j)))).mul ((m : ℝ) - 1)).add
      ((Rep.sum K fun k => de_evento (μ := μ) (ih k)).mul ((m : ℝ) + 1)))
  have der := (((ev (ia a) (ib b)).add (Rep.sum univ fun i => ev (ia a) (ib (c i)))).add
    ((Rep.sum univ fun j => ev (ib b) (ia (d j))).add
      (Rep.sum univ fun i => Rep.sum univ fun j =>
        (ev (ia (d j)) (ib (c i))).ite (P := ¬ (j = i ∨ j.val = (i.val + 1) % m))))).add
    (((Rep.sum K fun k => (ev (ia a) (ih k)).add (Rep.sum univ fun j => ev (ia (d j)) (ih k))).add
      (Rep.sum K fun k => (ev (ib b) (ih k)).add (Rep.sum univ fun i => ev (ib (c i)) (ih k)))).add
      (cte (μ := μ) ((m : ℝ) ^ 2)))
  have key := izq.mono der (by
    intro ω
    have hH : 0 ≤ ∑ k ∈ K, ind (Xh k) ω ∧ ∑ k ∈ K, ind (Xh k) ω ≤ (m : ℝ) - 1 := by
      refine ⟨sum_nonneg fun k _ => (ind_01 _ _).1, ?_⟩
      rw [← cK]
      have : ∑ k ∈ K, ind (Xh k) ω ≤ ∑ _k ∈ K, (1 : ℝ) := sum_le_sum fun k _ => (ind_01 _ _).2
      simpa using this
    have := puntual hm (ind_01 (Xa a) ω) (ind_01 (Xb b) ω) (fun i => ind_01 (Xb (c i)) ω)
      (fun j => ind_01 (Xa (d j)) ω) hH
    have t1 : ∑ k ∈ K, (ind (Xa a ∩ Xh k) ω + ∑ j, ind (Xa (d j) ∩ Xh k) ω) =
        (∑ k ∈ K, ind (Xh k) ω) * (ind (Xa a) ω + ∑ j, ind (Xa (d j)) ω) := by
      rw [sum_mul]; refine sum_congr rfl fun k _ => ?_
      simp only [ind_mul, ← sum_mul]; ring
    have t2 : ∑ k ∈ K, (ind (Xb b ∩ Xh k) ω + ∑ i, ind (Xb (c i) ∩ Xh k) ω) =
        (∑ k ∈ K, ind (Xh k) ω) * (ind (Xb b) ω + ∑ i, ind (Xb (c i)) ω) := by
      rw [sum_mul]; refine sum_congr rfl fun k _ => ?_
      simp only [ind_mul, ← sum_mul]; ring
    simp only [t1, t2]
    simp only [ind_mul, ← mul_sum]
    linarith)
  have fa : ∑ j, μ.real (Xa (d j)) = m / 2 := by
    simp only [hley.pa, xad, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have fb : ∑ j, μ.real (Xb (c j)) = m / 2 := by
    simp only [hley.pb, xbc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have fh : ∑ k ∈ K, μ.real (Xh k) = (m - 1) / 2 := by
    rw [sum_congr rfl fun k hk => (hley.ph k).trans (hK k hk), sum_const, nsmul_eq_mul, cK]; ring
  rw [fa, fb, fh, hley.pa, hley.pb, xaa, xbb] at key
  rw [cT] at hle
  simp only [costoLey, costo] at hle
  nlinarith

/-- **Teorema.** Sean `H` bipartito y `p` vértices universales independientes. La relajación de McCormick con
las desigualdades de triángulo es exacta en todas las marginales en que los vértices universales tienen a
lo más un valor distinto de `0` y `1`, si y solo si `H` no contiene `D_m` inducido con `2 ≤ m ≤ p+1`. -/
theorem marginal_comun (R : A → B → Prop) [∀ a b, Decidable (R a b)] (p : ℕ) :
    (∀ (xa : A → ℝ) (xb : B → ℝ) (h : Fin p → ℝ), (∀ a, 0 ≤ xa a ∧ xa a ≤ 1) → (∀ b, 0 ≤ xb b ∧ xb b ≤ 1) →
      (∀ k, 0 ≤ h k ∧ h k ≤ 1) → (∃ τ, ∀ k, h k = 0 ∨ h k = 1 ∨ h k = τ) → Exacta R p xa xb h) ↔
    ¬ ∃ m, 2 ≤ m ∧ m ≤ p + 1 ∧ TieneD R m := by
  constructor
  · rintro H ⟨m, hm, hmp, hD⟩
    obtain ⟨xa, xb, h, h1, h2, h3, h4, h5⟩ := no_exacta_de_D R p hm hmp hD
    exact h5 (H xa xb h h1 h2 h3 h4)
  · intro hno xa xb h h1 h2 h3 h4
    exact exacta_de_sin_D R p h1 h2 h3 h4 hno

/-- **Un vértice universal** (Teorema 4 del artículo 03): exacta en todas las marginales si y solo si `H` no
contiene el árbol `D = D_2`. -/
theorem un_vertice (R : A → B → Prop) [∀ a b, Decidable (R a b)] :
    (∀ (xa : A → ℝ) (xb : B → ℝ) (h : Fin 1 → ℝ), (∀ a, 0 ≤ xa a ∧ xa a ≤ 1) → (∀ b, 0 ≤ xb b ∧ xb b ≤ 1) →
      (∀ k, 0 ≤ h k ∧ h k ≤ 1) → Exacta R 1 xa xb h) ↔ ¬ TieneD R 2 := by
  have := marginal_comun R 1
  constructor
  · intro H hD
    exact this.1 (fun xa xb h h1 h2 h3 _ => H xa xb h h1 h2 h3) ⟨2, le_rfl, le_rfl, hD⟩
  · intro hno xa xb h h1 h2 h3
    refine this.2 ?_ xa xb h h1 h2 h3 ⟨h 0, fun k => Or.inr (Or.inr (by rw [Subsingleton.elim k 0]))⟩
    rintro ⟨m, h4, h5, h6⟩
    have : m = 2 := by omega
    exact hno (this ▸ h6)

end Mt23
