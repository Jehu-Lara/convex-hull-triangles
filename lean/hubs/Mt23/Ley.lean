import Mt23.Masa
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! # Enunciado y suficiencia
`H` es un grafo bipartito con partes `A` y `B` y adyacencia `R`. `G` es `H` unido a `p` vértices
independientes, cada uno adyacente a todo `H`. Las aristas de `G` son los pares `a b` con `R a b`, todos
los `a k` y todos los `b k`; sus triángulos son `a b k` con `R a b`. -/

namespace Mt23
open Finset MeasureTheory

variable {A B : Type*} [Fintype A] [Fintype B]

/-- McCormick y triángulos para `G`, en las marginales `xa`, `xb`, `h`. -/
structure Relajado (R : A → B → Prop) (p : ℕ) (xa : A → ℝ) (xb : B → ℝ) (h : Fin p → ℝ)
    (y : A → B → ℝ) (ya : A → Fin p → ℝ) (yb : B → Fin p → ℝ) : Prop where
  ab : ∀ a b, R a b → 0 ≤ y a b ∧ xa a + xb b - 1 ≤ y a b ∧ y a b ≤ xa a ∧ y a b ≤ xb b
  ah : ∀ a k, 0 ≤ ya a k ∧ xa a + h k - 1 ≤ ya a k ∧ ya a k ≤ xa a ∧ ya a k ≤ h k
  bh : ∀ b k, 0 ≤ yb b k ∧ xb b + h k - 1 ≤ yb b k ∧ yb b k ≤ xb b ∧ yb b k ≤ h k
  tri : ∀ a b k, R a b → xa a + xb b + h k - 1 ≤ y a b + ya a k + yb b k

/-- Suma sobre todas las aristas de `G`. -/
noncomputable def costo (R : A → B → Prop) [∀ a b, Decidable (R a b)] {p : ℕ}
    (y : A → B → ℝ) (ya : A → Fin p → ℝ) (yb : B → Fin p → ℝ) : ℝ :=
  (∑ a, ∑ b, if R a b then y a b else 0) + ∑ a, ∑ k, ya a k + ∑ b, ∑ k, yb b k

/-- Eventos con las probabilidades `xa`, `xb`, `h`: una ley de un vector binario aleatorio. -/
structure EsLey {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ} (xa : A → ℝ) (xb : B → ℝ) (h : Fin p → ℝ)
    (Xa : A → Set Ω) (Xb : B → Set Ω) (Xh : Fin p → Set Ω) : Prop where
  prob : IsProbabilityMeasure μ
  ma : ∀ a, MeasurableSet (Xa a)
  mb : ∀ b, MeasurableSet (Xb b)
  mh : ∀ k, MeasurableSet (Xh k)
  pa : ∀ a, μ.real (Xa a) = xa a
  pb : ∀ b, μ.real (Xb b) = xb b
  ph : ∀ k, μ.real (Xh k) = h k

/-- Número esperado de aristas de `G` con ambos extremos presentes. -/
noncomputable def costoLey (R : A → B → Prop) [∀ a b, Decidable (R a b)] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℕ} (Xa : A → Set Ω) (Xb : B → Set Ω) (Xh : Fin p → Set Ω) : ℝ :=
  costo R (fun a b => μ.real (Xa a ∩ Xb b)) (fun a k => μ.real (Xa a ∩ Xh k)) (fun b k => μ.real (Xb b ∩ Xh k))

/-- La relajación es exacta en `(xa, xb, h)`: a cada punto suyo lo iguala o mejora una ley. -/
def Exacta (R : A → B → Prop) [∀ a b, Decidable (R a b)] (p : ℕ) (xa : A → ℝ) (xb : B → ℝ) (h : Fin p → ℝ) : Prop :=
  ∀ y ya yb, Relajado R p xa xb h y ya yb →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Xa : A → Set Ω) (Xb : B → Set Ω) (Xh : Fin p → Set Ω),
      EsLey μ xa xb h Xa Xb Xh ∧ costoLey R μ Xa Xb Xh ≤ costo R y ya yb

/-- Medida uniforme en `(0,1]`. -/
noncomputable def U : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

theorem U_dos {a b c d : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ 1) :
    U.real (Set.Ioc a b ∪ Set.Ioc c d) = (b - a) + (d - c) := by
  have hdis : Disjoint (Set.Ioc a b) (Set.Ioc c d) := by
    rw [Set.disjoint_left]; intro x hx hy; exact absurd hx.2 (not_le.2 (lt_of_le_of_lt h2 hy.1))
  have e : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → U.real (Set.Ioc u v) = v - u := by
    intro u v hu huv hv
    rw [U, measureReal_restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.2 (Set.Ioc_subset_Ioc hu hv), Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
  rw [measureReal_union hdis measurableSet_Ioc, e a b h0 h1 (by linarith), e c d (by linarith) h3 h4]

theorem U_uno (a b : ℝ) : U.real (Set.Ioc a b) ≤ max 0 (b - a) := by
  rw [U, measureReal_restrict_apply measurableSet_Ioc]
  refine le_trans (measureReal_mono Set.inter_subset_left (by simp)) ?_
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal', max_comm]

variable [DecidableEq A] [DecidableEq B]

/-- **Suficiencia.** -/
theorem exacta_de_sin_D (R : A → B → Prop) [∀ a b, Decidable (R a b)] (p : ℕ) {xa : A → ℝ} {xb : B → ℝ}
    {h : Fin p → ℝ} (ha : ∀ a, 0 ≤ xa a ∧ xa a ≤ 1) (hb : ∀ b, 0 ≤ xb b ∧ xb b ≤ 1)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ 1) (hcom : ∃ τ, ∀ k, h k = 0 ∨ h k = 1 ∨ h k = τ)
    (hno : ¬ ∃ m, 2 ≤ m ∧ m ≤ p + 1 ∧ TieneD R m) : Exacta R p xa xb h := by
  classical
  intro y ya yb hy
  let I : Finset (Fin p) := univ.filter fun k => h k ≠ 0 ∧ h k ≠ 1
  have mI : ∀ k, k ∈ I ↔ h k ≠ 0 ∧ h k ≠ 1 := fun k => by simp [I]
  obtain ⟨t, ht0, ht1, htI, htn⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ k ∈ I, h k = 1 - t) ∧ (I = ∅ → t = 0) := by
    obtain ⟨τ, hτ⟩ := hcom
    rcases I.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · exact ⟨0, le_rfl, zero_le_one, by simp [he], fun _ => rfl⟩
    · have e : ∀ k ∈ I, h k = τ := fun k hk => by
        have := (mI k).1 hk
        rcases hτ k with h1 | h1 | h1
        · exact absurd h1 this.1
        · exact absurd h1 this.2
        · exact h1
      refine ⟨1 - h k0, by linarith [(hh k0).2], by linarith [(hh k0).1], fun k hk => ?_, fun he => ?_⟩
      · rw [e k hk, e k0 hk0]; ring
      · rw [he] at hk0; simp at hk0
  have hIp : I.card ≤ p := by simpa using card_le_univ I
  obtain ⟨s, r, ⟨hs, hr⟩, hmin, hval⟩ := minimo_sin_valles R I.card ht0 ht1 ha hb
    (fun ⟨m, h1, h2, h3⟩ => hno ⟨m, h1, by omega, h3⟩)
  simp only at hs hr
  let S : Fin p → ℝ := fun k => ∑ a, ya a k + ∑ b, yb b k
  let Y : ℝ := ∑ a, ∑ b, if R a b then y a b else 0
  let P : ℝ := ∑ a, (xa a - s a) + ∑ b, (xb b - r b)
  let Z : ℝ := ∑ a, ∑ b, if R a b then max (max 0 (xa a + xb b - 1)) (s a + r b - t) else 0
  have S0 : ∀ k, 0 ≤ S k := fun k => add_nonneg (sum_nonneg fun a _ => (hy.ah a k).1) (sum_nonneg fun b _ => (hy.bh b k).1)
  -- cota inferior del costo de la relajación
  have cota : I.card * P + Z ≤ ∑ k ∈ I, S k + Y := by
    have cada : ∀ k ∈ I, I.card * P + Z ≤ I.card * S k + Y := by
      intro k hk
      have hk1 := htI k hk
      have hbox : Caja t xa xb (fun a => xa a - ya a k, fun b => xb b - yb b k) := by
        refine ⟨fun a => ?_, fun b => ?_⟩
        · have := hy.ah a k; simp only
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have := hy.bh b k; simp only
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      refine le_trans (hmin _ hbox) ?_
      simp only [Psi, sub_sub_cancel]
      refine add_le_add le_rfl (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_)
      by_cases hR : R a b
      · simp only [hR, if_true]
        have h1 := hy.ab a b hR
        have h2 := hy.tri a b k hR
        exact max_le (max_le h1.1 h1.2.1) (by linarith)
      · simp only [hR, if_false]; exact le_rfl
    rcases I.eq_empty_or_nonempty with he | hne
    · have ht := htn he
      simp only [he, card_empty, Nat.cast_zero, zero_mul, zero_add, sum_empty]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases hR : R a b
      · simp only [hR, if_true]
        have h1 := hy.ab a b hR
        exact max_le (max_le h1.1 h1.2.1) (by linarith [(hs a).2.2.2, (hr b).2.2.2])
      · simp only [hR, if_false]; exact le_rfl
    · have hc : (0 : ℝ) < I.card := by exact_mod_cast card_pos.2 hne
      have := sum_le_sum cada
      rw [sum_const, sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul, nsmul_eq_mul, ← mul_add] at this
      exact le_of_mul_le_mul_left this hc
  -- la ley
  let Xa : A → Set ℝ := fun a => Set.Ioc 0 (s a) ∪ Set.Ioc t (t + (xa a - s a))
  let Xb : B → Set ℝ := fun b => Set.Ioc (t - r b) t ∪ Set.Ioc (1 - (xb b - r b)) 1
  let Xh : Fin p → Set ℝ := fun k => if h k = 0 then ∅ else if h k = 1 then Set.univ else Set.Ioc t 1
  have hley : EsLey U xa xb h Xa Xb Xh := by
    refine ⟨inferInstance, fun a => ?_, fun b => ?_, fun k => ?_, fun a => ?_, fun b => ?_, fun k => ?_⟩
    · exact measurableSet_Ioc.union measurableSet_Ioc
    · exact measurableSet_Ioc.union measurableSet_Ioc
    · simp only [Xh]; split_ifs
      · exact MeasurableSet.empty
      · exact MeasurableSet.univ
      · exact measurableSet_Ioc
    · have := hs a
      simp only [Xa]
      rw [U_dos le_rfl (by linarith) (by linarith) (by linarith) (by linarith)]; ring
    · have := hr b
      simp only [Xb]
      rw [U_dos (by linarith) (by linarith) (by linarith) (by linarith) le_rfl]; ring
    · simp only [Xh]
      by_cases h0 : h k = 0
      · simp [h0]
      · by_cases h1 : h k = 1
        · simp [h1]
        · simp only [h0, h1, if_false]
          have := U_dos (a := t) (b := t) (c := t) (d := 1) ht0 le_rfl le_rfl ht1 le_rfl
          rw [Set.Ioc_self, Set.empty_union] at this
          rw [this, htI k ((mI k).2 ⟨h0, h1⟩)]; ring
  refine ⟨ℝ, inferInstance, U, Xa, Xb, Xh, hley, ?_⟩
  have pares : (∑ a, ∑ b, if R a b then U.real (Xa a ∩ Xb b) else 0) ≤ Z := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases hR : R a b
    · simp only [hR, if_true]
      have h1 := hs a
      have h2 := hr b
      have sub : Xa a ∩ Xb b ⊆ Set.Ioc (t - r b) (s a) ∪ Set.Ioc (1 - (xb b - r b)) (t + (xa a - s a)) := by
        rintro x ⟨hx | hx, hx' | hx'⟩
        · exact Or.inl ⟨hx'.1, hx.2⟩
        · exact absurd hx'.1 (not_lt.2 (by linarith [hx.2]))
        · exact absurd hx.1 (not_lt.2 hx'.2)
        · exact Or.inr ⟨hx'.1, hx.2⟩
      refine le_trans (measureReal_mono sub) (le_trans (measureReal_union_le _ _) ?_)
      refine le_trans (add_le_add (U_uno _ _) (U_uno _ _)) ?_
      have m1 := le_max_left (max 0 (xa a + xb b - 1)) (s a + r b - t)
      have m2 := le_max_right (max 0 (xa a + xb b - 1)) (s a + r b - t)
      have m3 := le_max_left 0 (xa a + xb b - 1)
      have m4 := le_max_right 0 (xa a + xb b - 1)
      rcases hval a b hR with hv | hv
      · rw [max_eq_right (show (0 : ℝ) ≤ s a - (t - r b) by linarith)]
        rcases le_total (t + (xa a - s a) - (1 - (xb b - r b))) 0 with h3 | h3
        · rw [max_eq_left h3]; linarith
        · rw [max_eq_right h3]; linarith
      · rw [max_eq_left (show t + (xa a - s a) - (1 - (xb b - r b)) ≤ 0 by linarith)]
        rcases le_total (s a - (t - r b)) 0 with h3 | h3
        · rw [max_eq_left h3]; linarith
        · rw [max_eq_right h3]; linarith
    · simp only [hR, if_false]; exact le_rfl
  have cadaA : ∀ a k, k ∈ I → U.real (Xa a ∩ Xh k) ≤ xa a - s a := by
    intro a k hk
    have h0 := (mI k).1 hk
    have h1 := hs a
    have sub : Xa a ∩ Xh k ⊆ Set.Ioc t (t + (xa a - s a)) := by
      rintro x ⟨hx, hx'⟩
      simp only [Xh, h0.1, h0.2, if_false] at hx'
      rcases hx with hx | hx
      · exact absurd hx'.1 (not_lt.2 (by linarith [hx.2]))
      · exact hx
    refine le_trans (measureReal_mono sub) (le_trans (U_uno _ _) ?_)
    exact max_le (by linarith) (by linarith)
  have cadaB : ∀ b k, k ∈ I → U.real (Xb b ∩ Xh k) ≤ xb b - r b := by
    intro b k hk
    have h0 := (mI k).1 hk
    have h1 := hr b
    have sub : Xb b ∩ Xh k ⊆ Set.Ioc (1 - (xb b - r b)) 1 := by
      rintro x ⟨hx, hx'⟩
      simp only [Xh, h0.1, h0.2, if_false] at hx'
      rcases hx with hx | hx
      · exact absurd hx'.1 (not_lt.2 hx.2)
      · exact hx
    refine le_trans (measureReal_mono sub) (le_trans (U_uno _ _) ?_)
    exact max_le (by linarith) (by linarith)
  have fueraA : ∀ a k, k ∉ I → U.real (Xa a ∩ Xh k) ≤ ya a k := by
    intro a k hk
    have h1 := hy.ah a k
    by_cases h0 : h k = 0
    · simp only [Xh, h0, if_true, Set.inter_empty, measureReal_empty]; exact h1.1
    · have h2 : h k = 1 := by by_contra h2; exact hk ((mI k).2 ⟨h0, h2⟩)
      refine le_trans (measureReal_mono Set.inter_subset_left) ?_
      rw [hley.pa a]; linarith
  have fueraB : ∀ b k, k ∉ I → U.real (Xb b ∩ Xh k) ≤ yb b k := by
    intro b k hk
    have h1 := hy.bh b k
    by_cases h0 : h k = 0
    · simp only [Xh, h0, if_true, Set.inter_empty, measureReal_empty]; exact h1.1
    · have h2 : h k = 1 := by by_contra h2; exact hk ((mI k).2 ⟨h0, h2⟩)
      refine le_trans (measureReal_mono Set.inter_subset_left) ?_
      rw [hley.pb b]; linarith
  have hubs : ∑ k, (∑ a, U.real (Xa a ∩ Xh k) + ∑ b, U.real (Xb b ∩ Xh k)) ≤ I.card * P + ∑ k ∈ univ \ I, S k := by
    rw [← sum_sdiff (subset_univ I), add_comm]
    refine add_le_add ?_ (sum_le_sum fun k hk => ?_)
    · rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun k hk => add_le_add (sum_le_sum fun a _ => cadaA a k hk) (sum_le_sum fun b _ => cadaB b k hk)
    · have hk' : k ∉ I := (mem_sdiff.1 hk).2
      exact add_le_add (sum_le_sum fun a _ => fueraA a k hk') (sum_le_sum fun b _ => fueraB b k hk')
  have tot : ∑ k, S k = ∑ k ∈ univ \ I, S k + ∑ k ∈ I, S k := (sum_sdiff (subset_univ I)).symm
  have e1 : costo R y ya yb = Y + ∑ k, S k := by
    simp only [costo, S, Y, sum_add_distrib]
    rw [sum_comm (f := fun a k => ya a k), sum_comm (f := fun b k => yb b k)]; ring
  have e2 : costoLey R U Xa Xb Xh = (∑ a, ∑ b, if R a b then U.real (Xa a ∩ Xb b) else 0) +
      ∑ k, (∑ a, U.real (Xa a ∩ Xh k) + ∑ b, U.real (Xb b ∩ Xh k)) := by
    simp only [costoLey, costo, sum_add_distrib]
    rw [sum_comm (f := fun a k => U.real (Xa a ∩ Xh k)), sum_comm (f := fun b k => U.real (Xb b ∩ Xh k))]; ring
  rw [e1, e2, tot]
  linarith

end Mt23
