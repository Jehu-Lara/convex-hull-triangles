import Mt23.Ciclo
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FunProp

/-! # El argumento de mover masa
`p` vértices universales con la misma marginal `1 - t`. Para `z = (s, r)`, `s a` es la probabilidad de
que `a` esté presente y el vértice universal ausente. `Psi` es el costo de la relajación. Si el
grafo no contiene `D_m` con `2 ≤ m ≤ p+1`, algún mínimo de `Psi` no tiene valles. -/

namespace Mt23
open Finset Filter Topology

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Costo de la relajación, ya eliminadas las variables de los pares. -/
noncomputable def Psi (R : A → B → Prop) [∀ a b, Decidable (R a b)] (p : ℕ) (t : ℝ) (xa : A → ℝ) (xb : B → ℝ)
    (z : (A → ℝ) × (B → ℝ)) : ℝ :=
  p * (∑ a, (xa a - z.1 a) + ∑ b, (xb b - z.2 b)) +
    ∑ a, ∑ b, if R a b then max (max 0 (xa a + xb b - 1)) (z.1 a + z.2 b - t) else 0

/-- La caja de McCormick para los pares con un vértice universal. -/
def Caja (t : ℝ) (xa : A → ℝ) (xb : B → ℝ) (z : (A → ℝ) × (B → ℝ)) : Prop :=
  (∀ a, 0 ≤ z.1 a ∧ xa a - 1 + t ≤ z.1 a ∧ z.1 a ≤ xa a ∧ z.1 a ≤ t) ∧
  (∀ b, 0 ≤ z.2 b ∧ xb b - 1 + t ≤ z.2 b ∧ z.2 b ≤ xb b ∧ z.2 b ≤ t)

theorem chico {u v : ℝ} (h : u < v) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), u + τ < v := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with τ hτ
  linarith [hτ.2]

/-- Mínimo lexicográfico en un compacto. -/
theorem lex {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {f g h : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    ∃ z ∈ K, (∀ w ∈ K, f z ≤ f w) ∧ (∀ w ∈ K, f w ≤ f z → g w ≤ g z) ∧
      (∀ w ∈ K, f w ≤ f z → g z ≤ g w → h w ≤ h z) := by
  obtain ⟨z1, hz1, h1⟩ := hK.exists_isMinOn hne hf.continuousOn
  have K1 : IsCompact (K ∩ {w | f w ≤ f z1}) := hK.inter_right (isClosed_le hf continuous_const)
  obtain ⟨z2, hz2, h2⟩ := K1.exists_isMaxOn ⟨z1, hz1, le_refl (f z1)⟩ hg.continuousOn
  have K2 : IsCompact ((K ∩ {w | f w ≤ f z1}) ∩ {w | g z2 ≤ g w}) :=
    K1.inter_right (isClosed_le continuous_const hg)
  obtain ⟨z3, hz3, h3⟩ := K2.exists_isMaxOn ⟨z2, hz2, le_refl (g z2)⟩ hh.continuousOn
  obtain ⟨⟨hz3K, hz3f⟩, hz3g⟩ := hz3
  refine ⟨z3, hz3K, ?_, ?_, ?_⟩
  · intro w hw; exact le_trans hz3f (h1 hw)
  · intro w hw hwf; exact le_trans (h2 ⟨hw, le_trans hwf hz3f⟩) hz3g
  · intro w hw hwf hwg
    exact h3 ⟨⟨hw, le_trans hwf hz3f⟩, le_trans hz3g hwg⟩

/-- Cambio de `Psi` al mover `z`, con una cota para cada arista. -/
theorem mueve (R : A → B → Prop) [∀ a b, Decidable (R a b)] (p : ℕ) (t : ℝ) (xa : A → ℝ) (xb : B → ℝ)
    (s α : A → ℝ) (r β : B → ℝ) (e : A → B → ℝ)
    (he : ∀ a b, R a b → max (max 0 (xa a + xb b - 1)) ((s a + α a) + (r b + β b) - t) ≤
      max (max 0 (xa a + xb b - 1)) (s a + r b - t) + e a b) :
    Psi R p t xa xb (fun a => s a + α a, fun b => r b + β b) ≤
      Psi R p t xa xb (s, r) - p * (∑ a, α a + ∑ b, β b) + ∑ a, ∑ b, if R a b then e a b else 0 := by
  have h1 : (∑ a, ∑ b, if R a b then max (max 0 (xa a + xb b - 1)) ((s a + α a) + (r b + β b) - t) else 0) ≤
      (∑ a, ∑ b, if R a b then max (max 0 (xa a + xb b - 1)) (s a + r b - t) else 0) +
        ∑ a, ∑ b, if R a b then e a b else 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    by_cases hR : R a b
    · simp only [hR, if_true]; exact he a b hR
    · simp only [hR, if_false]; norm_num
  have h2 : ∑ a, (xa a - (s a + α a)) = ∑ a, (xa a - s a) - ∑ a, α a := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
  have h3 : ∑ b, (xb b - (r b + β b)) = ∑ b, (xb b - r b) - ∑ b, β b := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
  simp only [Psi]
  rw [h2, h3]
  have : (p : ℝ) * (∑ a, (xa a - s a) - ∑ a, α a + (∑ b, (xb b - r b) - ∑ b, β b)) =
      p * (∑ a, (xa a - s a) + ∑ b, (xb b - r b)) - p * (∑ a, α a + ∑ b, β b) := by ring
  rw [this]; linarith

/-- Un valle en un mínimo lexicográfico produce un `D_m` inducido con `2 ≤ m ≤ p+1`. -/
theorem valle (R : A → B → Prop) [∀ a b, Decidable (R a b)] (p : ℕ) (t : ℝ) (xa : A → ℝ) (xb : B → ℝ)
    (s : A → ℝ) (r : B → ℝ) (hz : Caja t xa xb (s, r))
    (h2 : ∀ w, Caja t xa xb w → Psi R p t xa xb w ≤ Psi R p t xa xb (s, r) → ∑ a, w.1 a ≤ ∑ a, s a)
    (h3 : ∀ w, Caja t xa xb w → Psi R p t xa xb w ≤ Psi R p t xa xb (s, r) →
      ∑ a, s a ≤ ∑ a, w.1 a → ∑ b, w.2 b ≤ ∑ b, r b)
    {a : A} {b : B} (hab : R a b) (v1 : s a + r b < t) (v2 : s a + r b < xa a + xb b - 1 + t) :
    ∃ m, 2 ≤ m ∧ m ≤ p + 1 ∧ TieneD R m := by
  obtain ⟨hs, hr⟩ := hz
  simp only at hs hr
  -- los vecinos cuya arista está por encima del umbral
  let C : Finset B := univ.filter fun c => R a c ∧ t ≤ s a + r c ∧ xa a + xb c - 1 + t ≤ s a + r c
  let D : Finset A := univ.filter fun d => R d b ∧ t ≤ s d + r b ∧ xa d + xb b - 1 + t ≤ s d + r b
  have mC : ∀ c, c ∈ C ↔ R a c ∧ t ≤ s a + r c ∧ xa a + xb c - 1 + t ≤ s a + r c := fun c => by simp [C]
  have mD : ∀ d, d ∈ D ↔ R d b ∧ t ≤ s d + r b ∧ xa d + xb b - 1 + t ≤ s d + r b := fun c => by simp [D]
  have hbC : b ∉ C := fun h => by have := ((mC b).1 h).2.1; linarith
  have haD : a ∉ D := fun h => by have := ((mD a).1 h).2.1; linarith
  have nC : ∀ c, R a c → c ∉ C → s a + r c < max t (xa a + xb c - 1 + t) := by
    intro c hc hn
    rw [mC] at hn
    by_contra hge
    exact hn ⟨hc, le_trans (le_max_left _ _) (not_lt.1 hge), le_trans (le_max_right _ _) (not_lt.1 hge)⟩
  have nD : ∀ d, R d b → d ∉ D → s d + r b < max t (xa d + xb b - 1 + t) := by
    intro c hc hn
    rw [mD] at hn
    by_contra hge
    exact hn ⟨hc, le_trans (le_max_left _ _) (not_lt.1 hge), le_trans (le_max_right _ _) (not_lt.1 hge)⟩
  -- por debajo del umbral una arista no cambia
  have bajo : ∀ (u v σ τ : ℝ), σ + τ < max t (u + v - 1 + t) →
      max (max 0 (u + v - 1)) (σ + τ - t) ≤ max (max 0 (u + v - 1)) (σ - t) := by
    intro u v σ τ h
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_left _ _))
    rcases lt_max_iff.1 h with h | h
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  -- paso 1: `C` tiene más de `p` elementos
  have pC : p < C.card := by
    by_contra hle
    push_neg at hle
    have ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ s a + τ < xa a ∧ s a + τ < t ∧
        ∀ c, (R a c ∧ c ∉ C) → s a + r c + τ < max t (xa a + xb c - 1 + t) := by
      refine eventually_mem_nhdsWithin.and ((chico ?_).and ((chico ?_).and (eventually_all.2 fun c => ?_)))
      · linarith [(hr b).2.1]
      · linarith [(hr b).1]
      · by_cases h : R a c ∧ c ∉ C
        · filter_upwards [chico (nC c h.1 h.2)] with τ hτ _ using hτ
        · exact Eventually.of_forall fun τ h' => absurd h' h
    obtain ⟨τ, hτ, e1, e2, e3⟩ := ev.exists
    have key := mueve R p t xa xb s (fun a' => if a' = a then τ else 0) r (fun _ => 0)
      (fun a' c => if a' = a ∧ c ∈ C then τ else 0) (by
        intro a' c hR
        by_cases ha : a' = a
        · subst ha
          by_cases hc : c ∈ C
          · simp only [hc, and_self, if_true, add_zero]
            refine max_le (le_trans (le_max_left _ _) (by linarith)) ?_
            have := le_max_right (max 0 (xa a' + xb c - 1)) (s a' + r c - t)
            linarith
          · simp only [hc, and_false, if_true, if_false, add_zero]
            have := bajo (xa a') (xb c) (s a' + r c) τ (e3 c ⟨hR, hc⟩)
            rwa [show s a' + τ + r c - t = s a' + r c + τ - t by ring]
        · simp [ha])
    have q1 : ∑ a', (if a' = a then τ else 0) = τ := by simp
    have q2 : (∑ a', ∑ c, if R a' c then (if a' = a ∧ c ∈ C then τ else 0) else 0) = C.card * τ := by
      rw [sum_eq_single a]
      · rw [← nsmul_eq_mul, ← sum_const, ← sum_subset (subset_univ C)]
        · refine sum_congr rfl fun c hc => ?_
          simp [hc, ((mC c).1 hc).1]
        · intro c _ hc; simp [hc]
      · intro a' _ ha; simp [ha]
      · intro h; exact absurd (mem_univ a) h
    rw [q1, q2] at key
    simp only [sum_const_zero, add_zero] at key
    have hple : (C.card : ℝ) ≤ p := by exact_mod_cast hle
    have hP : (C.card : ℝ) * τ ≤ p * τ := mul_le_mul_of_nonneg_right hple hτ.le
    have hbox : Caja t xa xb (fun a' => s a' + if a' = a then τ else 0, r) := by
      refine ⟨fun a' => ?_, hr⟩
      have := hs a'
      by_cases ha : a' = a
      · subst ha; simp only [if_true]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simpa [ha] using this
    have := h2 _ hbox (by linarith)
    simp only [sum_add_distrib, q1] at this
    linarith
  -- paso 2: `D` también
  have pD : p < D.card := by
    by_contra hle
    push_neg at hle
    have ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ r b + τ < xb b ∧ r b + τ < t ∧
        ∀ d, (R d b ∧ d ∉ D) → s d + r b + τ < max t (xa d + xb b - 1 + t) := by
      refine eventually_mem_nhdsWithin.and ((chico ?_).and ((chico ?_).and (eventually_all.2 fun c => ?_)))
      · linarith [(hs a).2.1]
      · linarith [(hs a).1]
      · by_cases h : R c b ∧ c ∉ D
        · filter_upwards [chico (nD c h.1 h.2)] with τ hτ _ using hτ
        · exact Eventually.of_forall fun τ h' => absurd h' h
    obtain ⟨τ, hτ, e1, e2, e3⟩ := ev.exists
    have key := mueve R p t xa xb s (fun _ => 0) r (fun b' => if b' = b then τ else 0)
      (fun d b' => if b' = b ∧ d ∈ D then τ else 0) (by
        intro d b' hR
        by_cases ha : b' = b
        · subst ha
          by_cases hc : d ∈ D
          · simp only [hc, and_self, if_true, add_zero]
            refine max_le (le_trans (le_max_left _ _) (by linarith)) ?_
            have := le_max_right (max 0 (xa d + xb b' - 1)) (s d + r b' - t)
            linarith
          · simp only [hc, and_false, if_true, if_false, add_zero]
            have := bajo (xa d) (xb b') (s d + r b') τ (e3 d ⟨hR, hc⟩)
            rwa [show s d + (r b' + τ) - t = s d + r b' + τ - t by ring]
        · simp [ha])
    have q1 : ∑ b', (if b' = b then τ else 0) = τ := by simp
    have q2 : (∑ d, ∑ b', if R d b' then (if b' = b ∧ d ∈ D then τ else 0) else 0) = D.card * τ := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_subset (subset_univ D)]
      · refine sum_congr rfl fun d hd => ?_
        rw [sum_eq_single b]
        · simp [hd, ((mD d).1 hd).1]
        · intro b' _ hb; simp [hb]
        · intro h; exact absurd (mem_univ b) h
      · intro d _ hd; simp [hd]
    rw [q1, q2] at key
    simp only [sum_const_zero, add_zero, zero_add] at key
    have hple : (D.card : ℝ) ≤ p := by exact_mod_cast hle
    have hP : (D.card : ℝ) * τ ≤ p * τ := mul_le_mul_of_nonneg_right hple hτ.le
    have hbox : Caja t xa xb (s, fun b' => r b' + if b' = b then τ else 0) := by
      refine ⟨hs, fun b' => ?_⟩
      have := hr b'
      by_cases ha : b' = b
      · subst ha; simp only [if_true]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simpa [ha] using this
    have := h3 _ hbox (by linarith) le_rfl
    simp only [sum_add_distrib, q1] at this
    linarith
  -- paso 3: se mueve `a` contra todo `C`
  obtain ⟨D', hD', hcard⟩ := exists_subset_card_eq (show p + 1 ≤ D.card by omega)
  have cuenta : D'.card + C.card ≤ ((D' ×ˢ C).filter fun q => ¬ R q.1 q.2).card := by
    by_contra hlt
    push_neg at hlt
    have cruz : ∀ d ∈ D, ∀ c ∈ C, max t (xa d + xb c - 1 + t) < s d + r c := by
      intro d hd c hc
      have h1 := ((mD d).1 hd).2
      have h2 := ((mC c).1 hc).2
      exact max_lt (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])
    have ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ s a + τ < xa a ∧ s a + τ < t ∧
        (∀ c, (R a c ∧ c ∉ C) → s a + r c + τ < max t (xa a + xb c - 1 + t)) ∧
        (∀ c, c ∈ C → 0 + τ < r c ∧ xb c - 1 + t + τ < r c) ∧
        (∀ d, ∀ c, (d ∈ D ∧ c ∈ C) → max t (xa d + xb c - 1 + t) + τ < s d + r c) := by
      refine eventually_mem_nhdsWithin.and ((chico ?_).and ((chico ?_).and
        ((eventually_all.2 fun c => ?_).and ((eventually_all.2 fun c => ?_).and
          (eventually_all.2 fun d => eventually_all.2 fun c => ?_)))))
      · linarith [(hr b).2.1]
      · linarith [(hr b).1]
      · by_cases h : R a c ∧ c ∉ C
        · filter_upwards [chico (nC c h.1 h.2)] with τ hτ _ using hτ
        · exact Eventually.of_forall fun τ h' => absurd h' h
      · by_cases h : c ∈ C
        · have h1 := ((mC c).1 h).2
          have u1 : (0 : ℝ) < r c := by linarith [(hr b).1, h1.1]
          have u2 : xb c - 1 + t < r c := by linarith [(hr b).2.1, h1.2]
          filter_upwards [chico u1, chico u2] with τ q1 q2 _ using ⟨q1, q2⟩
        · exact Eventually.of_forall fun τ h' => absurd h' h
      · by_cases h : d ∈ D ∧ c ∈ C
        · filter_upwards [chico (cruz d h.1 c h.2)] with τ hτ _ using hτ
        · exact Eventually.of_forall fun τ h' => absurd h' h
    obtain ⟨τ, hτ, e1, e2, e3, e4, e5⟩ := ev.exists
    have key := mueve R p t xa xb s (fun a' => if a' = a then τ else 0) r (fun c => if c ∈ C then -τ else 0)
      (fun d c => if d ∈ D' ∧ c ∈ C then -τ else 0) (by
        intro d c hR
        by_cases ha : d = a
        · subst ha
          have hd' : d ∉ D' := fun h => haD (hD' h)
          by_cases hc : c ∈ C
          · simp only [hc, hd', false_and, if_true, if_false, add_zero]
            rw [show s d + τ + (r c + -τ) - t = s d + r c - t by ring]
          · simp only [hc, hd', false_and, if_true, if_false, add_zero]
            have := bajo (xa d) (xb c) (s d + r c) τ (e3 c ⟨hR, hc⟩)
            rwa [show s d + τ + r c - t = s d + r c + τ - t by ring]
        · by_cases hc : c ∈ C
          · by_cases hd : d ∈ D'
            · simp only [ha, hc, hd, and_self, if_true, if_false, add_zero]
              have h5 := e5 d c ⟨hD' hd, hc⟩
              have g1 := le_max_left t (xa d + xb c - 1 + t)
              have g2 := le_max_right t (xa d + xb c - 1 + t)
              have g3 := le_max_right (max 0 (xa d + xb c - 1)) (s d + r c - t)
              refine max_le (max_le ?_ ?_) ?_ <;> linarith
            · simp only [ha, hc, hd, false_and, if_true, if_false, add_zero]
              exact max_le_max le_rfl (by linarith)
          · simp [ha, hc])
    have q1 : ∑ a', (if a' = a then τ else 0) = τ := by simp
    have q3 : ∑ c, (if c ∈ C then -τ else 0) = -(C.card * τ) := by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring
    have q2 : (∑ d, ∑ c, if R d c then (if d ∈ D' ∧ c ∈ C then -τ else 0) else 0) =
        -(((D' ×ˢ C).filter fun q => R q.1 q.2).card * τ) := by
      rw [← sum_product', ← sum_filter, ← mul_neg, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter]
      rw [← sum_subset (product_subset_product (subset_univ D') (subset_univ C))]
      · refine sum_congr rfl fun q hq => ?_
        have := mem_product.1 hq
        simp [this.1, this.2]
      · intro q _ hq
        have : ¬ (q.1 ∈ D' ∧ q.2 ∈ C) := fun h => hq (mem_product.2 h)
        simp only [this, if_false, ite_self]
    rw [q1, q3, q2] at key
    have tot : ((D' ×ˢ C).filter fun q => R q.1 q.2).card + ((D' ×ˢ C).filter fun q => ¬ R q.1 q.2).card
        = D'.card * C.card := by
      rw [← card_product]; exact card_filter_add_card_filter_not _
    have cuentaR : (p : ℝ) * C.card ≤ ((D' ×ˢ C).filter fun q => R q.1 q.2).card + p := by
      rw [hcard] at tot hlt
      have : p * C.card ≤ ((D' ×ˢ C).filter fun q => R q.1 q.2).card + p := by
        have e : (p + 1) * C.card = p * C.card + C.card := by ring
        omega
      exact_mod_cast this
    have hP : (p : ℝ) * C.card * τ ≤ (((D' ×ˢ C).filter fun q => R q.1 q.2).card + p) * τ :=
      mul_le_mul_of_nonneg_right cuentaR hτ.le
    have hbox : Caja t xa xb (fun a' => s a' + if a' = a then τ else 0, fun c => r c + if c ∈ C then -τ else 0) := by
      refine ⟨fun a' => ?_, fun c => ?_⟩
      · have := hs a'
        by_cases ha : a' = a
        · subst ha; simp only [if_true]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · simpa [ha] using this
      · have := hr c
        by_cases hc : c ∈ C
        · have h4 := e4 c hc
          simp only [hc, if_true]
          exact ⟨by linarith [h4.1], by linarith [h4.2], by linarith, by linarith⟩
        · simpa [hc] using this
    have := h2 _ hbox (by linarith)
    simp only [sum_add_distrib, q1] at this
    linarith
  obtain ⟨m, hm2, hm, hT⟩ := tieneD_de_conteo R hab D' C (fun h => haD (hD' h)) hbC
    (fun c hc => ((mC c).1 hc).1) (fun d hd => ((mD d).1 (hD' hd)).1) (by omega) cuenta
  exact ⟨m, hm2, by omega, hT⟩

/-- Sin `D_m` hay un mínimo de `Psi` sin valles. -/
theorem minimo_sin_valles (R : A → B → Prop) [∀ a b, Decidable (R a b)] (p : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {xa : A → ℝ} {xb : B → ℝ} (ha : ∀ a, 0 ≤ xa a ∧ xa a ≤ 1) (hb : ∀ b, 0 ≤ xb b ∧ xb b ≤ 1)
    (hno : ¬ ∃ m, 2 ≤ m ∧ m ≤ p + 1 ∧ TieneD R m) :
    ∃ s r, Caja t xa xb (s, r) ∧ (∀ w, Caja t xa xb w → Psi R p t xa xb (s, r) ≤ Psi R p t xa xb w) ∧
      ∀ a b, R a b → t ≤ s a + r b ∨ xa a + xb b - 1 + t ≤ s a + r b := by
  have hK : IsCompact {w : (A → ℝ) × (B → ℝ) | Caja t xa xb w} := by
    have : {w : (A → ℝ) × (B → ℝ) | Caja t xa xb w} =
        (Set.pi Set.univ fun a => Set.Icc (max 0 (xa a - 1 + t)) (min (xa a) t)) ×ˢ
        (Set.pi Set.univ fun b => Set.Icc (max 0 (xb b - 1 + t)) (min (xb b) t)) := by
      ext w
      simp only [Caja, Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
        max_le_iff, le_min_iff, and_assoc]
    rw [this]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hne : {w : (A → ℝ) × (B → ℝ) | Caja t xa xb w}.Nonempty := by
    refine ⟨(fun a => max 0 (xa a - 1 + t), fun b => max 0 (xb b - 1 + t)), fun a => ?_, fun b => ?_⟩
    · exact ⟨le_max_left _ _, le_max_right _ _, max_le (ha a).1 (by linarith), max_le ht0 (by linarith [(ha a).2])⟩
    · exact ⟨le_max_left _ _, le_max_right _ _, max_le (hb b).1 (by linarith), max_le ht0 (by linarith [(hb b).2])⟩
  have cf : Continuous (Psi R p t xa xb) := by
    unfold Psi
    refine Continuous.add (by fun_prop) (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_)
    by_cases h : R a b
    · simp only [h, if_true]; fun_prop
    · simp only [h, if_false]; fun_prop
  obtain ⟨⟨s, r⟩, hz, h1, h2, h3⟩ := lex hK hne cf
    (show Continuous fun w : (A → ℝ) × (B → ℝ) => ∑ a, w.1 a by fun_prop)
    (show Continuous fun w : (A → ℝ) × (B → ℝ) => ∑ b, w.2 b by fun_prop)
  refine ⟨s, r, hz, h1, fun a b hab => ?_⟩
  by_contra hv
  push_neg at hv
  exact hno (valle R p t xa xb s r hz h2 h3 hab hv.1 hv.2)

end Mt23
