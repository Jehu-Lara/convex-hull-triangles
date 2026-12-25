import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

/-! # Un ciclo inducido corto a partir de un conteo
`N d c` significa que `d` y `c` no son adyacentes. Si entre dos conjuntos finitos hay al menos tantos
pares no adyacentes como vértices, hay un ciclo sin cuerdas; su longitud es a lo más dos veces el
tamaño de cualquiera de los dos conjuntos. -/

namespace Mt23
open Finset

variable {A B : Type*}

/-- `d 0, c 0, d 1, c 1, …, d (m-1), c (m-1)` es un ciclo de `N`, tal vez con cuerdas. -/
structure Ciclo (N : A → B → Prop) (m : ℕ) (d : ℕ → A) (c : ℕ → B) : Prop where
  dos : 2 ≤ m
  injd : ∀ i j, i < j → j < m → d i ≠ d j
  injc : ∀ i j, i < j → j < m → c i ≠ c j
  mismo : ∀ i, i < m → N (d i) (c i)
  sig : ∀ i, i + 1 < m → N (d (i + 1)) (c i)
  cierra : N (d 0) (c (m - 1))

/-- Si todo vértice tiene al menos dos no vecinos del otro lado, hay un ciclo. -/
theorem ciclo_de_grado_dos (N : A → B → Prop) (D : Finset A) (C : Finset B)
    (hne : ∃ d ∈ D, ∃ c ∈ C, N d c)
    (hD : ∀ d ∈ D, ∀ c, ∃ c' ∈ C, c' ≠ c ∧ N d c')
    (hC : ∀ c ∈ C, ∀ d, ∃ d' ∈ D, d' ≠ d ∧ N d' c) :
    ∃ m d c, Ciclo N m d c ∧ (∀ i, d i ∈ D) ∧ ∀ i, c i ∈ C := by
  classical
  let Q := {q : A × B // q.1 ∈ D ∧ q.2 ∈ C ∧ N q.1 q.2}
  have paso : ∀ q : Q, ∃ q' : Q, q'.1.1 ≠ q.1.1 ∧ N q'.1.1 q.1.2 ∧ q'.1.2 ≠ q.1.2 := by
    rintro ⟨⟨d, c⟩, hd, hc, hN⟩
    obtain ⟨d', hd', h1, h2⟩ := hC c hc d
    obtain ⟨c', hc', h3, h4⟩ := hD d' hd' c
    exact ⟨⟨(d', c'), hd', hc', h4⟩, h1, h2, h3⟩
  choose f hf1 hf2 hf3 using paso
  obtain ⟨d0, hd0, c0, hc0, h0⟩ := hne
  let s : ℕ → Q := fun n => Nat.rec ⟨(d0, c0), hd0, hc0, h0⟩ (fun _ q => f q) n
  have hs : ∀ n, s (n + 1) = f (s n) := fun n => rfl
  let d : ℕ → A := fun n => (s n).1.1
  let c : ℕ → B := fun n => (s n).1.2
  have dD : ∀ n, d n ∈ D := fun n => (s n).2.1
  have cC : ∀ n, c n ∈ C := fun n => (s n).2.2.1
  have hm : ∀ n, N (d n) (c n) := fun n => (s n).2.2.2
  have hsig : ∀ n, N (d (n + 1)) (c n) := fun n => by
    show N (s (n + 1)).1.1 (s n).1.2; rw [hs]; exact hf2 _
  have d1 : ∀ n, d (n + 1) ≠ d n := fun n => by
    show (s (n + 1)).1.1 ≠ (s n).1.1; rw [hs]; exact hf1 _
  have c1 : ∀ n, c (n + 1) ≠ c n := fun n => by
    show (s (n + 1)).1.2 ≠ (s n).1.2; rw [hs]; exact hf3 _
  have hex : ∃ k, 0 < k ∧ ∃ i, d i = d (i + k) ∨ c i = c (i + k) := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨d n, dD n⟩ : D))
    have h' : d i = d j := congrArg Subtype.val h
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact ⟨j - i, by omega, i, Or.inl (by rw [h']; congr 1; omega)⟩
    · exact ⟨i - j, by omega, j, Or.inl (by rw [← h']; congr 1; omega)⟩
  let m := Nat.find hex
  have hm0 : 0 < m := (Nat.find_spec hex).1
  have hmin : ∀ k, 0 < k → k < m → ∀ i, d i ≠ d (i + k) ∧ c i ≠ c (i + k) := by
    intro k hk hkm i
    have := Nat.find_min hex hkm
    push_neg at this
    exact this hk i
  obtain ⟨i, hi⟩ : ∃ i, d i = d (i + m) ∨ c i = c (i + m) := (Nat.find_spec hex).2
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by omega
    rw [h1] at hi
    rcases hi with h | h
    · exact d1 i h.symm
    · exact c1 i h.symm
  have ed : ∀ p q, p < q → q - p < m → d p ≠ d q := by
    intro p q hpq hq
    have := (hmin (q - p) (by omega) hq p).1
    rwa [show p + (q - p) = q by omega] at this
  have ec : ∀ p q, p < q → q - p < m → c p ≠ c q := by
    intro p q hpq hq
    have := (hmin (q - p) (by omega) hq p).2
    rwa [show p + (q - p) = q by omega] at this
  rcases hi with hi | hi
  · refine ⟨m, fun k => d (i + k), fun k => c (i + k), ⟨hm2, ?_, ?_, ?_, ?_, ?_⟩, fun _ => dD _, fun _ => cC _⟩
    · intro p q hpq hq; exact ed _ _ (by omega) (by omega)
    · intro p q hpq hq; exact ec _ _ (by omega) (by omega)
    · intro k _; exact hm _
    · intro k _; exact hsig (i + k)
    · show N (d (i + 0)) (c (i + (m - 1)))
      have := hsig (i + (m - 1))
      rw [show i + (m - 1) + 1 = i + m by omega, ← hi] at this
      simpa using this
  · refine ⟨m, fun k => if k = 0 then d (i + m) else d (i + k), fun k => c (i + k),
      ⟨hm2, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun _ => cC _⟩
    · intro p q hpq hq
      have hq0 : q ≠ 0 := by omega
      by_cases hp : p = 0
      · simp only [hp, hq0, if_true, if_false]
        exact (ed (i + q) (i + m) (by omega) (by omega)).symm
      · simp only [hp, hq0, if_false]
        exact ed _ _ (by omega) (by omega)
    · intro p q hpq hq; exact ec _ _ (by omega) (by omega)
    · intro k _
      by_cases hk : k = 0
      · simp only [hk, if_true]
        have := hm (i + m)
        rw [← hi] at this
        simpa using this
      · simp only [hk, if_false]; exact hm _
    · intro k _
      simp only [Nat.succ_ne_zero, if_false]
      exact hsig (i + k)
    · simp only [if_true]
      have := hsig (i + (m - 1))
      rwa [show i + (m - 1) + 1 = i + m by omega] at this
    · intro k
      by_cases hk : k = 0
      · simp only [hk, if_true]; exact dD _
      · simp only [hk, if_false]; exact dD _

/-- Quitar una y otra vez los vértices con a lo más un no vecino. -/
theorem poda (N : A → B → Prop) [∀ d c, Decidable (N d c)] [DecidableEq A] [DecidableEq B] :
    ∀ (n : ℕ) (D : Finset A) (C : Finset B), D.card + C.card = n → 0 < n →
      n ≤ ((D ×ˢ C).filter fun q => N q.1 q.2).card →
      ∃ D' ⊆ D, ∃ C' ⊆ C, (∃ d ∈ D', ∃ c ∈ C', N d c) ∧
        (∀ d ∈ D', ∀ c, ∃ c' ∈ C', c' ≠ c ∧ N d c') ∧ (∀ c ∈ C', ∀ d, ∃ d' ∈ D', d' ≠ d ∧ N d' c) := by
  intro n
  induction n with
  | zero => intro D C _ h; omega
  | succ n ih =>
    intro D C hcard _ hn
    by_cases hD : ∀ d ∈ D, ∀ c, ∃ c' ∈ C, c' ≠ c ∧ N d c'
    · by_cases hC : ∀ c ∈ C, ∀ d, ∃ d' ∈ D, d' ≠ d ∧ N d' c
      · refine ⟨D, subset_rfl, C, subset_rfl, ?_, hD, hC⟩
        have hpos : 0 < ((D ×ˢ C).filter fun q => N q.1 q.2).card := by omega
        obtain ⟨q, hq⟩ := card_pos.1 hpos
        simp only [mem_filter, mem_product] at hq
        exact ⟨q.1, hq.1.1, q.2, hq.1.2, hq.2⟩
      · push_neg at hC
        obtain ⟨c, hc, d, hd⟩ := hC
        have hsub : ((D ×ˢ C).filter fun q => N q.1 q.2) ⊆
            insert (d, c) ((D ×ˢ C.erase c).filter fun q => N q.1 q.2) := by
          rintro ⟨u, v⟩ hq
          simp only [mem_filter, mem_product, mem_insert, Prod.mk.injEq, mem_erase] at hq ⊢
          by_cases hv : v = c
          · subst hv
            by_cases hu : u = d
            · exact Or.inl ⟨hu, rfl⟩
            · exact absurd hq.2 (hd u hq.1.1 hu)
          · exact Or.inr ⟨⟨hq.1.1, hv, hq.1.2⟩, hq.2⟩
        have h1 := (card_le_card hsub).trans (card_insert_le _ _)
        have h2 : (C.erase c).card + 1 = C.card := card_erase_add_one hc
        have hn0 : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h | h
          · have hD0 : D.card = 0 := by omega
            rw [card_eq_zero] at hD0
            subst hD0
            simp at hn
          · exact h
        obtain ⟨D', hD', C', hC', h⟩ := ih D (C.erase c) (by omega) hn0 (by omega)
        exact ⟨D', hD', C', hC'.trans (erase_subset _ _), h⟩
    · push_neg at hD
      obtain ⟨d, hd, c, hc⟩ := hD
      have hsub : ((D ×ˢ C).filter fun q => N q.1 q.2) ⊆
          insert (d, c) ((D.erase d ×ˢ C).filter fun q => N q.1 q.2) := by
        rintro ⟨u, v⟩ hq
        simp only [mem_filter, mem_product, mem_insert, Prod.mk.injEq, mem_erase] at hq ⊢
        by_cases hu : u = d
        · subst hu
          by_cases hv : v = c
          · exact Or.inl ⟨rfl, hv⟩
          · exact absurd hq.2 (hc v hq.1.2 hv)
        · exact Or.inr ⟨⟨⟨hu, hq.1.1⟩, hq.1.2⟩, hq.2⟩
      have h1 := (card_le_card hsub).trans (card_insert_le _ _)
      have h2 : (D.erase d).card + 1 = D.card := card_erase_add_one hd
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · have hC0 : C.card = 0 := by omega
          rw [card_eq_zero] at hC0
          subst hC0
          simp at hn
        · exact h
      obtain ⟨D', hD', C', hC', h⟩ := ih (D.erase d) C (by omega) hn0 (by omega)
      exact ⟨D', hD'.trans (erase_subset _ _), C', hC', h⟩

/-- Un ciclo más corto posible no tiene cuerdas. -/
theorem sin_cuerdas (N : A → B → Prop) (D : Finset A) (C : Finset B)
    (h : ∃ m d c, Ciclo N m d c ∧ (∀ i, d i ∈ D) ∧ ∀ i, c i ∈ C) :
    ∃ m d c, Ciclo N m d c ∧ (∀ i, d i ∈ D) ∧ (∀ i, c i ∈ C) ∧
      ∀ i j, i < m → j < m → N (d j) (c i) → j = i ∨ j = (i + 1) % m := by
  classical
  let m := Nat.find h
  obtain ⟨d, c, hc, hd, hcc⟩ := Nat.find_spec h
  refine ⟨m, d, c, hc, hd, hcc, ?_⟩
  intro i j hi hj hN
  by_contra hno
  push_neg at hno
  obtain ⟨h1, h2⟩ := hno
  rcases lt_or_gt_of_ne h1 with hji | hij
  · -- arco de `d j` a `c i`
    have hlt : i - j + 1 < m := by
      by_contra hge
      have e1 : j = 0 := by omega
      have e2 : i + 1 = m := by omega
      exact h2 (by rw [e2, Nat.mod_self]; exact e1)
    refine Nat.find_min h hlt ⟨fun k => d (j + k), fun k => c (j + k), ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ => hd _, fun _ => hcc _⟩
    · intro p q hpq hq; exact hc.injd _ _ (by omega) (by omega)
    · intro p q hpq hq; exact hc.injc _ _ (by omega) (by omega)
    · intro k hk; exact hc.mismo _ (by omega)
    · intro k hk; exact hc.sig (j + k) (by omega)
    · show N (d (j + 0)) (c (j + (i - j + 1 - 1)))
      rw [show j + (i - j + 1 - 1) = i by omega]; exact hN
  · -- arco de `c i` a `d j`
    have hj2 : i + 2 ≤ j := by
      have : j ≠ i + 1 := by
        intro e; exact h2 (by rw [Nat.mod_eq_of_lt (by omega)]; exact e)
      omega
    refine Nat.find_min h (show j - i < m by omega) ⟨fun k => if k = 0 then d j else d (i + k),
      fun k => c (i + k), ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun _ => hcc _⟩
    · intro p q hpq hq
      have hq0 : q ≠ 0 := by omega
      by_cases hp : p = 0
      · simp only [hp, hq0, if_true, if_false]
        exact (hc.injd (i + q) j (by omega) (by omega)).symm
      · simp only [hp, hq0, if_false]
        exact hc.injd _ _ (by omega) (by omega)
    · intro p q hpq hq; exact hc.injc _ _ (by omega) (by omega)
    · intro k hk
      by_cases hk0 : k = 0
      · simp only [hk0, if_true]; exact hN
      · simp only [hk0, if_false]; exact hc.mismo _ (by omega)
    · intro k hk
      simp only [Nat.succ_ne_zero, if_false]
      exact hc.sig (i + k) (by omega)
    · simp only [if_true]
      have := hc.sig (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega, show j - 1 = i + (j - i - 1) by omega] at this
    · intro k
      by_cases hk : k = 0
      · simp only [hk, if_true]; exact hd _
      · simp only [hk, if_false]; exact hd _

/-- El grafo `D_m` como subgrafo inducido del grafo bipartito `R`: una arista `ab`, vecinos
`c 0, …, c (m-1)` de `a`, vecinos `d 0, …, d (m-1)` de `b`, y `c i` es adyacente a todos los `d j`
menos a `d i` y `d (i+1)` (índices módulo `m`). -/
def TieneD (R : A → B → Prop) (m : ℕ) : Prop :=
  ∃ (a : A) (b : B) (d : Fin m → A) (c : Fin m → B), R a b ∧
    Function.Injective d ∧ Function.Injective c ∧ (∀ j, d j ≠ a) ∧ (∀ i, c i ≠ b) ∧
    (∀ i, R a (c i)) ∧ (∀ j, R (d j) b) ∧
    ∀ i j : Fin m, R (d j) (c i) ↔ ¬ (j = i ∨ j.val = (i.val + 1) % m)

/-- Del conteo al subgrafo `D_m`. -/
theorem tieneD_de_conteo (R : A → B → Prop) [∀ d c, Decidable (R d c)] [DecidableEq A] [DecidableEq B]
    {a : A} {b : B} (hab : R a b) (D : Finset A) (C : Finset B)
    (haD : a ∉ D) (hbC : b ∉ C) (hC : ∀ c ∈ C, R a c) (hD : ∀ d ∈ D, R d b) (hpos : 0 < D.card)
    (hn : D.card + C.card ≤ ((D ×ˢ C).filter fun q => ¬ R q.1 q.2).card) :
    ∃ m, 2 ≤ m ∧ m ≤ D.card ∧ TieneD R m := by
  obtain ⟨D', hD', C', hC', h1, h2, h3⟩ :=
    poda (fun d c => ¬ R d c) (D.card + C.card) D C rfl (by omega) hn
  obtain ⟨m, d, c, hc, hd, hcc, hind⟩ :=
    sin_cuerdas _ D' C' (ciclo_de_grado_dos _ D' C' h1 h2 h3)
  have injd : Function.Injective (fun j : Fin m => d j) := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij (hc.injd _ _ h j.2)
    · exact Fin.ext h
    · exact absurd hij.symm (hc.injd _ _ h i.2)
  have injc : Function.Injective (fun j : Fin m => c j) := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij (hc.injc _ _ h j.2)
    · exact Fin.ext h
    · exact absurd hij.symm (hc.injc _ _ h i.2)
  refine ⟨m, hc.dos, ?_, a, b, fun j => d j, fun i => c i, hab, injd, injc, ?_, ?_, ?_, ?_, ?_⟩
  · have := card_le_card_of_injOn (s := (univ : Finset (Fin m))) (t := D) (fun j : Fin m => d j)
      (fun j _ => hD' (hd j)) injd.injOn
    simpa using this
  · intro j e; exact haD (e ▸ hD' (hd j))
  · intro i e; exact hbC (e ▸ hC' (hcc i))
  · intro i; exact hC _ (hC' (hcc i))
  · intro j; exact hD _ (hD' (hd j))
  · intro i j
    constructor
    · rintro hR (h | h)
      · subst h; exact hc.mismo _ j.2 hR
      · by_cases hi : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hi] at h
          have := hc.sig i.val hi
          rw [← h] at this
          exact this hR
        · have hi' : i.val + 1 = m := by have := i.2; omega
          rw [hi', Nat.mod_self] at h
          have := hc.cierra
          rw [show m - 1 = i.val by omega, ← h] at this
          exact this hR
    · intro hno
      by_contra hR
      rcases hind i.val j.val i.2 j.2 hR with h | h
      · exact hno (Or.inl (Fin.ext h))
      · exact hno (Or.inr h)

end Mt23
