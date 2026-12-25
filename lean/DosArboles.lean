/-
Reperta Mathematics 03. Problem 5 of Harris and Kalinowski: exact condition for 2-trees.
An `Arbol` is the list of triangles hanging on one edge ij. `tri A B S` is a triangle with a new
vertex k; A hangs on ik, B hangs on kj, and S is the rest of the list on ij.
Every 2-tree with a triangle is `tri A B nada` when it is rooted at an edge that lies in one triangle.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace DosArboles

inductive Arbol | nada | tri (A B S : Arbol)
open Arbol

/-- One entry of type `α` for each new vertex. -/
def Conf (α : Type) : Arbol → Type
  | nada => Unit
  | tri A B S => α × Conf α A × Conf α B × Conf α S

instance fin : (t : Arbol) → Fintype (Conf Bool t)
  | nada => inferInstanceAs (Fintype Unit)
  | tri A B S => by
      have := fin A; have := fin B; have := fin S
      exact inferInstanceAs (Fintype (Bool × Conf Bool A × Conf Bool B × Conf Bool S))

def ind (b : Bool) : ℝ := if b then 1 else 0
@[simp] lemma ind_t : ind true = 1 := rfl
@[simp] lemma ind_f : ind false = 0 := by simp [ind]

/-- Number of edges inside the chosen set, without the root edge. -/
def costo : (t : Arbol) → Bool → Bool → Conf Bool t → ℝ
  | nada, _, _, _ => 0
  | tri A B S, i, j, (k, a, b, s) =>
      (ind (i && k) + ind (k && j)) + costo A i k a + costo B k j b + costo S i j s

/-- Linear function of the indicators of the new vertices. -/
def par : (t : Arbol) → Conf ℝ t → Conf Bool t → ℝ
  | nada, _, _ => 0
  | tri A B S, (βk, βa, βb, βs), (k, a, b, s) => βk * ind k + par A βa a + par B βb b + par S βs s

def parR : (t : Arbol) → Conf ℝ t → Conf ℝ t → ℝ
  | nada, _, _ => 0
  | tri A B S, (βk, βa, βb, βs), (k, a, b, s) => βk * k + parR A βa a + parR B βb b + parR S βs s

/-- Edge values: y_ik and y_kj for each triangle. -/
def Ady : Arbol → Type
  | nada => Unit
  | tri A B S => ℝ × ℝ × Ady A × Ady B × Ady S

/-- McCormick inequalities for one edge. -/
def Mc (a b y : ℝ) : Prop := 0 ≤ y ∧ a + b - 1 ≤ y ∧ y ≤ a ∧ y ≤ b

/-- McCormick and the triangle inequality, for everything that hangs on ij. -/
def RelT : (t : Arbol) → ℝ → ℝ → ℝ → Conf ℝ t → Ady t → Prop
  | nada, _, _, _, _, _ => True
  | tri A B S, xi, xj, q, (k, xa, xb, xs), (u, v, ya, yb, ys) =>
      Mc xi k u ∧ Mc k xj v ∧ xi + xj + k - 1 ≤ q + u + v ∧
      RelT A xi k u xa ya ∧ RelT B k xj v xb yb ∧ RelT S xi xj q xs ys

def tot : (t : Arbol) → Ady t → ℝ
  | nada, _ => 0
  | tri A B S, (u, v, ya, yb, ys) => (u + v) + tot A ya + tot B yb + tot S ys

def Todos (P : ℝ → Prop) : (t : Arbol) → Conf ℝ t → Prop
  | nada, _ => True
  | tri A B S, (k, a, b, s) => P k ∧ Todos P A a ∧ Todos P B b ∧ Todos P S s

/-! ### The combinatorial condition -/

def tam : Arbol → ℕ
  | nada => 0
  | tri _ _ S => tam S + 1

mutual
def Pest : Arbol → Prop
  | nada => False
  | tri A B S => (Fuera A ∧ Fuera B) ∨ Pest S
def Fuera : Arbol → Prop
  | nada => False
  | tri A B S => (2 ≤ tam A ∨ Pest A) ∨ (2 ≤ tam B ∨ Pest B) ∨ Fuera S
end

/-- The edge is forced in: two triangles, or one triangle whose other two edges are forced out. -/
def En (t : Arbol) : Prop := 2 ≤ tam t ∨ Pest t

/-- No obstruction, seen from a triangle that also contains the root edge. -/
def Libre : Arbol → Prop
  | nada => True
  | tri A B S => ¬ (En A ∧ En B) ∧ Libre A ∧ Libre B ∧ Libre S ∧ (Fuera (tri A B S) → S = nada)

lemma no_ambos : ∀ t, Libre t → ¬ (En t ∧ Fuera t)
  | nada, _, h => by simp [Fuera] at h
  | tri A B S, hl, ⟨he, hf⟩ => by
      obtain ⟨h1, hA, hB, hS, h5⟩ := hl
      have hS0 := h5 hf; subst hS0
      have a := no_ambos A hA; have b := no_ambos B hB
      simp only [En, tam, Pest, Fuera] at *
      rcases he with he | he
      · omega
      · rcases he with ⟨fa, fb⟩ | he
        · rcases hf with hf | hf | hf
          · exact a ⟨hf, fa⟩
          · exact b ⟨hf, fb⟩
          · exact hf
        · exact he

/-! ### Laws -/

def tabla (xi xj q : ℝ) : Bool → Bool → ℝ
  | true, true => q
  | true, false => xi - q
  | false, true => xj - q
  | false, false => 1 - xi - xj + q

/-- Expected value of `F` when the pair (i,j) has table (xi,xj,q) and the rest follows the kernel. -/
noncomputable def esp (t : Arbol) (xi xj q : ℝ) (K : Bool → Bool → Conf Bool t → ℝ)
    (F : Bool → Bool → Conf Bool t → ℝ) : ℝ :=
  ∑ i, ∑ j, tabla xi xj q i j * ∑ w, K i j w * F i j w

/-- There is a kernel with the right marginals and expected cost `c`. -/
def Rea (t : Arbol) (xi xj q : ℝ) (x : Conf ℝ t) (c : ℝ) : Prop :=
  ∃ K : Bool → Bool → Conf Bool t → ℝ, (∀ i j w, 0 ≤ K i j w) ∧ (∀ i j, ∑ w, K i j w = 1) ∧
    (∀ β, esp t xi xj q K (fun _ _ w => par t β w) = parR t β x) ∧
    esp t xi xj q K (fun i j w => costo t i j w) = c

lemma rea_nada (xi xj q : ℝ) (x) : Rea nada xi xj q x 0 := by
  refine ⟨fun _ _ _ => 1, by simp, ?_, ?_, ?_⟩
  · intro i j; change ∑ w : Unit, (1:ℝ) = 1; simp
  · intro β; simp [esp, par, parR]
  · simp [esp, costo]

lemma suma_prod (A B S : Arbol) (F : Conf Bool (tri A B S) → ℝ) :
    ∑ w, F w = ∑ k : Bool, ∑ a : Conf Bool A, ∑ b : Conf Bool B, ∑ s : Conf Bool S, F (k, a, b, s) := by
  change ∑ w : Bool × Conf Bool A × Conf Bool B × Conf Bool S, F w = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

/-- Sum of an additive function against a product kernel. -/
lemma suma_nucleo {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (p : α → ℝ) (q : β → ℝ) (r : γ → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) (hr : ∑ c, r c = 1) (κ f : ℝ) (g : α → ℝ) (h : β → ℝ) (l : γ → ℝ) :
    ∑ a, ∑ b, ∑ c, (κ * p a * q b * r c) * (f + g a + h b + l c)
      = κ * (f + ∑ a, p a * g a + ∑ b, q b * h b + ∑ c, r c * l c) := by
  have e1 : ∀ a b, ∑ c, (κ * p a * q b * r c) * (f + g a + h b + l c)
      = κ * p a * q b * (f + g a + h b + ∑ c, r c * l c) := by
    intro a b
    calc _ = ∑ c, (κ * p a * q b * (f + g a + h b) * r c + κ * p a * q b * (r c * l c)) :=
          Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr]; ring
  simp_rw [e1]
  set L := ∑ c, r c * l c
  have e2 : ∀ a, ∑ b, κ * p a * q b * (f + g a + h b + L) = κ * p a * (f + g a + L + ∑ b, q b * h b) := by
    intro a
    calc _ = ∑ b, (κ * p a * (f + g a + L) * q b + κ * p a * (q b * h b)) :=
          Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq]; ring
  simp_rw [e2]
  set M := ∑ b, q b * h b
  calc _ = ∑ a, (κ * (f + L + M) * p a + κ * (p a * g a)) := Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp]; ring

/-- Product kernel for one triangle: first k, then each child list. -/
def nuc {A B S : Arbol} (κ : Bool → Bool → Bool → ℝ) (KA : Bool → Bool → Conf Bool A → ℝ)
    (KB : Bool → Bool → Conf Bool B → ℝ) (KS : Bool → Bool → Conf Bool S → ℝ) (i j : Bool) :
    Conf Bool (tri A B S) → ℝ
  | (k, a, b, s) => κ i j k * KA i k a * KB k j b * KS i j s

def adi {A B S : Arbol} (f : Bool → Bool → Bool → ℝ) (gA : Bool → Bool → Conf Bool A → ℝ)
    (gB : Bool → Bool → Conf Bool B → ℝ) (gS : Bool → Bool → Conf Bool S → ℝ) (i j : Bool) :
    Conf Bool (tri A B S) → ℝ
  | (k, a, b, s) => f i j k + gA i k a + gB k j b + gS i j s

/-- Expected value of an additive function under the product kernel. -/
lemma esp_nuc {A B S : Arbol} {xi xj q k u v : ℝ} (κ P : Bool → Bool → Bool → ℝ)
    (KA : Bool → Bool → Conf Bool A → ℝ) (KB : Bool → Bool → Conf Bool B → ℝ) (KS : Bool → Bool → Conf Bool S → ℝ)
    (a2 : ∀ i j, ∑ w, KA i j w = 1) (b2 : ∀ i j, ∑ w, KB i j w = 1) (s2 : ∀ i j, ∑ w, KS i j w = 1)
    (κP : ∀ i j l, tabla xi xj q i j * κ i j l = P i j l)
    (m1 : ∀ i l, tabla xi k u i l = P i true l + P i false l)
    (m2 : ∀ l j, tabla k xj v l j = P true j l + P false j l)
    (m3 : ∀ i j, tabla xi xj q i j = P i j true + P i j false)
    (f : Bool → Bool → Bool → ℝ) (gA : Bool → Bool → Conf Bool A → ℝ) (gB : Bool → Bool → Conf Bool B → ℝ)
    (gS : Bool → Bool → Conf Bool S → ℝ) :
    esp (tri A B S) xi xj q (nuc κ KA KB KS) (adi f gA gB gS)
      = (∑ i, ∑ j, ∑ l, P i j l * f i j l) + esp A xi k u KA gA + esp B k xj v KB gB + esp S xi xj q KS gS := by
  obtain ⟨GA, hA⟩ : ∃ G : Bool → Bool → ℝ, ∀ i l, ∑ a, KA i l a * gA i l a = G i l := ⟨_, fun _ _ => rfl⟩
  obtain ⟨GB, hB⟩ : ∃ G : Bool → Bool → ℝ, ∀ i l, ∑ a, KB i l a * gB i l a = G i l := ⟨_, fun _ _ => rfl⟩
  obtain ⟨GS, hS⟩ : ∃ G : Bool → Bool → ℝ, ∀ i l, ∑ a, KS i l a * gS i l a = G i l := ⟨_, fun _ _ => rfl⟩
  have e : ∀ i j, tabla xi xj q i j * ∑ w, nuc κ KA KB KS i j w * adi f gA gB gS i j w
      = ∑ l, P i j l * (f i j l + GA i l + GB l j + GS i j) := by
    intro i j
    rw [suma_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := suma_nucleo (KA i l) (KB l j) (KS i j) (a2 i l) (b2 l j) (s2 i j) (κ i j l) (f i j l) (gA i l) (gB l j) (gS i j)
    rw [hA, hB, hS] at this
    simp only [nuc, adi]
    rw [this, ← κP]; ring
  unfold esp
  simp only [e, hA, hB, hS]
  simp only [m1, m2, m3, Fintype.sum_bool]
  ring

/-- Gluing: a triangle whose three pairs satisfy all four triangle inequalities. -/
lemma pegar {A B S : Arbol} {xi xj q k u v cA cB cS : ℝ} {xa xb xs}
    (hq : Mc xi xj q) (hu : Mc xi k u) (hv : Mc k xj v)
    (h0 : xi + xj + k - 1 ≤ q + u + v) (h1 : q + u - v ≤ xi) (h2 : q + v - u ≤ xj) (h3 : u + v - q ≤ k)
    (hA : Rea A xi k u xa cA) (hB : Rea B k xj v xb cB) (hS : Rea S xi xj q xs cS) :
    Rea (tri A B S) xi xj q (k, xa, xb, xs) (u + v + cA + cB + cS) := by
  obtain ⟨KA, a1, a2, a3, a4⟩ := hA
  obtain ⟨KB, b1, b2, b3, b4⟩ := hB
  obtain ⟨KS, s1, s2, s3, s4⟩ := hS
  obtain ⟨q0, q1, q2, q3⟩ := hq
  obtain ⟨u0, u1, u2, u3⟩ := hu
  obtain ⟨v0, v1, v2, v3⟩ := hv
  -- mass of 111
  obtain ⟨r, r0, r1, r2, r3, r4, r5, r6, r7⟩ : ∃ r, 0 ≤ r ∧ q + u - xi ≤ r ∧ q + v - xj ≤ r ∧ u + v - k ≤ r ∧
      r ≤ q ∧ r ≤ u ∧ r ≤ v ∧ r ≤ q + u + v - (xi + xj + k - 1) := by
    refine ⟨max (max 0 (q + u - xi)) (max (q + v - xj) (u + v - k)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    all_goals refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
  -- joint masses P i j k
  obtain ⟨P, p1, p2, p3, p4, p5, p6, p7, p8⟩ : ∃ P : Bool → Bool → Bool → ℝ, P true true true = r ∧
      P true false true = u - r ∧ P true true false = q - r ∧ P false true true = v - r ∧
      P true false false = xi - u - q + r ∧ P false false true = k - u - v + r ∧
      P false true false = xj - q - v + r ∧ P false false false = 1 - xi - xj - k + q + u + v - r :=
    ⟨fun i j l => match i, j, l with
      | true, true, true => r
      | true, false, true => u - r
      | true, true, false => q - r
      | false, true, true => v - r
      | true, false, false => xi - u - q + r
      | false, false, true => k - u - v + r
      | false, true, false => xj - q - v + r
      | false, false, false => 1 - xi - xj - k + q + u + v - r, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hP : ∀ i j l, 0 ≤ P i j l := by
    intro i j l; cases i <;> cases j <;> cases l <;> simp only [p1, p2, p3, p4, p5, p6, p7, p8] <;> linarith
  have m1 : ∀ i l, tabla xi k u i l = P i true l + P i false l := by
    intro i j; cases i <;> cases j <;> simp only [p1, p2, p3, p4, p5, p6, p7, p8, tabla] <;> ring
  have m2 : ∀ l j, tabla k xj v l j = P true j l + P false j l := by
    intro i j; cases i <;> cases j <;> simp only [p1, p2, p3, p4, p5, p6, p7, p8, tabla] <;> ring
  have m3 : ∀ i j, tabla xi xj q i j = P i j true + P i j false := by
    intro i j; cases i <;> cases j <;> simp only [p1, p2, p3, p4, p5, p6, p7, p8, tabla] <;> ring
  have ht0 : ∀ i j, 0 ≤ tabla xi xj q i j := fun i j => by
    rw [m3]; exact add_nonneg (hP _ _ _) (hP _ _ _)
  obtain ⟨κ, κ0, κ1, κP⟩ : ∃ κ : Bool → Bool → Bool → ℝ, (∀ i j l, 0 ≤ κ i j l) ∧
      (∀ i j, κ i j true + κ i j false = 1) ∧ (∀ i j l, tabla xi xj q i j * κ i j l = P i j l) := by
    refine ⟨fun i j l => if tabla xi xj q i j = 0 then ind l else P i j l / tabla xi xj q i j, ?_, ?_, ?_⟩
    · intro i j l; dsimp only; split_ifs
      · cases l <;> simp
      · exact div_nonneg (hP _ _ _) (ht0 _ _)
    · intro i j; dsimp only; split_ifs with h
      · simp
      · rw [← add_div, ← m3, div_self h]
    · intro i j l; dsimp only; split_ifs with h
      · have := m3 i j; rw [h] at this ⊢
        have x1 := hP i j true; have x2 := hP i j false
        cases l <;> simp <;> linarith
      · field_simp
  have E := esp_nuc κ P KA KB KS a2 b2 s2 κP m1 m2 m3
  refine ⟨nuc κ KA KB KS, ?_, ?_, ?_, ?_⟩
  · rintro i j ⟨l, a, b, s⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg (κ0 _ _ _) (a1 _ _ _)) (b1 _ _ _)) (s1 _ _ _)
  · intro i j
    rw [suma_prod]
    have z : ∀ l, ∑ a, ∑ b, ∑ s, nuc κ KA KB KS i j (l, a, b, s) = κ i j l := by
      intro l
      have := suma_nucleo (KA i l) (KB l j) (KS i j) (a2 i l) (b2 l j) (s2 i j) (κ i j l) 1 (fun _ => 0) (fun _ => 0) (fun _ => 0)
      simp only [mul_zero, Finset.sum_const_zero, add_zero, mul_one] at this
      exact this
    simp only [z, Fintype.sum_bool]; exact κ1 i j
  · rintro ⟨βk, βa, βb, βs⟩
    have h := E (fun _ _ l => βk * ind l) (fun _ _ a => par A βa a) (fun _ _ b => par B βb b) (fun _ _ s => par S βs s)
    rw [a3, b3, s3] at h
    have c : (fun (_ _ : Bool) w => par (tri A B S) (βk, βa, βb, βs) w)
        = adi (fun _ _ l => βk * ind l) (fun _ _ a => par A βa a) (fun _ _ b => par B βb b) (fun _ _ s => par S βs s) := by
      funext i j w; rcases w with ⟨l, a, b, s⟩; rfl
    rw [c, h]
    simp only [Fintype.sum_bool, p1, p2, p3, p4, p5, p6, p7, p8, parR, ind_t, ind_f]; ring
  · have h := E (fun i j l => ind (i && l) + ind (l && j)) (costo A) (costo B) (costo S)
    rw [a4, b4, s4] at h
    have c : (fun i j w => costo (tri A B S) i j w)
        = adi (fun i j l => ind (i && l) + ind (l && j)) (costo A) (costo B) (costo S) := by
      funext i j w; rcases w with ⟨l, a, b, s⟩; rfl
    rw [c, h]
    simp only [Fintype.sum_bool, p1, p2, p3, p4, p5, p6, p7, p8, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, ind_t, ind_f]; ring

/-! ### Sufficiency -/

lemma mc_nn {a b y : ℝ} (h : Mc a b y) : 0 ≤ y := h.1

/-- Realization of one triangle with its two child lists. -/
def ReaU (A B : Arbol) (xi xj q k : ℝ) (xa : Conf ℝ A) (xb : Conf ℝ B) (c : ℝ) : Prop :=
  ∃ u v cA cB, Mc xi k u ∧ Mc k xj v ∧ xi + xj + k - 1 ≤ q + u + v ∧ q + u - v ≤ xi ∧ q + v - u ≤ xj ∧
    u + v - q ≤ k ∧ Rea A xi k u xa cA ∧ Rea B k xj v xb cB ∧ c = u + v + cA + cB

lemma ReaU.cambia {A B xi xj q k xa xb c d} (h : ReaU A B xi xj q k xa xb c) (e : c = d) :
    ReaU A B xi xj q k xa xb d := e ▸ h

lemma pegarU {A B S : Arbol} {xi xj q k cU cS : ℝ} {xa xb xs} (hq : Mc xi xj q)
    (hU : ReaU A B xi xj q k xa xb cU) (hS : Rea S xi xj q xs cS) :
    Rea (tri A B S) xi xj q (k, xa, xb, xs) (cU + cS) := by
  obtain ⟨u, v, cA, cB, hu, hv, h0, h1, h2, h3, hA, hB, rfl⟩ := hU
  exact pegar hq hu hv h0 h1 h2 h3 hA hB hS

def Arista (t : Arbol) (xi xj : ℝ) (x : Conf ℝ t) : Prop :=
  ∃ α M, Mc xi xj α ∧
    (∀ q y, Mc xi xj q → RelT t xi xj q x y → M ≤ q + tot t y ∧ M + (q - α) ≤ q + tot t y) ∧
    Rea t xi xj α x (M - α) ∧
    (¬ Fuera t → ∀ q, Mc xi xj q → α ≤ q → Rea t xi xj q x (M - α)) ∧
    (¬ En t → ∀ q, Mc xi xj q → q ≤ α → Rea t xi xj q x (M - q))

def Uno (A B : Arbol) (xi xj k : ℝ) (xa : Conf ℝ A) (xb : Conf ℝ B) : Prop :=
  ∃ κ m, Mc xi xj κ ∧
    (∀ q u v ya yb, Mc xi xj q → Mc xi k u → Mc k xj v → xi + xj + k - 1 ≤ q + u + v →
      RelT A xi k u xa ya → RelT B k xj v xb yb →
      m ≤ (u + v) + tot A ya + tot B yb ∧ m + κ - q ≤ (u + v) + tot A ya + tot B yb) ∧
    ReaU A B xi xj κ k xa xb m ∧
    (¬ (En A ∨ En B) → ∀ q, Mc xi xj q → κ ≤ q → ReaU A B xi xj q k xa xb m) ∧
    (¬ (Fuera A ∧ Fuera B) → ∀ q, Mc xi xj q → q ≤ κ → ReaU A B xi xj q k xa xb (m + κ - q))

def Lista (t : Arbol) (xi xj : ℝ) (x : Conf ℝ t) : Prop :=
  ∃ κ m, Mc xi xj κ ∧ (∀ q y, Mc xi xj q → RelT t xi xj q x y → m ≤ tot t y ∧ m + κ - q ≤ tot t y) ∧
    (∀ q, Mc xi xj q → κ ≤ q → Rea t xi xj q x m)

lemma uno {A B : Arbol} (hn : ¬ (En A ∧ En B)) (hA : Libre A) (hB : Libre B) {xi xj k : ℝ} {xa xb}
    (i0 : 0 ≤ xi) (i1 : xi ≤ 1) (j0 : 0 ≤ xj) (j1 : xj ≤ 1) (k0 : 0 ≤ k) (k1 : k ≤ 1)
    (a : Arista A xi k xa) (b : Arista B k xj xb) : Uno A B xi xj k xa xb := by
  have nA := no_ambos A hA; have nB := no_ambos B hB
  obtain ⟨α, M, ⟨a1, a2, a3, a4⟩, aT, aC, aA, aB⟩ := a
  obtain ⟨β, N, ⟨b1, b2, b3, b4⟩, bT, bC, bA, bB⟩ := b
  -- general choice for q at or above the breakpoint
  have alto : ¬ En A → ¬ En B → ∀ q, Mc xi xj q → xi + xj + k - 1 - α - β ≤ q → ReaU A B xi xj q k xa xb (M + N) := by
    intro eA eB q ⟨q0, q1, q2, q3⟩ hq
    rcases le_total (max 0 (xi + k - 1) + max 0 (k + xj - 1)) (xi + xj + k - 1 - q) with h | h
    · -- tight
      have hu0 := le_max_left 0 (xi + k - 1); have hu1 := le_max_right 0 (xi + k - 1)
      have hv0 := le_max_left 0 (k + xj - 1); have hv1 := le_max_right 0 (k + xj - 1)
      have hua : max 0 (xi + k - 1) ≤ α := max_le a1 a2
      set lu := max 0 (xi + k - 1); set lv := max 0 (k + xj - 1)
      have := min_le_left α (xi + xj + k - 1 - q - lv); have := min_le_right α (xi + xj + k - 1 - q - lv)
      have hul : lu ≤ min α (xi + xj + k - 1 - q - lv) := le_min hua (by linarith)
      have hvb : xi + xj + k - 1 - q - min α (xi + xj + k - 1 - q - lv) ≤ β := by
        rcases min_cases α (xi + xj + k - 1 - q - lv) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
        · linarith
        · have : lv ≤ β := max_le b1 b2
          linarith
      set u := min α (xi + xj + k - 1 - q - lv)
      have hu : Mc xi k u := ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hv : Mc k xj (xi + xj + k - 1 - q - u) := ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨u, _, _, _, hu, hv, by linarith, by linarith, by linarith, by linarith,
        aB eA u hu (by linarith), bB eB _ hv hvb, by ring⟩
    · have hua : max 0 (xi + k - 1) ≤ α := max_le a1 a2
      have hvb : max 0 (k + xj - 1) ≤ β := max_le b1 b2
      have hu : Mc xi k (max 0 (xi + k - 1)) := ⟨le_max_left _ _, le_max_right _ _, max_le i0 (by linarith), max_le k0 (by linarith)⟩
      have hv : Mc k xj (max 0 (k + xj - 1)) := ⟨le_max_left _ _, le_max_right _ _, max_le k0 (by linarith), max_le j0 (by linarith)⟩
      refine ⟨_, _, _, _, hu, hv, by linarith, ?_, ?_, ?_, aB eA _ hu hua, bB eB _ hv hvb, by ring⟩
      all_goals
        rcases max_cases 0 (xi + k - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases max_cases 0 (k + xj - 1) with ⟨e', _⟩ | ⟨e', _⟩ <;>
          rw [e, e'] <;> linarith
  have K0 := le_max_left (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β)
  have K1 := le_max_right (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β)
  have K2 := le_max_left 0 (xi + xj - 1); have K3 := le_max_right 0 (xi + xj - 1)
  have K4 : ∀ q, Mc xi xj q → max 0 (xi + xj - 1) ≤ q := fun q h => max_le h.1 h.2.1
  have hκ : Mc xi xj (max (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β)) :=
    ⟨by linarith, by linarith, max_le (max_le i0 (by linarith)) (by linarith), max_le (max_le j0 (by linarith)) (by linarith)⟩
  have centro : ReaU A B xi xj (max (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β)) k xa xb (M + N) := by
    by_cases eA : En A
    · have eB : ¬ En B := fun h => hn ⟨eA, h⟩
      rcases max_cases (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β) with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [e]
      · set l := max 0 (xi + xj - 1) with hl
        have v0 := le_max_left (max 0 (k + xj - 1)) (xi + xj + k - 1 - l - α)
        have v1 := le_max_right (max 0 (k + xj - 1)) (xi + xj + k - 1 - l - α)
        have v2 := le_max_left 0 (k + xj - 1); have v3 := le_max_right 0 (k + xj - 1)
        have hvb : max (max 0 (k + xj - 1)) (xi + xj + k - 1 - l - α) ≤ β := max_le (max_le b1 b2) (by linarith)
        have hv : Mc k xj (max (max 0 (k + xj - 1)) (xi + xj + k - 1 - l - α)) :=
          ⟨by linarith, by linarith, by linarith, by linarith⟩
        refine ⟨α, _, _, _, ⟨a1, a2, a3, a4⟩, hv, by linarith, ?_, ?_, ?_, aC, bB eB _ hv hvb, by ring⟩
        all_goals
          rcases max_cases (max 0 (k + xj - 1)) (xi + xj + k - 1 - l - α) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e2]
          · rcases max_cases 0 (k + xj - 1) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rw [e3] <;>
              rcases max_cases 0 (xi + xj - 1) with ⟨e4, _⟩ | ⟨e4, _⟩ <;> rw [hl, e4] <;> linarith
          · linarith
      · exact ⟨α, β, _, _, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, by linarith, by linarith, by linarith, by linarith, aC, bC, by ring⟩
    · by_cases eB : En B
      · rcases max_cases (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β) with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [e]
        · set l := max 0 (xi + xj - 1) with hl
          have v0 := le_max_left (max 0 (xi + k - 1)) (xi + xj + k - 1 - l - β)
          have v1 := le_max_right (max 0 (xi + k - 1)) (xi + xj + k - 1 - l - β)
          have v2 := le_max_left 0 (xi + k - 1); have v3 := le_max_right 0 (xi + k - 1)
          have hvb : max (max 0 (xi + k - 1)) (xi + xj + k - 1 - l - β) ≤ α := max_le (max_le a1 a2) (by linarith)
          have hv : Mc xi k (max (max 0 (xi + k - 1)) (xi + xj + k - 1 - l - β)) :=
            ⟨by linarith, by linarith, by linarith, by linarith⟩
          refine ⟨_, β, _, _, hv, ⟨b1, b2, b3, b4⟩, by linarith, ?_, ?_, ?_, aB eA _ hv hvb, bC, by ring⟩
          all_goals
            rcases max_cases (max 0 (xi + k - 1)) (xi + xj + k - 1 - l - β) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e2]
            · rcases max_cases 0 (xi + k - 1) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rw [e3] <;>
                rcases max_cases 0 (xi + xj - 1) with ⟨e4, _⟩ | ⟨e4, _⟩ <;> rw [hl, e4] <;> linarith
            · linarith
        · exact ⟨α, β, _, _, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, by linarith, by linarith, by linarith, by linarith, aC, bC, by ring⟩
      · exact alto eA eB _ hκ K1
  refine ⟨_, M + N, hκ, ?_, centro, ?_, ?_⟩
  · intro q u v ya yb hq hu hv h rA rB
    have x1 := aT u ya hu rA; have x2 := bT v yb hv rB
    have := K4 q hq
    refine ⟨by linarith, ?_⟩
    rcases max_cases (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β) with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [e] <;> linarith
  · intro h q hq hle
    push_neg at h
    exact alto h.1 h.2 q hq (by linarith)
  · intro h q hq hle
    have hl := K4 q hq
    rcases eq_or_lt_of_le hle with e | hlt
    · rw [e]; exact centro.cambia (by ring)
    have e : max (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β) = xi + xj + k - 1 - α - β := by
      rcases max_cases (max 0 (xi + xj - 1)) (xi + xj + k - 1 - α - β) with ⟨e, he⟩ | ⟨e, he⟩
      · rw [e] at hlt; linarith
      · exact e
    rw [e] at hlt ⊢
    obtain ⟨q0, q1, q2, q3⟩ := hq
    by_cases fA : Fuera A
    · have fB : ¬ Fuera B := fun x => h ⟨fA, x⟩
      have hv : Mc k xj (xi + xj + k - 1 - q - α) := ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨α, _, _, _, ⟨a1, a2, a3, a4⟩, hv, by linarith, by linarith, by linarith, by linarith, aC, bA fB _ hv (by linarith), by ring⟩
    · have hv : Mc xi k (xi + xj + k - 1 - q - β) := ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨_, β, _, _, hv, ⟨b1, b2, b3, b4⟩, by linarith, by linarith, by linarith, by linarith, aA fA _ hv (by linarith), bC, by ring⟩

def En01 (r : ℝ) : Prop := 0 ≤ r ∧ r ≤ 1

theorem todo : ∀ (t : Arbol), Libre t → ∀ (xi xj : ℝ) (x : Conf ℝ t), En01 xi → En01 xj → Todos En01 t x →
    Arista t xi xj x ∧ (¬ Fuera t → t ≠ nada → Lista t xi xj x)
  | nada, _, xi, xj, x, hi, hj, _ => by
      refine ⟨⟨max 0 (xi + xj - 1), max 0 (xi + xj - 1), ⟨le_max_left _ _, le_max_right _ _, max_le hi.1 (by linarith [hj.2]), max_le hj.1 (by linarith [hi.2])⟩, ?_, ?_, ?_, ?_⟩, fun _ h => absurd rfl h⟩
      · intro q y hq _
        have : max 0 (xi + xj - 1) ≤ q := max_le hq.1 hq.2.1
        simp only [tot]; constructor <;> linarith
      · rw [sub_self]; exact rea_nada _ _ _ _
      · intro _ q _ _; rw [sub_self]; exact rea_nada _ _ _ _
      · intro _ q hq hle
        have : max 0 (xi + xj - 1) = q := le_antisymm (max_le hq.1 hq.2.1) hle
        rw [this, sub_self]; exact rea_nada _ _ _ _
  | tri A B S, hl, xi, xj, (k, xa, xb, xs), hi, hj, ⟨hk, ha, hb, hs⟩ => by
      obtain ⟨h1, hA, hB, hS, h5⟩ := hl
      have uA := (todo A hA xi k xa hi hk ha).1
      have uB := (todo B hB k xj xb hk hj hb).1
      have U := uno h1 hA hB hi.1 hi.2 hj.1 hj.2 hk.1 hk.2 uA uB
      obtain ⟨κ, m, hκ, uT, uC, uA', uB'⟩ := U
      have L : ¬ Fuera (tri A B S) → Lista (tri A B S) xi xj (k, xa, xb, xs) := by
        intro hf
        have hf1 : ¬ (En A ∨ En B) := by
          intro h; apply hf; simp only [Fuera, En] at *; rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        have hf2 : ¬ Fuera S := by intro h; apply hf; simp only [Fuera]; exact Or.inr (Or.inr h)
        by_cases e : S = nada
        · subst e
          refine ⟨κ, m, hκ, ?_, ?_⟩
          · rintro q ⟨u, v, ya, yb, ys⟩ hq ⟨hu, hv, h, rA, rB, _⟩
            have := uT q u v ya yb hq hu hv h rA rB
            simp only [tot, add_zero]; exact this
          · intro q hq hle
            have := pegarU (xs := xs) hq (uA' hf1 q hq hle) (rea_nada xi xj q xs)
            rwa [add_zero] at this
        · obtain ⟨κ', m', hκ', T', R'⟩ := (todo S hS xi xj xs hi hj hs).2 hf2 e
          refine ⟨max κ κ', m + m', ?_, ?_, ?_⟩
          · rcases max_cases κ κ' with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
          · rintro q ⟨u, v, ya, yb, ys⟩ hq ⟨hu, hv, h, rA, rB, rS⟩
            have x1 := uT q u v ya yb hq hu hv h rA rB
            have x2 := T' q ys hq rS
            simp only [tot]
            refine ⟨by linarith, ?_⟩
            rcases max_cases κ κ' with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
          · intro q hq hle
            exact pegarU hq (uA' hf1 q hq (le_trans (le_max_left _ _) hle)) (R' q hq (le_trans (le_max_right _ _) hle))
      refine ⟨?_, fun hf _ => L hf⟩
      by_cases e : S = nada
      · subst e
        have single : ∀ q c, Mc xi xj q → ReaU A B xi xj q k xa xb c → Rea (tri A B nada) xi xj q (k, xa, xb, xs) c := by
          intro q c hq h
          have := pegarU (xs := xs) hq h (rea_nada xi xj q xs)
          rwa [add_zero] at this
        refine ⟨κ, κ + m, hκ, ?_, ?_, ?_, ?_⟩
        · rintro q ⟨u, v, ya, yb, ys⟩ hq ⟨hu, hv, h, rA, rB, _⟩
          have := uT q u v ya yb hq hu hv h rA rB
          simp only [tot]; constructor <;> linarith
        · rw [add_sub_cancel_left]; exact single _ _ hκ uC
        · intro hf q hq hle
          rw [add_sub_cancel_left]
          refine single _ _ hq (uA' ?_ q hq hle)
          intro h; apply hf; simp only [Fuera, En] at *; rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · intro he q hq hle
          refine single _ _ hq ((uB' ?_ q hq hle).cambia (by ring))
          intro h; apply he; simp only [En, Pest]; exact Or.inr (Or.inl h)
      · have hf : ¬ Fuera (tri A B S) := fun h => e (h5 h)
        obtain ⟨κ', m', hκ', T', R'⟩ := L hf
        refine ⟨κ', κ' + m', hκ', ?_, ?_, ?_, ?_⟩
        · intro q y hq h
          have := T' q y hq h
          constructor <;> linarith
        · rw [add_sub_cancel_left]; exact R' _ hκ' le_rfl
        · intro _ q hq hle; rw [add_sub_cancel_left]; exact R' q hq hle
        · intro he; exfalso; apply he
          cases S with
          | nada => exact absurd rfl e
          | tri _ _ _ => left; simp only [tam]; omega

/-! ### The statement -/

/-- A probability law on the sets of vertices of the 2-tree. -/
structure Ley (t : Arbol) where
  p : Bool → Bool → Conf Bool t → ℝ
  nn : ∀ i j w, 0 ≤ p i j w
  uno : ∑ i, ∑ j, ∑ w, p i j w = 1

noncomputable def Ley.E {t} (P : Ley t) (F : Bool → Bool → Conf Bool t → ℝ) : ℝ := ∑ i, ∑ j, ∑ w, P.p i j w * F i j w

/-- The law has marginals xi, xj, x. -/
def Ley.Marginales {t} (P : Ley t) (xi xj : ℝ) (x : Conf ℝ t) : Prop :=
  P.E (fun i _ _ => ind i) = xi ∧ P.E (fun _ j _ => ind j) = xj ∧ ∀ β, P.E (fun _ _ w => par t β w) = parR t β x

/-- Expected number of edges inside the random set. -/
noncomputable def Ley.costo {t} (P : Ley t) : ℝ := P.E (fun i j w => ind (i && j) + DosArboles.costo t i j w)

/-- `L_T = L_G` at every point of the cube: each point of T(G) is matched by a law of no larger cost. -/
def Exacto (t : Arbol) : Prop :=
  ∀ (xi xj : ℝ) (x : Conf ℝ t), En01 xi → En01 xj → Todos En01 t x →
    ∀ q y, Mc xi xj q → RelT t xi xj q x y → ∃ P : Ley t, P.Marginales xi xj x ∧ P.costo ≤ q + tot t y

theorem suficiente (A B : Arbol) (h : Libre (tri A B nada)) : Exacto (tri A B nada) := by
  rintro xi xj x hi hj hx q y hq hy
  obtain ⟨α, M, hα, T, ⟨K, k1, k2, k3, k4⟩, _, _⟩ := (todo _ h xi xj x hi hj hx).1
  have ht : ∀ i j, 0 ≤ tabla xi xj α i j := by
    obtain ⟨a, b, c, d⟩ := hα
    intro i j; cases i <;> cases j <;> simp only [tabla] <;> linarith
  have hE : ∀ F : Bool → Bool → Conf Bool (tri A B nada) → ℝ,
      ∑ i, ∑ j, ∑ w, (tabla xi xj α i j * K i j w) * F i j w = esp _ xi xj α K F := by
    intro F; unfold esp
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  have hc : ∀ g : Bool → Bool → ℝ, esp (tri A B nada) xi xj α K (fun i j _ => g i j) = ∑ i, ∑ j, tabla xi xj α i j * g i j := by
    intro g; unfold esp
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, k2, one_mul]
  refine ⟨⟨fun i j w => tabla xi xj α i j * K i j w, fun i j w => mul_nonneg (ht _ _) (k1 _ _ _), ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · have := (hE (fun _ _ _ => 1)).trans (hc (fun _ _ => 1))
    simp only [mul_one] at this
    rw [this]; simp only [Fintype.sum_bool, tabla]; ring
  · refine ((hE _).trans (hc (fun i _ => ind i))).trans ?_
    simp only [Fintype.sum_bool, tabla, ind_t, ind_f]; ring
  · refine ((hE _).trans (hc (fun _ j => ind j))).trans ?_
    simp only [Fintype.sum_bool, tabla, ind_t, ind_f]; ring
  · intro β; exact (hE _).trans (k3 β)
  · have e : esp (tri A B nada) xi xj α K (fun i j w => ind (i && j) + costo _ i j w)
        = esp _ xi xj α K (fun i j _ => ind (i && j)) + esp _ xi xj α K (fun i j w => costo _ i j w) := by
      unfold esp
      simp only [mul_add, Finset.sum_add_distrib]
    have e2 : esp (tri A B nada) xi xj α K (fun i j _ => ind (i && j)) = α := by
      rw [hc (fun i j => ind (i && j))]; simp [tabla]
    have : (Ley.costo ⟨fun i j w => tabla xi xj α i j * K i j w, fun i j w => mul_nonneg (ht _ _) (k1 _ _ _), by
        have := (hE (fun _ _ _ => 1)).trans (hc (fun _ _ => 1))
        simp only [mul_one] at this
        rw [this]; simp only [Fintype.sum_bool, tabla]; ring⟩ : ℝ) = M := by
      unfold Ley.costo Ley.E
      refine (hE _).trans ?_
      rw [e, e2, k4]; ring
    rw [this]
    exact (T q y hq hy).1

/-! ### Necessity: marginals 0 and 1/2 -/

def cero : (t : Arbol) → Conf ℝ t
  | nada => ()
  | tri A B S => (0, cero A, cero B, cero S)
def ceroY : (t : Arbol) → Ady t
  | nada => ()
  | tri A B S => (0, 0, ceroY A, ceroY B, ceroY S)

lemma par_cero : ∀ t w, par t (cero t) w = 0
  | nada, _ => rfl
  | tri A B S, (k, a, b, s) => by simp [par, cero, par_cero A, par_cero B, par_cero S]
lemma parR_cero : ∀ t β, parR t β (cero t) = 0
  | nada, _ => rfl
  | tri A B S, (k, a, b, s) => by simp [parR, cero, parR_cero A, parR_cero B, parR_cero S]
lemma tot_cero : ∀ t, tot t (ceroY t) = 0
  | nada => rfl
  | tri A B S => by simp [tot, ceroY, tot_cero A, tot_cero B, tot_cero S]
lemma todos_cero : ∀ t, Todos En01 t (cero t)
  | nada => trivial
  | tri A B S => ⟨⟨le_rfl, zero_le_one⟩, todos_cero A, todos_cero B, todos_cero S⟩
lemma rel_cero : ∀ t (xi xj q : ℝ), En01 xi → En01 xj → xi + xj - 1 ≤ q → RelT t xi xj q (cero t) (ceroY t)
  | nada, _, _, _, _, _, _ => trivial
  | tri A B S, xi, xj, q, hi, hj, hq => by
      obtain ⟨i0, i1⟩ := hi; obtain ⟨j0, j1⟩ := hj
      refine ⟨⟨le_rfl, by linarith, i0, le_rfl⟩, ⟨le_rfl, by linarith, le_rfl, j0⟩, by linarith, ?_, ?_, ?_⟩
      · exact rel_cero A xi 0 0 ⟨i0, i1⟩ ⟨le_rfl, zero_le_one⟩ (by linarith)
      · exact rel_cero B 0 xj 0 ⟨le_rfl, zero_le_one⟩ ⟨j0, j1⟩ (by linarith)
      · exact rel_cero S xi xj q ⟨i0, i1⟩ ⟨j0, j1⟩ hq
lemma ind_nn (b : Bool) : 0 ≤ ind b := by cases b <;> simp
lemma costo_nn : ∀ t i j w, 0 ≤ costo t i j w
  | nada, _, _, _ => le_rfl
  | tri A B S, i, j, (k, a, b, s) => by
      have := costo_nn A i k a; have := costo_nn B k j b; have := costo_nn S i j s
      have := ind_nn (i && k); have := ind_nn (k && j)
      simp only [costo]; linarith

/-- 1 if the two ends agree. -/
def ig (i j : Bool) : ℝ := if i = j then 1 else 0

lemma m01 : En01 (1/2) := ⟨by norm_num, by norm_num⟩
lemma mc1 : Mc (1/2) (1/2) (1/2) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
lemma mc0 : Mc (1/2) (1/2) 0 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

def EnW (t : Arbol) : Prop := ∃ (x : Conf ℝ t) (y : Ady t) (β : Conf ℝ t) (b1 b2 b0 : ℝ), Todos En01 t x ∧
  RelT t (1/2) (1/2) (1/2) x y ∧ parR t β x + b1 / 2 + b2 / 2 + b0 = tot t y ∧
  ∀ i j w, par t β w + b1 * ind i + b2 * ind j + b0 + (1 - ig i j) ≤ costo t i j w
def FuW (t : Arbol) : Prop := ∃ (x : Conf ℝ t) (y : Ady t) (β : Conf ℝ t) (b1 b2 b0 : ℝ), Todos En01 t x ∧
  (∀ q, 0 ≤ q → RelT t (1/2) (1/2) q x y) ∧ parR t β x + b1 / 2 + b2 / 2 + b0 = tot t y ∧
  ∀ i j w, par t β w + b1 * ind i + b2 * ind j + b0 + ig i j / 2 ≤ costo t i j w
/-- A gap that needs one more triangle on the root edge. -/
def G2 (t : Arbol) : Prop := ∃ (x : Conf ℝ t) (y : Ady t) (β : Conf ℝ t) (b1 b2 b0 : ℝ), Todos En01 t x ∧
  RelT t (1/2) (1/2) (1/2) x y ∧ parR t β x + b1 / 2 + b2 / 2 + b0 = tot t y + 1/2 ∧
  ∀ i j w, par t β w + b1 * ind i + b2 * ind j + b0 ≤ costo t i j w
/-- A gap of 1/2. -/
def G1 (t : Arbol) : Prop := ∃ (xi xj q : ℝ) (x : Conf ℝ t) (y : Ady t) (β : Conf ℝ t) (b1 b2 b0 : ℝ),
  En01 xi ∧ En01 xj ∧ Mc xi xj q ∧ Todos En01 t x ∧ RelT t xi xj q x y ∧
  parR t β x + b1 * xi + b2 * xj + b0 = q + tot t y + 1/2 ∧
  ∀ i j w, par t β w + b1 * ind i + b2 * ind j + b0 ≤ ind (i && j) + costo t i j w

macro "bits" i:ident j:ident k:ident : tactic =>
  `(tactic| (cases $i:ident <;> cases $j:ident <;> cases $k:ident <;>
    simp only [ig, ind, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, if_true, reduceIte, reduceCtorEq, Bool.false_eq_true] at * <;> linarith))

mutual
lemma enW : ∀ t, En t → EnW t
  | nada, h => by simp [En, tam, Pest] at h
  | tri A B S, h => by
      by_cases hS : S = nada
      · subst hS
        have h' : Fuera A ∧ Fuera B := by simpa [En, tam, Pest] using h
        obtain ⟨xa, ya, βa, a1, a2, a0, ta, ra, ma, ca⟩ := fuW A h'.1
        obtain ⟨xb, yb, βb, b1, b2, b0, tb, rb, mb, cb⟩ := fuW B h'.2
        refine ⟨(1/2, xa, xb, ()), (0, 0, ya, yb, ()), (a2 + b1 + 1, βa, βb, ()), a1 + 1/2, b2 + 1/2, a0 + b0 - 1,
          ⟨m01, ta, tb, trivial⟩, ⟨mc0, mc0, by norm_num, ra 0 le_rfl, rb 0 le_rfl, trivial⟩, ?_, ?_⟩
        · simp only [parR, tot]; linarith
        · rintro i j ⟨k, a, b, s⟩
          have h1 := ca i k a; have h2 := cb k j b
          simp only [par, costo]
          generalize par A βa a = p1 at *; generalize par B βb b = p2 at *
          generalize costo A i k a = p3 at *; generalize costo B k j b = p4 at *
          bits i j k
      · obtain ⟨A', B', S', rfl⟩ : ∃ A' B' S', S = tri A' B' S' := by
          cases S with
          | nada => exact absurd rfl hS
          | tri a b c => exact ⟨a, b, c, rfl⟩
        have z := le_refl (0:ℝ)
        refine ⟨(1/2, cero A, cero B, (1/2, cero A', cero B', cero S')), (0, 0, ceroY A, ceroY B, (0, 0, ceroY A', ceroY B', ceroY S')),
          (1, cero A, cero B, (1, cero A', cero B', cero S')), 1, 1, -2,
          ⟨m01, todos_cero _, todos_cero _, m01, todos_cero _, todos_cero _, todos_cero _⟩,
          ⟨mc0, mc0, by norm_num, rel_cero _ _ _ _ m01 m01 (by norm_num), rel_cero _ _ _ _ m01 m01 (by norm_num),
            mc0, mc0, by norm_num, rel_cero _ _ _ _ m01 m01 (by norm_num), rel_cero _ _ _ _ m01 m01 (by norm_num),
            rel_cero _ _ _ _ m01 m01 (by norm_num)⟩, ?_, ?_⟩
        · simp only [parR, tot, parR_cero, tot_cero]; norm_num
        · rintro i j ⟨k, a, b, ⟨l, a', b', s'⟩⟩
          have h1 := costo_nn A i k a; have h2 := costo_nn B k j b
          have h3 := costo_nn A' i l a'; have h4 := costo_nn B' l j b'; have h5 := costo_nn S' i j s'
          simp only [par, costo, par_cero]
          generalize costo A i k a = p1 at *; generalize costo B k j b = p2 at *
          generalize costo A' i l a' = p3 at *; generalize costo B' l j b' = p4 at *; generalize costo S' i j s' = p5 at *
          cases l <;> bits i j k
lemma fuW : ∀ t, Fuera t → FuW t
  | nada, h => by simp [Fuera] at h
  | tri A B S, h => by
      have h' : En A ∨ En B ∨ Fuera S := by simpa only [Fuera, En] using h
      rcases h' with h | h | h
      · obtain ⟨xa, ya, βa, a1, a2, a0, ta, ra, ma, ca⟩ := enW A h
        refine ⟨(1/2, xa, cero B, cero S), (1/2, 0, ya, ceroY B, ceroY S), (a2 + 1, βa, cero B, cero S), a1 + 1/2, 1/2, a0 - 1/2,
          ⟨m01, ta, todos_cero _, todos_cero _⟩, fun q hq => ⟨mc1, mc0, by linarith, ra, rel_cero _ _ _ _ m01 m01 (by norm_num),
            rel_cero _ _ _ _ m01 m01 (by linarith)⟩, ?_, ?_⟩
        · simp only [parR, tot, parR_cero, tot_cero]; linarith
        · rintro i j ⟨k, a, b, s⟩
          have h1 := ca i k a; have h2 := costo_nn B k j b; have h3 := costo_nn S i j s
          simp only [par, costo, par_cero]
          generalize par A βa a = p1 at *; generalize costo A i k a = p3 at *
          generalize costo B k j b = p4 at *; generalize costo S i j s = p5 at *
          bits i j k
      · obtain ⟨xb, yb, βb, b1, b2, b0, tb, rb, mb, cb⟩ := enW B h
        refine ⟨(1/2, cero A, xb, cero S), (0, 1/2, ceroY A, yb, ceroY S), (b1 + 1, cero A, βb, cero S), 1/2, b2 + 1/2, b0 - 1/2,
          ⟨m01, todos_cero _, tb, todos_cero _⟩, fun q hq => ⟨mc0, mc1, by linarith, rel_cero _ _ _ _ m01 m01 (by norm_num), rb,
            rel_cero _ _ _ _ m01 m01 (by linarith)⟩, ?_, ?_⟩
        · simp only [parR, tot, parR_cero, tot_cero]; linarith
        · rintro i j ⟨k, a, b, s⟩
          have h1 := cb k j b; have h2 := costo_nn A i k a; have h3 := costo_nn S i j s
          simp only [par, costo, par_cero]
          generalize par B βb b = p1 at *; generalize costo A i k a = p3 at *
          generalize costo B k j b = p4 at *; generalize costo S i j s = p5 at *
          bits i j k
      · obtain ⟨xs, ys, βs, b1, b2, b0, tb, rb, mb, cb⟩ := fuW S h
        have o : En01 0 := ⟨le_rfl, zero_le_one⟩
        refine ⟨(0, cero A, cero B, xs), (0, 0, ceroY A, ceroY B, ys), (0, cero A, cero B, βs), b1, b2, b0,
          ⟨o, todos_cero _, todos_cero _, tb⟩, fun q hq => ⟨⟨le_rfl, by norm_num, by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num, le_rfl, by norm_num⟩,
            by linarith, rel_cero _ _ _ _ m01 o (by norm_num), rel_cero _ _ _ _ o m01 (by norm_num), rb q hq⟩, ?_, ?_⟩
        · simp only [parR, tot, parR_cero, tot_cero]; linarith
        · rintro i j ⟨k, a, b, s⟩
          have h1 := cb i j s; have h2 := costo_nn A i k a; have h3 := costo_nn B k j b
          have h4 := ind_nn (i && k); have h5 := ind_nn (k && j)
          simp only [par, costo, par_cero]; linarith
end

/-- Two triangles on the root edge, one of them pushing it out. -/
lemma dosG2 {A B S : Arbol} (h : Fuera (tri A B S)) (hS : S ≠ nada) : G2 (tri A B S) := by
  have h' : En A ∨ En B ∨ Fuera S := by simpa only [Fuera, En] using h
  by_cases hf : Fuera S
  · obtain ⟨xs, ys, βs, b1, b2, b0, tb, rb, mb, cb⟩ := fuW S hf
    refine ⟨(1/2, cero A, cero B, xs), (0, 0, ceroY A, ceroY B, ys), (1, cero A, cero B, βs), b1 + 1/2, b2 + 1/2, b0 - 1/2,
      ⟨m01, todos_cero _, todos_cero _, tb⟩, ⟨mc0, mc0, by norm_num, rel_cero _ _ _ _ m01 m01 (by norm_num),
        rel_cero _ _ _ _ m01 m01 (by norm_num), rb _ (by norm_num)⟩, ?_, ?_⟩
    · simp only [parR, tot, parR_cero, tot_cero]; linarith
    · rintro i j ⟨k, a, b, s⟩
      have h1 := cb i j s; have h2 := costo_nn A i k a; have h3 := costo_nn B k j b
      simp only [par, costo, par_cero]
      generalize par S βs s = p1 at *; generalize costo A i k a = p3 at *
      generalize costo B k j b = p4 at *; generalize costo S i j s = p5 at *
      bits i j k
  obtain ⟨A', B', S', rfl⟩ : ∃ A' B' S', S = tri A' B' S' := by
    cases S with
    | nada => exact absurd rfl hS
    | tri a b c => exact ⟨a, b, c, rfl⟩
  have rc : ∀ t, RelT t (1/2) (1/2) 0 (cero t) (ceroY t) := fun t => rel_cero _ _ _ _ m01 m01 (by norm_num)
  rcases h' with h | h | h
  · obtain ⟨xa, ya, βa, a1, a2, a0, ta, ra, ma, ca⟩ := enW A h
    refine ⟨(1/2, xa, cero B, (1/2, cero A', cero B', cero S')), (1/2, 0, ya, ceroY B, (0, 0, ceroY A', ceroY B', ceroY S')),
      (a2 + 1, βa, cero B, (1, cero A', cero B', cero S')), a1 + 1, 1, a0 - 1,
      ⟨m01, ta, todos_cero _, m01, todos_cero _, todos_cero _, todos_cero _⟩, ⟨mc1, mc0, by norm_num, ra, rc _,
        mc0, mc0, by norm_num, rc _, rc _, rel_cero _ _ _ _ m01 m01 (by norm_num)⟩, ?_, ?_⟩
    · simp only [parR, tot, parR_cero, tot_cero]; linarith
    · rintro i j ⟨k, a, b, ⟨l, a', b', s'⟩⟩
      have h1 := ca i k a; have h2 := costo_nn B k j b
      have h3 := costo_nn A' i l a'; have h4 := costo_nn B' l j b'; have h5 := costo_nn S' i j s'
      simp only [par, costo, par_cero]
      generalize par A βa a = p0 at *
      generalize costo A i k a = p1 at *; generalize costo B k j b = p2 at *
      generalize costo A' i l a' = p3 at *; generalize costo B' l j b' = p4 at *; generalize costo S' i j s' = p5 at *
      cases l <;> bits i j k
  · obtain ⟨xb, yb, βb, b1, b2, b0, tb, rb, mb, cb⟩ := enW B h
    refine ⟨(1/2, cero A, xb, (1/2, cero A', cero B', cero S')), (0, 1/2, ceroY A, yb, (0, 0, ceroY A', ceroY B', ceroY S')),
      (b1 + 1, cero A, βb, (1, cero A', cero B', cero S')), 1, b2 + 1, b0 - 1,
      ⟨m01, todos_cero _, tb, m01, todos_cero _, todos_cero _, todos_cero _⟩, ⟨mc0, mc1, by norm_num, rc _, rb,
        mc0, mc0, by norm_num, rc _, rc _, rel_cero _ _ _ _ m01 m01 (by norm_num)⟩, ?_, ?_⟩
    · simp only [parR, tot, parR_cero, tot_cero]; linarith
    · rintro i j ⟨k, a, b, ⟨l, a', b', s'⟩⟩
      have h1 := cb k j b; have h2 := costo_nn A i k a
      have h3 := costo_nn A' i l a'; have h4 := costo_nn B' l j b'; have h5 := costo_nn S' i j s'
      simp only [par, costo, par_cero]
      generalize par B βb b = p0 at *
      generalize costo A i k a = p1 at *; generalize costo B k j b = p2 at *
      generalize costo A' i l a' = p3 at *; generalize costo B' l j b' = p4 at *; generalize costo S' i j s' = p5 at *
      cases l <;> bits i j k
  · exact absurd h hf

lemma falla : ∀ t, ¬ Libre t → G1 t ∨ (G2 t ∧ ∀ A B, t ≠ tri A B nada)
  | nada, h => absurd trivial h
  | tri A B S, h => by
      have o : En01 0 := ⟨le_rfl, zero_le_one⟩
      have rc : ∀ t, RelT t (1/2) (1/2) 0 (cero t) (ceroY t) := fun t => rel_cero _ _ _ _ m01 m01 (by norm_num)
      by_cases c1 : En A ∧ En B
      · left
        obtain ⟨xa, ya, βa, a1, a2, a0, ta, ra, ma, ca⟩ := enW A c1.1
        obtain ⟨xb, yb, βb, b1, b2, b0, tb, rb, mb, cb⟩ := enW B c1.2
        refine ⟨1/2, 1/2, 0, (1/2, xa, xb, cero S), (1/2, 1/2, ya, yb, ceroY S), (a2 + b1 + 1, βa, βb, cero S), a1 + 1, b2 + 1, a0 + b0,
          m01, m01, mc0, ⟨m01, ta, tb, todos_cero _⟩, ⟨mc1, mc1, by norm_num, ra, rb, rc _⟩, ?_, ?_⟩
        · simp only [parR, tot, parR_cero, tot_cero]; linarith
        · rintro i j ⟨k, a, b, s⟩
          have h1 := ca i k a; have h2 := cb k j b; have h3 := costo_nn S i j s
          simp only [par, costo, par_cero]
          generalize par A βa a = p1 at *; generalize par B βb b = p2 at *
          generalize costo A i k a = p3 at *; generalize costo B k j b = p4 at *; generalize costo S i j s = p5 at *
          bits i j k
      by_cases c2 : Libre A
      swap
      · left
        rcases falla A c2 with ⟨xi, k, u, xa, ya, βa, a1, a2, a0, hi, hk, hu, ta, ra, ma, ca⟩ | ⟨⟨xa, ya, βa, a1, a2, a0, ta, ra, ma, ca⟩, _⟩
        · refine ⟨xi, 0, 0, (k, xa, cero B, cero S), (u, 0, ya, ceroY B, ceroY S), (a2, βa, cero B, cero S), a1, 0, a0, hi, o,
            ⟨le_rfl, by linarith [hi.2], hi.1, le_rfl⟩, ⟨hk, ta, todos_cero _, todos_cero _⟩,
            ⟨hu, ⟨le_rfl, by linarith [hk.2], hk.1, le_rfl⟩, by linarith [hu.2.1], ra, rel_cero _ _ _ _ hk o (by linarith [hk.2]),
              rel_cero _ _ _ _ hi o (by linarith [hi.2])⟩, ?_, ?_⟩
          · simp only [parR, tot, parR_cero, tot_cero]; linarith
          · rintro i j ⟨l, a, b, s⟩
            have h1 := ca i l a; have h2 := costo_nn B l j b; have h3 := costo_nn S i j s
            have h4 := ind_nn (i && j); have h5 := ind_nn (l && j)
            simp only [par, costo, par_cero]; linarith
        · refine ⟨1/2, 1/2, 0, (1/2, xa, cero B, cero S), (1/2, 0, ya, ceroY B, ceroY S), (a2 + 1, βa, cero B, cero S), a1 + 1, 1, a0 - 1,
            m01, m01, mc0, ⟨m01, ta, todos_cero _, todos_cero _⟩, ⟨mc1, mc0, by norm_num, ra, rc _, rc _⟩, ?_, ?_⟩
          · simp only [parR, tot, parR_cero, tot_cero]; linarith
          · rintro i j ⟨k, a, b, s⟩
            have h1 := ca i k a; have h2 := costo_nn B k j b; have h3 := costo_nn S i j s
            simp only [par, costo, par_cero]
            generalize par A βa a = p1 at *
            generalize costo A i k a = p3 at *; generalize costo B k j b = p4 at *; generalize costo S i j s = p5 at *
            bits i j k
      by_cases c3 : Libre B
      swap
      · left
        rcases falla B c3 with ⟨k, xj, u, xa, ya, βa, a1, a2, a0, hk, hj, hu, ta, ra, ma, ca⟩ | ⟨⟨xa, ya, βa, a1, a2, a0, ta, ra, ma, ca⟩, _⟩
        · refine ⟨0, xj, 0, (k, cero A, xa, cero S), (0, u, ceroY A, ya, ceroY S), (a1, cero A, βa, cero S), 0, a2, a0, o, hj,
            ⟨le_rfl, by linarith [hj.2], le_rfl, hj.1⟩, ⟨hk, todos_cero _, ta, todos_cero _⟩,
            ⟨⟨le_rfl, by linarith [hk.2], le_rfl, hk.1⟩, hu, by linarith [hu.2.1], rel_cero _ _ _ _ o hk (by linarith [hk.2]), ra,
              rel_cero _ _ _ _ o hj (by linarith [hj.2])⟩, ?_, ?_⟩
          · simp only [parR, tot, parR_cero, tot_cero]; linarith
          · rintro i j ⟨l, a, b, s⟩
            have h1 := ca l j b; have h2 := costo_nn A i l a; have h3 := costo_nn S i j s
            have h4 := ind_nn (i && j); have h5 := ind_nn (i && l)
            simp only [par, costo, par_cero]; linarith
        · refine ⟨1/2, 1/2, 0, (1/2, cero A, xa, cero S), (0, 1/2, ceroY A, ya, ceroY S), (a1 + 1, cero A, βa, cero S), 1, a2 + 1, a0 - 1,
            m01, m01, mc0, ⟨m01, todos_cero _, ta, todos_cero _⟩, ⟨mc0, mc1, by norm_num, rc _, ra, rc _⟩, ?_, ?_⟩
          · simp only [parR, tot, parR_cero, tot_cero]; linarith
          · rintro i j ⟨k, a, b, s⟩
            have h1 := ca k j b; have h2 := costo_nn A i k a; have h3 := costo_nn S i j s
            simp only [par, costo, par_cero]
            generalize par B βa b = p1 at *
            generalize costo A i k a = p3 at *; generalize costo B k j b = p4 at *; generalize costo S i j s = p5 at *
            bits i j k
      by_cases c4 : Libre S
      swap
      · have nS : S ≠ nada := by rintro rfl; exact c4 trivial
        rcases falla S c4 with ⟨xi, xj, q, xs, ys, βs, a1, a2, a0, hi, hj, hq, ta, ra, ma, ca⟩ | ⟨⟨xs, ys, βs, a1, a2, a0, ta, ra, ma, ca⟩, _⟩
        · left
          refine ⟨xi, xj, q, (0, cero A, cero B, xs), (0, 0, ceroY A, ceroY B, ys), (0, cero A, cero B, βs), a1, a2, a0, hi, hj, hq,
            ⟨o, todos_cero _, todos_cero _, ta⟩, ⟨⟨le_rfl, by linarith [hi.2], hi.1, le_rfl⟩, ⟨le_rfl, by linarith [hj.2], le_rfl, hj.1⟩,
              by linarith [hq.2.1], rel_cero _ _ _ _ hi o (by linarith [hi.2]), rel_cero _ _ _ _ o hj (by linarith [hj.2]), ra⟩, ?_, ?_⟩
          · simp only [parR, tot, parR_cero, tot_cero]; linarith
          · rintro i j ⟨l, a, b, s⟩
            have h1 := ca i j s; have h2 := costo_nn A i l a; have h3 := costo_nn B l j b
            have h4 := ind_nn (i && l); have h5 := ind_nn (l && j)
            simp only [par, costo, par_cero]; linarith
        · right
          refine ⟨⟨(0, cero A, cero B, xs), (0, 0, ceroY A, ceroY B, ys), (0, cero A, cero B, βs), a1, a2, a0,
            ⟨o, todos_cero _, todos_cero _, ta⟩, ⟨⟨le_rfl, by norm_num, by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num, le_rfl, by norm_num⟩,
              by norm_num, rel_cero _ _ _ _ m01 o (by norm_num), rel_cero _ _ _ _ o m01 (by norm_num), ra⟩, ?_, ?_⟩, ?_⟩
          · simp only [parR, tot, parR_cero, tot_cero]; linarith
          · rintro i j ⟨l, a, b, s⟩
            have h1 := ca i j s; have h2 := costo_nn A i l a; have h3 := costo_nn B l j b
            have h4 := ind_nn (i && l); have h5 := ind_nn (l && j)
            simp only [par, costo, par_cero]; linarith
          · intro A' B' e; injection e with _ _ e; exact nS e
      right
      have c5 : Fuera (tri A B S) ∧ S ≠ nada := by
        by_contra hc; apply h
        exact ⟨c1, c2, c3, c4, fun hf => by by_contra hn; exact hc ⟨hf, hn⟩⟩
      exact ⟨dosG2 c5.1 c5.2, by intro A' B' e; injection e with _ _ e; exact c5.2 e⟩

theorem necesario (A B : Arbol) (h : ¬ Libre (tri A B nada)) : ¬ Exacto (tri A B nada) := by
  rcases falla _ h with ⟨xi, xj, q, x, y, β, b1, b2, b0, hi, hj, hq, hx, hy, hm, hc⟩ | ⟨_, h2⟩
  swap
  · exact absurd rfl (h2 A B)
  intro hE
  obtain ⟨P, ⟨m1, m2, m3⟩, hP⟩ := hE xi xj x hi hj hx q y hq hy
  have low : P.E (fun i j w => par _ β w + b1 * ind i + b2 * ind j + b0) ≤ P.costo := by
    unfold Ley.costo Ley.E
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hc i j w) (P.nn i j w)
  have lin : P.E (fun i j w => par _ β w + b1 * ind i + b2 * ind j + b0) = parR _ β x + b1 * xi + b2 * xj + b0 := by
    rw [← m3 β, ← m1, ← m2]
    have u := P.uno
    unfold Ley.E
    calc _ = ∑ i, ∑ j, ∑ w, (P.p i j w * par _ β w + b1 * (P.p i j w * ind i) + b2 * (P.p i j w * ind j) + b0 * P.p i j w) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, u, mul_one]
  linarith

/-- Problem 5 of Harris and Kalinowski: the triangle inequalities are exact for a 2-tree
if and only if it is free of the obstruction. -/
theorem problema5 (A B : Arbol) : Exacto (tri A B nada) ↔ Libre (tri A B nada) :=
  ⟨fun h => by by_contra hn; exact necesario A B hn h, suficiente A B⟩

/-- The cone over the double star. -/
def hoja : Arbol := tri nada nada nada
def pesada : Arbol := tri nada nada (tri nada nada nada)
theorem siete : ¬ Exacto (tri pesada pesada nada) := by
  rw [problema5]; simp [Libre, En, pesada, tam]
/-- A single triangle and the book with two pages are exact. -/
theorem triangulo : Exacto (tri nada nada nada) := by
  rw [problema5]; simp [Libre, En, tam, Pest]
theorem libro : Exacto (tri pesada nada nada) := by
  rw [problema5]; simp [Libre, En, pesada, tam, Pest, Fuera]
/-- The second member of the family, 12 vertices: one center, three connectors, three heavy edges. -/
def conector : Arbol := tri pesada nada nada
def doce : Arbol := tri (tri nada nada (tri (tri conector conector nada) nada nada)) nada nada
def vertices : Arbol → ℕ
  | nada => 0
  | tri A B S => 1 + vertices A + vertices B + vertices S
theorem doce_vertices : vertices doce + 2 = 12 := by simp [vertices, doce, conector, pesada]
theorem doce_falla : ¬ Exacto doce := by
  unfold doce; rw [problema5]; simp [Libre, En, conector, pesada, tam, Pest, Fuera]
/-- With one pendant triangle less it is exact. -/
def once : Arbol := tri (tri (tri conector conector nada) nada nada) nada nada
theorem once_pasa : Exacto once := by
  unfold once; rw [problema5]; simp [Libre, En, conector, pesada, tam, Pest, Fuera]

#print axioms problema5
#print axioms siete
#print axioms doce_falla
#print axioms once_pasa
end DosArboles
