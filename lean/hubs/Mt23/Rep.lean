import Mt23.Ley
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Mt23
open Finset MeasureTheory

/-! ### Una función con su integral -/

namespace Rep
/-- Indicador de un evento. -/
noncomputable def ind {Ω : Type} (S : Set Ω) (ω : Ω) : ℝ := S.indicator (fun _ => (1 : ℝ)) ω

theorem ind_mul (S T : Set Ω) (ω : Ω) : ind (S ∩ T) ω = ind S ω * ind T ω := by
  classical
  by_cases h1 : ω ∈ S <;> by_cases h2 : ω ∈ T <;> simp [ind, h1, h2]

theorem ind_01 (S : Set Ω) (ω : Ω) : 0 ≤ ind S ω ∧ ind S ω ≤ 1 := by
  classical
  by_cases h1 : ω ∈ S <;> simp [ind, h1]

end Rep


def Rep {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (v : ℝ) : Prop :=
  Integrable f μ ∧ ∫ ω, f ω ∂μ = v

namespace Rep
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem add {f g : Ω → ℝ} {u v : ℝ} (hf : Rep μ f u) (hg : Rep μ g v) : Rep μ (fun ω => f ω + g ω) (u + v) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem mul {f : Ω → ℝ} {u : ℝ} (c : ℝ) (hf : Rep μ f u) : Rep μ (fun ω => c * f ω) (c * u) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {v : ι → ℝ} (h : ∀ i, Rep μ (f i) (v i)) :
    Rep μ (fun ω => ∑ i ∈ s, f i ω) (∑ i ∈ s, v i) :=
  ⟨integrable_finset_sum _ fun i _ => (h i).1, by
    rw [integral_finset_sum _ fun i _ => (h i).1]; exact sum_congr rfl fun i _ => (h i).2⟩

theorem ite {P : Prop} [Decidable P] {f : Ω → ℝ} {v : ℝ} (h : Rep μ f v) :
    Rep μ (fun ω => if P then f ω else 0) (if P then v else 0) := by
  by_cases hP : P
  · simpa [hP] using h
  · simp only [hP, if_false]; exact ⟨integrable_zero _ _ _, by simp⟩

theorem de_evento [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) : Rep μ (ind S) (μ.real S) :=
  ⟨(integrable_const (1 : ℝ)).indicator hS, by
    have := integral_indicator_const (μ := μ) (1 : ℝ) hS
    simpa [ind] using this⟩

theorem cte [IsProbabilityMeasure μ] (c : ℝ) : Rep μ (fun _ : Ω => c) c :=
  ⟨integrable_const c, by simp⟩

theorem mono {f g : Ω → ℝ} {u v : ℝ} (hf : Rep μ f u) (hg : Rep μ g v) (h : ∀ ω, f ω ≤ g ω) : u ≤ v := by
  rw [← hf.2, ← hg.2]; exact integral_mono hf.1 hg.1 h
end Rep


end Mt23
