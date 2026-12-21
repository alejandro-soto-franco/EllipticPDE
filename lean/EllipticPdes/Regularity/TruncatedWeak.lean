/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import EllipticPdes.Regularity.DyadicExterior

/-! # Weak estimates under hard truncation -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace EllipticPdes.Regularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A strict superlevel bound passes to an L² limit without loss
in the threshold. No assumption on the level set is needed. -/
theorem weak_limit {u : ℕ → EucL2 d} {v : EucL2 d}
    (hu : Tendsto u atTop (𝓝 v)) {t : ℝ} {a C : ℝ≥0∞}
    (h : ∀ n, a * volume {x | t < |u n x|} ≤ C) :
    a * volume {x | t < |v x|} ≤ C := by
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let A := fun n : ℕ => {x | ∀ m ≥ n, t < |u (k m) x|}
  have hm : Monotone A := fun _ _ hn _ hx m hmn => hx m (hn.trans hmn)
  have hs : {x | t < |v x|} ≤ᵐ[volume] ⋃ n, A n := by
    filter_upwards [hk] with x hx ht
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hx.abs.eventually (lt_mem_nhds ht))
    exact mem_iUnion.mpr ⟨n, hn⟩
  refine le_trans (mul_le_mul_right (measure_mono_ae hs) a) ?_
  rw [hm.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => le_trans (mul_le_mul_right
    (measure_mono (show A n ⊆ {x | t < |u (k n) x|} from fun _ hx => hx n le_rfl)) a) (h _)

/-- Restrict continuous data to the large values |f| > s. The ramps
vanish at equality even if the level set has positive measure. -/
theorem weak_truncate (T : EucL2 d →L[ℝ] EucL2 d) {C : ℝ≥0∞}
    (hw : ∀ {f : E → ℝ}, Continuous f → Integrable f volume → ∀ (hf : MemLp f 2 volume)
      {t : ℝ}, 0 < t → ENNReal.ofReal t * volume {x | 2 * t < |T (hf.toLp f) x|} ≤
        C * ENNReal.ofReal (∫ x, |f x|))
    {f : E → ℝ} (hc : Continuous f) (hi : Integrable f volume) (hf : MemLp f 2 volume)
    (s : ℝ) {t : ℝ} (ht : 0 < t) :
    let A := {x | s < |f x|}
    ∀ v : EucL2 d, ⇑v =ᵐ[volume] A.indicator f →
      ENNReal.ofReal t * volume {x | 2 * t < |T v x|} ≤
        C * ENNReal.ofReal (∫ x in A, |f x|) := by
  intro A v hv
  have ha : MeasurableSet A := (isOpen_lt continuous_const hc.abs).measurableSet
  let w := fun (n : ℕ) (x : E) => min 1 (n * max 0 (|f x| - s))
  let g := fun (n : ℕ) x => w n x * f x
  have hg (n) : Continuous (g n) := by unfold g w; fun_prop
  have hw' (n x) : 0 ≤ w n x ∧ w n x ≤ 1 :=
    ⟨by unfold w; positivity, min_le_left _ _⟩
  have hb (n x) : |g n x| ≤ A.indicator (fun y => |f y|) x := by
    by_cases h : s < |f x|
    · rw [indicator_of_mem (show x ∈ A from h)]
      unfold g
      rw [abs_mul, abs_of_nonneg (hw' n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw' n x).2
    · simp [A, h, g, w, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  have hl (n x) : |g n x| ≤ |f x| :=
    (hb n x).trans (indicator_le_self' (fun _ _ => abs_nonneg _) _)
  have hg₂ (n) : MemLp (g n) 2 volume :=
    hf.mono (hg n).aestronglyMeasurable (Eventually.of_forall (hl n))
  let u := fun n => (hg₂ n).toLp (g n)
  have he (x) : ∀ᶠ n in atTop, g n x = A.indicator f x := by
    by_cases h : s < |f x|
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1 / (|f x| - s)))] with n hn
      have h1 := (div_le_iff₀ (sub_pos.mpr h)).mp hn
      simp [A, h, g, w, max_eq_right (sub_nonneg.mpr h.le), min_eq_left h1]
    · exact Eventually.of_forall fun _ => by
        simp [A, h, g, w, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  have hv' : ∀ᵐ x ∂volume, |v x| ≤ |f x| := by
    filter_upwards [hv] with x hx
    rw [hx]
    by_cases h : x ∈ A <;> simp [h]
  have hlim : Tendsto u atTop (𝓝 v) := by
    have hcoe (n) : ⇑(u n - v) =ᵐ[volume] fun x => g n x - v x :=
      (Lp.coeFn_sub _ _).trans ((hg₂ n).coeFn_toLp.sub (EventuallyEq.rfl))
    have hh := tendsto_integral_of_dominated_convergence
      (F := fun n x => ((u n - v) x)^2) (f := fun _ => (0 : ℝ))
      (fun x => 4 * f x ^ 2) (fun n => (Lp.memLp (u n - v)).integrable_sq.1)
      (hf.integrable_sq.const_mul 4) (by
        intro n
        filter_upwards [hcoe n, hv'] with x hx hy
        rw [hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_le_sq.mpr (hl n x), sq_le_sq.mpr hy, sq_nonneg (g n x + v x)])
      (by
        filter_upwards [hv, ae_all_iff.mpr hcoe] with x hx hy
        apply tendsto_const_nhds.congr'
        filter_upwards [he x] with n hn
        rw [hy n, hn, hx, sub_self, zero_pow (by decide : 2 ≠ 0)])
    simp only [← L2.norm_sq_eq_integral_sq, integral_zero] at hh
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hh.sqrt
  apply weak_limit (T.continuous.continuousAt.tendsto.comp hlim)
  intro n
  have hgi : Integrable (g n) volume :=
    hi.abs.mono' (hg n).aestronglyMeasurable (Eventually.of_forall (hl n))
  refine (hw (hg n) hgi (hg₂ n) ht).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  rw [← integral_indicator ha]
  exact integral_mono hgi.abs (hi.abs.indicator ha) (hb n)

open EllipticPdes.Sobolev EllipticPdes.Classical

/-- For the Poisson adjoint the weak constant is independent of both
the input cutoff s and the output threshold 2t. -/
theorem poisson_weak_truncated (i j : Fin d) :
    ∃ (S : EucL2 d →L[ℝ] EucL2 d) (C : ℝ), ‖S‖ ≤ 1 ∧ 0 ≤ C ∧
      (∀ (f : EucL2 d) (φ : E → ℝ), IsTestFn Set.univ φ →
        -(∫ x, S f x * laplacianSum φ x) = ∫ x, f x * partialD i (partialD j φ) x) ∧
      ∀ {f : E → ℝ}, Continuous f → Integrable f volume → MemLp f 2 volume →
      ∀ (s t : ℝ), 0 < t → ∀ v : EucL2 d, ⇑v =ᵐ[volume] {x | s < |f x|}.indicator f →
        ENNReal.ofReal t * volume {x | 2 * t < |ContinuousLinearMap.adjoint S v x|} ≤
          ENNReal.ofReal C * ENNReal.ofReal (∫ x in {x | s < |f x|}, |f x|) := by
  obtain ⟨S, C, hs, hc, he, hw⟩ := poisson_weak i j
  exact ⟨S, C, hs, hc, he, fun {_} hcont hi hf s _ ht =>
    weak_truncate (ContinuousLinearMap.adjoint S) hw hcont hi hf s ht⟩

end EllipticPdes.Regularity
