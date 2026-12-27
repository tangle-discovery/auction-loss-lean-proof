import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Monotone.Union
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The exponential loss rate of the max-min auction: `ln(1/ε*_N) = N - O(1)`

This file formalizes the two-sided revenue loss bound and its logarithmic corollary.

Scope. This statement covers Theorem 1 and its Corollary: the model and `ε*_N` of Section 1, the
equal-revenue lower bound (Lemma 2, Lemma 3, Proposition L1, Theorem L2 and its closed form), the
mechanism `M_N` (its lead factor, monotonicity, threshold payments, incentives and revenue:
Lemmas 4 to 7 and Theorem 8) and the two-sided bound
`e^-N/(1-(N+1)e^-N) ≤ ε*_N ≤ e^(1+H_{N-1}) e^-N/(N-1)` for every `N ≥ 2`. It does not state
Lemma 1' (symmetrisation), Theorem 2 (`ε*_2 = 1`), Proposition 3 (standard mechanisms), Remark 1
(mechanisms tailored to `F`), the exactness remark on `M_N`, the limits of `e^N ε*_N` or the
programs of Section 9, so a proof of this file proves nothing about them.

The model (Section 1). A mechanism for `N` bidders is a pair `(q, t)` of measurable maps:
`q i v` is the probability that bidder `i` gets the object and `t i v` his expected payment at the
bid profile `v`. It is feasible, DSIC and ex-post IR on `[0,1]^N`. A value law `F` is a
probability measure on `[0,1]`, `Π(F)` the joint laws on `ℝ^N` whose `N` marginals are all `F`,
and the guarantee is `G(F) = inf_{π ∈ Π(F)} E_π[R]` with revenue `R = ∑ᵢ tᵢ`. The mechanism has
loss `ε ≥ 0` when `G(F) ≥ E_F[v] - ε E_F[1 - v]` for every `F`, that is, when every `π ∈ Π(F)`
has `E_π[R] ≥ E_F[v] - ε E_F[1 - v]`. Since `R ≤ 1` on the cube by IR, `E_π[R]` lies in
`[-∞, 1]`, and it is at least a finite number exactly when `R` is `π`-integrable, so `HasLoss`
asks for integrability with the inequality. `ε*_N` is the infimum of the losses.

The mechanism `M_N` (Section 4). Bidders are ranked by value, ties to the smaller index. It draws
`U` uniform on `(0, 1]` and a uniformly random priority order `σ` (smaller `σ i` is better). With
`m = m(U)` (`m = 2` on `(0, 2/N]`, `m` on `((m-1)/N, m/N]`): if `m = 2` or the lead event
`v_(1) - v_(2) ≥ ζ(U) (1 - v_(2))` holds, the top bidder wins; otherwise the bidder with the best
priority among the top `m - 1` wins. The winner pays his threshold `inf W_i`, where `W_i` is the
set of bids in `[0, 1]` with which he would win, `(U, σ)` and the other bids held fixed.
-/

noncomputable section

open MeasureTheory Finset

namespace MaxminRate

/-! ## The model (Section 1) -/

/-- A direct mechanism for `N` bidders: `q i v` is the probability that bidder `i` gets the object
and `t i v` his expected payment at the bid profile `v`. -/
structure Mechanism (N : ℕ) where
  q : Fin N → (Fin N → ℝ) → ℝ
  t : Fin N → (Fin N → ℝ) → ℝ

/-- The value cube `[0, 1]^N`. -/
def cube (N : ℕ) : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1

/-- The revenue `R(v) = ∑ᵢ tᵢ(v)`. -/
def Mechanism.rev {N : ℕ} (M : Mechanism N) (v : Fin N → ℝ) : ℝ := ∑ i, M.t i v

/-- The class of Section 1: measurable, feasible, DSIC and ex-post IR on `[0, 1]^N`. DSIC:
`vᵢ qᵢ(v) - tᵢ(v) ≥ vᵢ qᵢ(s, v₋ᵢ) - tᵢ(s, v₋ᵢ)` for every bid `s ∈ [0, 1]`; ex-post IR:
`vᵢ qᵢ(v) - tᵢ(v) ≥ 0`. -/
def Mechanism.Admissible {N : ℕ} (M : Mechanism N) : Prop :=
  (∀ i, Measurable (M.q i) ∧ Measurable (M.t i)) ∧
  (∀ v ∈ cube N, (∀ i, 0 ≤ M.q i v ∧ M.q i v ≤ 1) ∧ ∑ i, M.q i v ≤ 1) ∧
  (∀ v ∈ cube N, ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    v i * M.q i (Function.update v i s) - M.t i (Function.update v i s) ≤
      v i * M.q i v - M.t i v) ∧
  (∀ v ∈ cube N, ∀ i, 0 ≤ v i * M.q i v - M.t i v)

/-- A value law: a probability measure on `[0, 1]`. -/
def IsValueLaw (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧ F (Set.Icc 0 1)ᶜ = 0

/-- `π ∈ Π(F)`: a joint law of the `N` values all of whose marginals are `F`. -/
def IsCoupling {N : ℕ} (F : Measure ℝ) (π : Measure (Fin N → ℝ)) : Prop :=
  IsProbabilityMeasure π ∧ ∀ i, π.map (fun v => v i) = F

/-- The mechanism has loss `ε`: every value law `F` and every `π ∈ Π(F)` have
`E_π[R] ≥ E_F[v] - ε E_F[1 - v]`, with `R` integrable (see the header). -/
def Mechanism.HasLoss {N : ℕ} (M : Mechanism N) (ε : ℝ) : Prop :=
  ∀ F : Measure ℝ, IsValueLaw F → ∀ π : Measure (Fin N → ℝ), IsCoupling F π →
    Integrable M.rev π ∧ (∫ x, x ∂F) - ε * ∫ x, (1 - x) ∂F ≤ ∫ v, M.rev v ∂π

/-- `ε*_N`: the infimum of the losses `ε ≥ 0` of the mechanisms of Section 1. -/
def epsStar (N : ℕ) : ℝ :=
  sInf {ε | 0 ≤ ε ∧ ∃ M : Mechanism N, M.Admissible ∧ M.HasLoss ε}

/-! ## The lower bound (Sections 2 and 3) -/

/-- The equal-revenue law `F_x` on `[x, 1]`: the law of `min(1, x/W)` for `W` uniform on `(0, 1]`. -/
def eqRev (x : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).map fun w => min 1 (x / w)

/-- `Φ_N(x) = (x(1 + ln(1/x)) - 1 + (1-x)^N) / (1 - x(1 + ln(1/x)))`. -/
def Phi (N : ℕ) (x : ℝ) : ℝ :=
  (x * (1 + Real.log (1 / x)) - 1 + (1 - x) ^ N) / (1 - x * (1 + Real.log (1 / x)))

private lemma unitLaw_ae {F : Measure ℝ} (hF : IsValueLaw F) :
    ∀ᵐ v ∂F, v ∈ Set.Icc (0 : ℝ) 1 := hF.2

private lemma unitLaw_int {F : Measure ℝ} (hF : IsValueLaw F) :
    Integrable (fun v : ℝ => v) F := by
  let := hF.1
  apply (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [unitLaw_ae hF] with v hv
  simpa [Real.norm_eq_abs, abs_of_nonneg hv.1] using hv.2

/-- The three facts of Section 3 about `F_x` for `0 < x < 1`: it is a value law with
`P(V ≥ p) = min(1, x/p)` for `p ∈ (0, 1]`, `P(V = 1) = x`, `sup_p p P(V ≥ p) = x` (attained) and
`E[V] = x (1 + ln(1/x))`. -/
theorem eqRev_facts (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    IsValueLaw (eqRev x) ∧
      (∀ p ∈ Set.Ioc (0 : ℝ) 1, (eqRev x (Set.Ici p)).toReal = min 1 (x / p)) ∧
      (eqRev x {1}).toReal = x ∧
      IsGreatest {y | ∃ p ∈ Set.Icc (0 : ℝ) 1, y = p * (eqRev x (Set.Ici p)).toReal} x ∧
      ∫ v, v ∂(eqRev x) = x * (1 + Real.log (1 / x)) := by
  let f := fun w : ℝ => min 1 (x / w)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hs (w : ℝ) (hw : 0 < w) : f w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hx0.le hw.le), min_le_left ..⟩
  have hmeasure (s : Set ℝ) (hm : MeasurableSet s) :
      eqRev x s = volume ((f ⁻¹' s) ∩ Set.Ioc 0 1) := by
    rw [eqRev, Measure.map_apply hf hm, Measure.restrict_apply (hf hm)]
  have h1 : IsValueLaw (eqRev x) := by
    constructor
    · constructor
      simp [hmeasure _ MeasurableSet.univ, Real.volume_Ioc]
    · rw [hmeasure _ measurableSet_Icc.compl]
      convert measure_empty (μ := (volume : Measure ℝ)) using 2
      exact Set.eq_empty_iff_forall_notMem.mpr fun w h => h.1 (hs w h.2.1)
  have htail (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
      (eqRev x (Set.Ici p)).toReal = min 1 (x / p) := by
    rw [hmeasure _ measurableSet_Ici]
    have heq : (f ⁻¹' Set.Ici p) ∩ Set.Ioc 0 1 = Set.Ioc 0 (min 1 (x/p)) := by
      ext w
      change (p ≤ min 1 (x / w) ∧ 0 < w ∧ w ≤ 1) ↔ (0 < w ∧ w ≤ min 1 (x / p))
      constructor
      · rintro ⟨h,hpos,hw⟩
        exact ⟨hpos, le_min hw ((le_div_iff₀ hp.1).2 (by
          simpa [mul_comm] using (le_div_iff₀ hpos).1 (le_min_iff.mp h).2))⟩
      · rintro ⟨hw,h⟩
        exact ⟨le_min hp.2 ((le_div_iff₀ hw).2 (by
          simpa [mul_comm] using (le_div_iff₀ hp.1).1 (le_min_iff.mp h).2)), hw,
          (le_min_iff.mp h).1⟩
    rw [heq, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min zero_le_one
      (div_nonneg hx0.le hp.1.le))]
  refine ⟨h1, htail, ?_, ?_, ?_⟩
  · have hpre : f ⁻¹' ({1} : Set ℝ) = f ⁻¹' Set.Ici 1 := by
      ext w
      exact (show f w = 1 ↔ 1 ≤ f w from ⟨fun h => h.ge, fun h => le_antisymm (min_le_left ..) h⟩)
    have ht := htail 1 ⟨zero_lt_one, le_rfl⟩
    rw [hmeasure _ measurableSet_Ici] at ht
    simpa [hmeasure _ (measurableSet_singleton _), hpre, min_eq_right hx1.le] using ht
  · constructor
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [htail 1 ⟨zero_lt_one, le_rfl⟩, min_eq_right hx1.le]
    · rintro y ⟨p, hp, rfl⟩
      rcases hp.1.eq_or_lt with h | h
      · simp [← h, hx0.le]
      · rw [htail p ⟨h, hp.2⟩]
        calc p * min 1 (x / p) ≤ p * (x / p) := by gcongr; exact min_le_right ..
             _ = x := by field_simp
  · change (∫ v, v ∂(volume.restrict (Set.Ioc 0 1)).map f) = _
    rw [integral_map (f := fun v : ℝ => v) hf.aemeasurable (by fun_prop)]
    have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      apply (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hf.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      have h := hs w (lt_of_le_of_lt ha hw.1)
      simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 x le_rfl hx0.le)
        (hint x 1 hx0.le hx1.le)]
    have hfirst : (∫ w in 0..x, f w) = ∫ _ : ℝ in 0..x, (1:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx0.le
      intro w hw
      exact min_eq_left ((one_le_div hw.1).2 hw.2.le)
    have hlast : (∫ w in x..1, f w) = ∫ w in x..1, x * w⁻¹ := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx1.le
      intro w hw
      simpa [f, div_eq_mul_inv] using (min_eq_right ((div_le_one (hx0.trans hw.1)).2 hw.1.le) :
        min 1 (x / w) = _)
    rw [hfirst, hlast, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hx0 zero_lt_one]
    simp
    ring

/-- Integrate a one-dimensional incentive inequality by bisecting each interval.
The endpoint error on a partition is at most its mesh times the total change in payment. -/
private lemma integral_of_supporting_line {a b : ℝ} (hab : a ≤ b) (p g : ℝ → ℝ)
    (hs : ∀ u ∈ Set.Icc a b, ∀ w ∈ Set.Icc a b, (w-u)*p w ≤ g u-g w) :
    (∫ w in a..b, p w) ≤ g a - g b := by
  have hm : AntitoneOn p (Set.Icc a b) := by
    intro u hu w hw huw
    rcases huw.eq_or_lt with rfl | h
    · rfl
    · exact le_of_mul_le_mul_left (a := w-u) (by linarith [hs u hu w hw, hs w hw u hu] :
          (w-u)*p w ≤ (w-u)*p u) (sub_pos.mpr h)
  have hint {u w : ℝ} (hu : a ≤ u) (huw : u ≤ w) (hw : w ≤ b) :
      IntervalIntegrable p volume u w := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le huw]
    exact hm.mono (Set.Icc_subset_Icc hu hw)
  have hmesh (n : ℕ) : ∀ u w : ℝ, a ≤ u → u ≤ w → w ≤ b →
      (∫ t in u..w, p t) ≤ g u-g w + ((1/2 : ℝ)^n)*(w-u)*(p u-p w) := by
    induction n with
    | zero =>
      intro u w hu huw hw
      have hbu : u ∈ Set.Icc a b := ⟨hu, huw.trans hw⟩
      have hbw : w ∈ Set.Icc a b := ⟨hu.trans huw, hw⟩
      have h := intervalIntegral.integral_mono_on huw (hint hu huw hw)
        (intervalIntegrable_const (c := p u)) (fun t ht =>
          hm hbu ⟨hu.trans ht.1,ht.2.trans hw⟩ ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      simp only [pow_zero, one_mul]
      nlinarith [hs u hbu w hbw]
    | succ n ih =>
      intro u w hu huw hw
      let m := (u+w)/2
      have hum : u ≤ m := by dsimp [m]; linarith
      have hmw : m ≤ w := by dsimp [m]; linarith
      have h1 := ih u m hu hum (hmw.trans hw)
      have h2 := ih m w (hu.trans hum) hmw hw
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint hu hum (hmw.trans hw))
        (hint (hu.trans hum) hmw hw), pow_succ]
      dsimp [m] at *
      linarith
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mul_const (b-a)).mul_const (p a-p b) |>.const_add (g a-g b)
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds hl
    (fun n => hmesh n a b le_rfl hab le_rfl)

/-- One bidder's equal-revenue bound with all opponents fixed. At reciprocal quantile w,
DSIC supplies a supporting line of slope minus the payment for the scaled utility. -/
private lemma one_bidder_bound (x : ℝ) (hx : 0 < x) (hx1 : x < 1) (q t : ℝ → ℝ)
    (ht : Measurable t)
    (hic : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc (0:ℝ) 1,
      s*q r - t r ≤ s*q s - t s)
    (hir : 0 ≤ x*q x-t x) : (∫ v, t v ∂eqRev x) ≤ x*q 1 := by
  let p := fun w : ℝ => t (x/w)
  let g := fun w : ℝ => x*q (x/w) - w*p w
  have hs {u : ℝ} (hu : u ∈ Set.Icc x 1) : x/u ∈ Set.Icc (0:ℝ) 1 := by
    have hp := hx.trans_le hu.1
    exact ⟨div_nonneg hx.le hp.le, (div_le_one hp).2 hu.1⟩
  have hsup (u : ℝ) (hu : u ∈ Set.Icc x 1) (w : ℝ) (hw : w ∈ Set.Icc x 1) :
      (w-u)*p w ≤ g u-g w := by
    have h := mul_le_mul_of_nonneg_left (hic _ (hs hu) _ (hs hw)) (hx.trans_le hu.1).le
    have he : u*(x/u) = x := by field_simp [(hx.trans_le hu.1).ne']
    simp only [mul_sub, ← mul_assoc, he] at h
    dsimp [g,p]
    nlinarith
  have h := integral_of_supporting_line hx1.le p g hsup
  have hf : Measurable (fun w : ℝ => min 1 (x/w)) := by fun_prop
  rw [eqRev, integral_map hf.aemeasurable ht.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  let f := fun w : ℝ => t (min 1 (x/w))
  have hleft (w : ℝ) (hw : w ∈ Set.Ioc 0 x) : f w = t 1 := by
    simp [f, min_eq_left ((one_le_div hw.1).2 hw.2)]
  have hright (w : ℝ) (hw : w ∈ Set.Ioc x 1) : f w = p w := by
    simp [f, p, min_eq_right ((div_le_one (hx.trans hw.1)).2 hw.1.le)]
  have hintL : IntervalIntegrable f volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact (integrableOn_congr_fun (fun w hw => hleft w hw) measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  have hintR : IntervalIntegrable f volume x 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx1.le]
    apply (integrableOn_congr_fun (fun w hw => hright w hw) measurableSet_Ioc).2
    have hmon : AntitoneOn p (Set.Icc x 1) := by
      intro u hu w hw huw
      rcases huw.eq_or_lt with rfl | hlt
      · rfl
      · apply le_of_mul_le_mul_left (a := w-u) _ (sub_pos.mpr hlt)
        linarith [hsup u hu w hw, hsup w hw u hu]
    exact (hmon.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  change (∫ w in 0..1, f w) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR,
    intervalIntegral.integral_congr_Ioo_of_le hx.le (fun w hw => hleft w ⟨hw.1, hw.2.le⟩),
    intervalIntegral.integral_congr_Ioo_of_le hx1.le (fun w hw => hright w ⟨hw.1, hw.2.le⟩),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  simp only [g, p, div_self hx.ne', div_one, one_mul] at h
  linarith

private lemma coupling_cube {N : ℕ} {F : Measure ℝ} {π : Measure (Fin N → ℝ)}
    (hF : IsValueLaw F) (hπ : IsCoupling F π) : ∀ᵐ v ∂π, v ∈ cube N := by
  have he (i : Fin N) : ∀ᵐ v ∂π, v i ∈ Set.Icc (0:ℝ) 1 := by
    have ha := unitLaw_ae hF
    rw [← hπ.2 i] at ha
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).1 ha
  exact (ae_all_iff.2 he).mono fun v hv i _ => hv i

private lemma prod_coupling (F : Measure ℝ) [IsProbabilityMeasure F] (n : ℕ) :
    IsCoupling F (Measure.pi fun _ : Fin n => F) :=
  ⟨inferInstance, fun i => (measurePreserving_eval (fun _ : Fin n => F) i).map_eq⟩

private lemma payment_le_one {N : ℕ} {M : Mechanism N} (hM : M.Admissible)
    {v : Fin N → ℝ} (hv : v ∈ cube N) (i : Fin N) : M.t i v ≤ 1 := by
  have hq := ((hM.2.1 v hv).1 i)
  have h := hM.2.2.2 v hv i
  have hv' := hv i (Set.mem_univ i)
  exact (sub_nonneg.mp h).trans ((mul_le_mul_of_nonneg_right hv'.2 hq.1).trans (by simpa using hq.2))

private lemma payment_integrable {N : ℕ} {M : Mechanism N} (hM : M.Admissible)
    {π : Measure (Fin N → ℝ)} [IsFiniteMeasure π] (hπ : ∀ᵐ v ∂π, v ∈ cube N)
    (h : Integrable M.rev π) (i : Fin N) : Integrable (M.t i) π := by
  apply (h.norm.add (integrable_const ((N:ℝ)+1))).mono' (hM.1 i).2.aestronglyMeasurable
  filter_upwards [hπ] with v hv
  have hsum := single_le_sum (s := (univ : Finset (Fin N)))
    (f := fun j => 1-M.t j v) (fun j _ => sub_nonneg.mpr (payment_le_one hM hv j)) (mem_univ i)
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  simp only [Pi.add_apply, Real.norm_eq_abs]
  apply abs_le.mpr
  have hrev : M.rev v = ∑ j, M.t j v := rfl
  constructor <;> linarith [le_abs_self (M.rev v), neg_le_abs (M.rev v), payment_le_one hM hv i,
    abs_nonneg (M.rev v), Nat.cast_nonneg (α := ℝ) N]

private lemma pi_int_one {n : ℕ} (M : Mechanism (n+1)) (hM : M.Admissible)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) (i : Fin (n+1))
    (ht : Integrable (M.t i) (Measure.pi fun _ : Fin (n+1) => eqRev x)) :
    (∫ v, M.t i v ∂(Measure.pi fun _ : Fin (n+1) => eqRev x)) ≤
      ∫ v, (if v i = 1 then M.q i v else 0) ∂(Measure.pi fun _ : Fin (n+1) => eqRev x) := by
  classical
  obtain ⟨hF, _, hatom, _, _⟩ := eqRev_facts x hx hx1
  let F := eqRev x
  let : IsProbabilityMeasure F := hF.1
  let μ := Measure.pi fun _ : Fin n => F
  let π := Measure.pi fun _ : Fin (n+1) => F
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have he : MeasurePreserving e (F.prod μ) π :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => F) i).symm _
  let Q := fun v : Fin (n+1) → ℝ => if v i = 1 then M.q i v else 0
  have hQ : Integrable Q π := by
    apply (integrable_const (1:ℝ)).mono' ((hM.1 i).1.ite
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const) measurable_const).aestronglyMeasurable
    filter_upwards [coupling_cube hF (prod_coupling F (n+1))] with v hv
    have hq := (hM.2.1 v hv).1 i
    dsimp [Q]
    split <;> simp_all [abs_of_nonneg]
  have h1 := he.integrable_comp_of_integrable ht
  have h2 := he.integrable_comp_of_integrable hQ
  change (∫ v, M.t i v ∂π) ≤ ∫ v, Q v ∂π
  rw [← he.integral_comp' (M.t i), ← he.integral_comp' Q, integral_prod_symm (fun z => M.t i (e z)) h1,
    integral_prod_symm (fun z => Q (e z)) h2]
  apply integral_mono_ae h1.integral_prod_right h2.integral_prod_right
  filter_upwards [coupling_cube hF (prod_coupling F n)] with z hz
  let V := fun s : ℝ => i.insertNth (α := fun _ => ℝ) s z
  have hc (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : V s ∈ cube (n+1) := by
    apply Set.mem_univ_pi.mpr
    refine i.forall_iff_succAbove.2 ⟨?_, fun k => ?_⟩
    · simpa [V] using hs
    · simpa [V] using hz k (Set.mem_univ k)
  have hm : Measurable V := by
    change Measurable (fun s => e (s,z))
    exact e.measurable.comp (measurable_id.prodMk measurable_const)
  have hslice := one_bidder_bound x hx hx1 (fun s => M.q i (V s)) (fun s => M.t i (V s))
    ((hM.1 i).2.comp hm) (fun s hs r hr => by
      simpa only [V, Fin.insertNth_apply_same, Fin.update_insertNth] using hM.2.2.1 (V s) (hc s hs) i r hr)
    (by simpa only [V, Fin.insertNth_apply_same] using hM.2.2.2 (V x) (hc x ⟨hx.le,hx1.le⟩) i)
  change (∫ s, M.t i (V s) ∂F) ≤ ∫ s, Q (V s) ∂F
  apply hslice.trans_eq
  have hfun : (fun s => Q (V s)) = ({1} : Set ℝ).indicator (fun _ => M.q i (V 1)) := by
    funext s
    by_cases hs : s=1 <;> simp [hs,Q,V,Set.indicator]
  rw [hfun, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]
  exact congrArg (· * _) hatom.symm

/-- Proposition L1: under independent values with law `F_x`, no mechanism of the class earns more
than `1 - (1-x)^N ≤ N x`. -/
theorem revenue_le_of_eqRev (N : ℕ) (M : Mechanism N) (hM : M.Admissible) (x : ℝ) (hx0 : 0 < x)
    (hx1 : x < 1) :
    ∫ v, M.rev v ∂(Measure.pi fun _ : Fin N => eqRev x) ≤ 1 - (1 - x) ^ N ∧
      1 - (1 - x) ^ N ≤ N * x := by
  classical
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ -x) N
  have hnon : 0 ≤ 1-(1-x)^N := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  refine ⟨?_, by simp only [sub_eq_add_neg] at *; nlinarith⟩
  obtain _ | n := N
  · simp [Mechanism.rev]
  obtain ⟨hF, _, hatom, _, _⟩ := eqRev_facts x hx0 hx1
  let F := eqRev x
  let : IsProbabilityMeasure F := hF.1
  let π := Measure.pi fun _ : Fin (n+1) => F
  have hc := coupling_cube hF (prod_coupling F (n+1))
  by_cases h : Integrable M.rev π
  swap
  · rw [integral_undef h]
    exact hnon
  have ht := payment_integrable hM hc h
  let Q := fun (i : Fin (n+1)) (v : Fin (n+1) → ℝ) => if v i = 1 then M.q i v else 0
  have hQ (i) : Integrable (Q i) π := by
    apply (integrable_const (1:ℝ)).mono' ((hM.1 i).1.ite
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const) measurable_const).aestronglyMeasurable
    filter_upwards [hc] with v hv
    have hq := (hM.2.1 v hv).1 i
    dsimp [Q]
    split <;> simp_all [abs_of_nonneg]
  let A := Set.univ.pi (fun _ : Fin (n+1) => ({1} : Set ℝ)ᶜ)
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun i => (measurableSet_singleton _).compl
  calc (∫ v, M.rev v ∂π) = ∑ i, ∫ v, M.t i v ∂π := integral_finsetSum _ (fun i _ => ht i)
       _ ≤ ∑ i, ∫ v, Q i v ∂π := sum_le_sum fun i _ => pi_int_one M hM x hx0 hx1 i (ht i)
       _ = ∫ v, ∑ i, Q i v ∂π := (integral_finsetSum _ (fun i _ => hQ i)).symm
       _ ≤ ∫ v, Aᶜ.indicator (fun _ => (1:ℝ)) v ∂π := by
         apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hQ i))
           ((integrable_const _).indicator hA.compl)
         filter_upwards [hc] with v hv
         by_cases ha : v ∈ A
         · have hne (i : Fin (n+1)) : v i ≠ 1 := ha i (Set.mem_univ i)
           simp [Q, hne, ha]
         · rw [Set.indicator_of_mem ha]
           apply le_trans (sum_le_sum fun i _ => ?_) (hM.2.1 v hv).2
           dsimp [Q]
           split <;> simp_all [(hM.2.1 v hv).1 i]
       _ = 1 - (1-x)^(n+1) := by
         rw [integral_indicator_const _ hA.compl, smul_eq_mul, mul_one,
           measureReal_compl hA, probReal_univ]
         congr 1
         simp only [Measure.real, π, A, Measure.pi_pi, prod_const, ENNReal.toReal_pow,
           card_univ, Fintype.card_fin]
         congr 1
         change F.real {1}ᶜ = 1-x
         rw [measureReal_compl (measurableSet_singleton _), probReal_univ]
         exact congrArg (1-·) hatom

/-- Theorem L2: a mechanism of the class with loss `ε` has `ε ≥ Φ_N(x)` for every `x ∈ (0, 1)`. -/
theorem loss_ge_Phi (N : ℕ) (hN : 2 ≤ N) (M : Mechanism N) (hM : M.Admissible) (ε : ℝ)
    (hε : M.HasLoss ε) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : Phi N x ≤ ε := by
  obtain ⟨hF, _, _, _, hmean⟩ := eqRev_facts x hx0 hx1
  let := hF.1
  let π := Measure.pi fun _ : Fin N => eqRev x
  have hπ : IsCoupling (eqRev x) π := ⟨inferInstance, fun i =>
    (measurePreserving_eval (fun _ : Fin N => eqRev x) i).map_eq⟩
  have hb := (hε _ hF _ hπ).2.trans (revenue_le_of_eqRev N M hM x hx0 hx1).1
  rw [integral_sub (integrable_const _) (unitLaw_int hF), integral_const, probReal_univ,
    one_smul, hmean] at hb
  have hrec : 1 < 1 / x := (one_lt_div hx0).2 hx1
  have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1/x) hrec.ne'
  have hprod := mul_lt_mul_of_pos_left hlog hx0
  have heq : x * (1 / x) = 1 := by field_simp
  apply (div_le_iff₀ (by nlinarith : 0 < 1 - x * (1 + Real.log (1/x)))).2
  nlinarith

/-- Theorem L2 (a), the closed form at `x = e^-N`: `1 - (N+1)e^-N ∈ (0, 1)` and
`e^-N < e^-N/(1 - (N+1)e^-N) ≤ Φ_N(e^-N)`. -/
theorem Phi_exp_neg (N : ℕ) (hN : 2 ≤ N) :
    0 < 1 - (N + 1) * Real.exp (-N) ∧ 1 - (N + 1) * Real.exp (-N) < 1 ∧
      Real.exp (-N) < Real.exp (-N) / (1 - (N + 1) * Real.exp (-N)) ∧
      Real.exp (-N) / (1 - (N + 1) * Real.exp (-N)) ≤ Phi N (Real.exp (-N)) := by
  have h : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have he := Real.exp_pos (-(N : ℝ))
  have hx := Real.add_one_lt_exp (ne_of_gt h)
  have hd : 0 < 1 - ((N : ℝ) + 1) * Real.exp (-N) := by
    rw [sub_pos, Real.exp_neg, mul_inv_lt_iff₀] <;> first | positivity | linarith
  have hd' : 1 - ((N : ℝ) + 1) * Real.exp (-N) < 1 := by nlinarith
  refine ⟨hd, hd', (lt_div_iff₀ hd).2 ?_, ?_⟩
  · nlinarith [mul_pos he (sub_pos.mpr hd')]
  · have hx1 : Real.exp (-(N : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ -Real.exp (-(N : ℝ))) N
    unfold Phi
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp,
      add_comm (1 : ℝ) (N : ℝ), mul_comm (Real.exp _) ((N : ℝ) + 1)]
    apply (div_le_div_iff_of_pos_right hd).2
    simp only [sub_eq_add_neg] at *
    nlinarith

/-! ## The mechanism `M_N` (Section 4) -/

/-- `H_n = 1 + 1/2 + ⋯ + 1/n`. -/
def H (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)

/-- `c_m = (m-2)/(m-1)`. -/
def c (m : ℕ) : ℝ := ((m : ℝ) - 2) / ((m : ℝ) - 1)

/-- `Λ_N = ∑_{m=3}^N c_m`. -/
def Lambda (N : ℕ) : ℝ := ∑ m ∈ Finset.Icc 3 N, c m

/-- The loss of `M_N`, `ε_N = e^(-Λ_N)/(N-1)`. -/
def epsN (N : ℕ) : ℝ := Real.exp (-Lambda N) / ((N : ℝ) - 1)

/-- `m(U)`: `2` for `U ∈ (0, 2/N]` and `m` for `U ∈ ((m-1)/N, m/N]`, `3 ≤ m ≤ N`. -/
def mIdx (N : ℕ) (U : ℝ) : ℕ := max 2 ⌈(N : ℝ) * U⌉₊

/-- The formula of the lead factor on the interval `I_m`: `exp(-∑_{k=m+1}^N c_k - c_m (m - N U))`. -/
def zetaPiece (N m : ℕ) (U : ℝ) : ℝ :=
  Real.exp (-(∑ k ∈ Finset.Ioc m N, c k) - c m * ((m : ℝ) - N * U))

/-- The lead factor `ζ(U)`, used for `U ∈ (2/N, 1]`. -/
def zeta (N : ℕ) (U : ℝ) : ℝ := zetaPiece N (mIdx N U) U

open Classical in
/-- The number of bidders ranked above `i` at `v`: those with a higher value, or the same value
and a smaller index. The top bidder has rank `0`. -/
def rank {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : ℕ :=
  (univ.filter fun j => v i < v j ∨ (v j = v i ∧ j < i)).card

/-- `v_(k+1)`, the value of the bidder of rank `k`: `vOrd v 0 = v_(1)` is the highest value and
`vOrd v 1 = v_(2)` the second highest. -/
def vOrd {N : ℕ} (v : Fin N → ℝ) (k : ℕ) : ℝ := ∑ i, if rank v i = k then v i else 0

/-- `mean(v) = (v₁ + ⋯ + v_N)/N`. -/
def mean {N : ℕ} (v : Fin N → ℝ) : ℝ := (∑ i, v i) / N

/-- The lead event `L`: `v_(1) - v_(2) ≥ ζ(U) (1 - v_(2))`. -/
def Lead {N : ℕ} (v : Fin N → ℝ) (U : ℝ) : Prop :=
  zeta N U * (1 - vOrd v 1) ≤ vOrd v 0 - vOrd v 1

open Classical in
/-- The winner rule of `M_N` at the realisation `(U, σ)`: the top bidder if `m(U) = 2` or the
lead event holds; otherwise the bidder with the best priority (least `σ`) among the top `m - 1`. -/
def Wins {N : ℕ} (v : Fin N → ℝ) (U : ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : Prop :=
  if mIdx N U = 2 ∨ Lead v U then rank v i = 0
  else rank v i < mIdx N U - 1 ∧ ∀ j, rank v j < mIdx N U - 1 → σ i ≤ σ j

/-- `W_i`: the bids `s ∈ [0, 1]` with which bidder `i` would win, `(U, σ)` and `v₋ᵢ` fixed. -/
def winSet {N : ℕ} (v : Fin N → ℝ) (U : ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : Set ℝ :=
  {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ Wins (Function.update v i s) U σ i}

open Classical in
/-- The payment at the realisation: the winner pays his threshold `inf W_i`, nobody else pays. -/
def pay {N : ℕ} (v : Fin N → ℝ) (U : ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℝ :=
  if Wins v U σ i then sInf (winSet v U σ i) else 0

open Classical in
/-- `M_N` as a mechanism of Section 1: `qᵢ(v) = P_{U,σ}(i wins at v)` and
`tᵢ(v) = E_{U,σ}[pᵢ 1{i wins at v}]`, `U` uniform on `(0, 1]` and `σ` uniform. -/
def MN (N : ℕ) : Mechanism N where
  q i v := ∫ U in Set.Ioc (0 : ℝ) 1,
    (∑ σ : Equiv.Perm (Fin N), if Wins v U σ i then (1 : ℝ) else 0) / (N.factorial : ℝ)
  t i v := ∫ U in Set.Ioc (0 : ℝ) 1,
    (∑ σ : Equiv.Perm (Fin N), pay v U σ i) / (N.factorial : ℝ)

/-- `ρ(v, U)`: the expectation over `σ` of the winner's payment. -/
def rho {N : ℕ} (v : Fin N → ℝ) (U : ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N), ∑ i, pay v U σ i) / (N.factorial : ℝ)

/-- `Λ_N = N - 1 - H_{N-1}`. -/
theorem Lambda_eq (N : ℕ) (hN : 2 ≤ N) : Lambda N = N - 1 - H (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Lambda, H, Finset.Icc_eq_empty_of_lt, Finset.Icc_self]
  | succ n hn ih =>
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hH : H n = H (n - 1) + 1 / (n : ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp only [H, Nat.succ_sub_one, sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hL : Lambda (n+1) = Lambda n + c (n+1) := by
      simp only [Lambda, sum_Icc_succ_top (by omega : 3 ≤ n + 1)]
    rw [hL, ih, Nat.succ_sub_one, hH]
    simp only [c, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    ring

private lemma castN_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < N := by
  exact_mod_cast (by omega : 0 < N)

private lemma idx_two {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu : u ≤ 2 / N) :
    mIdx N u = 2 := by
  apply max_eq_left
  apply Nat.ceil_le.2
  simpa [mul_comm] using (le_div_iff₀ (castN_pos hN)).1 hu

private lemma idx_piece {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Set.Ioc (((m : ℝ)-1)/N) (m/N)) : mIdx N u = m := by
  have he : ⌈(N : ℝ) * u⌉₊ = m := by
    apply (Nat.ceil_eq_iff (by omega)).2
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    simpa only [mul_comm (N : ℝ)] using
      And.intro ((div_lt_iff₀ (castN_pos hN)).1 hu.1) ((le_div_iff₀ (castN_pos hN)).1 hu.2)
  simp [mIdx, he, hm]

private lemma idx_end {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m) :
    mIdx N (m/N) = m := by
  apply idx_piece hN hm
  exact ⟨(div_lt_div_iff_of_pos_right (castN_pos hN)).2 (by linarith), le_rfl⟩

private lemma piece_join {N m : ℕ} (hN : 2 ≤ N) (hm : m < N) :
    zetaPiece N m (m/N) = zetaPiece N (m+1) (m/N) := by
  have hsum : ∑ k ∈ Finset.Ioc m N, c k = c (m+1) + ∑ k ∈ Finset.Ioc (m+1) N, c k := by
    rw [← Finset.insert_Ioc_succ_left_eq_Ioc hm, sum_insert] <;> simp
  simp only [zetaPiece, hsum, Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp [(castN_pos hN).ne']
  ring

private lemma zeta_on_closed {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m) (hmN : m < N)
    {u : ℝ} (hu : u ∈ Set.Icc ((m : ℝ)/N) (((m+1:ℕ):ℝ)/N)) :
    zeta N u = zetaPiece N (m+1) u := by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h, zeta, idx_end hN hm]
    exact piece_join hN hmN
  · unfold zeta
    rw [idx_piece hN (show 2 ≤ m+1 by omega) ⟨by simpa using h, hu.2⟩]

private lemma piece_deriv (N m : ℕ) (u : ℝ) :
    HasDerivAt (zetaPiece N m) ((N : ℝ) * c m * zetaPiece N m u) u := by
  unfold zetaPiece
  convert! ((hasDerivAt_const u (-(∑ k ∈ Finset.Ioc m N, c k))).sub
    (((hasDerivAt_const u (m : ℝ)).sub ((hasDerivAt_id u).const_mul (N : ℝ))).const_mul
      (c m))).exp using 1
  simp [id]
  ring

private lemma zeta_start {N : ℕ} (hN : 2 ≤ N) : zeta N (2/N) = Real.exp (-Lambda N) := by
  rw [zeta, idx_two hN le_rfl]
  have hs : Finset.Ioc 2 N = Finset.Icc 3 N := by ext; simp; omega
  simp [zetaPiece, c, hs, Lambda]

private lemma zeta_end {N : ℕ} (hN : 2 ≤ N) : zeta N 1 = 1 := by
  have he := idx_end hN (m := N) hN
  rw [div_self (castN_pos hN).ne'] at he
  simp [zeta, he, zetaPiece]

private lemma zeta_strict {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    StrictMonoOn (zeta N) (Set.Icc (2 / N) ((k : ℝ) / N)) := by
  have hN := hk.trans hkN
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkN' : k < N := by omega
    have hleft : (2 : ℝ)/N ≤ (k:ℝ)/N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hk) (castN_pos hN).le
    have hinc : (k:ℝ)/N ≤ ((k+1:ℕ):ℝ)/N :=
      div_le_div_of_nonneg_right (by simp) (castN_pos hN).le
    rw [← Set.Icc_union_Icc_eq_Icc hleft hinc]
    have hprev := ih (by omega)
    apply hprev.union _ (isGreatest_Icc hleft) (isLeast_Icc hinc)
    have hpos : 0 < c (k+1) := by
      have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [c, Nat.cast_add, Nat.cast_one]
      apply div_pos <;> linarith
    intro u hu v hv huv
    rw [zeta_on_closed hN hk hkN' hu, zeta_on_closed hN hk hkN' hv]
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos hpos (mul_pos (castN_pos hN) (sub_pos.mpr huv))]

/-- The intervals and the lead factor, (Z1) to (Z3): `m(U)` indexes the intervals; on `I_m` the
lead factor is its piece, with derivative `N c_m ζ`; the pieces match at the interval ends
(`U = m/N` is in `I_m` and both formulas give `exp(-∑_{k>m} c_k)` there); `ζ(1) = 1`; the piece
on `I_3` tends to `e^(-Λ_N)` at `2/N`; and `ζ` increases strictly on `(2/N, 1]` with values in
`(e^(-Λ_N), 1]`. -/
theorem zeta_pieces (N : ℕ) (hN : 3 ≤ N) :
    (∀ U ∈ Set.Ioc (0 : ℝ) (2 / N), mIdx N U = 2) ∧
      (∀ m, 3 ≤ m → m ≤ N → ∀ U ∈ Set.Ioc (((m : ℝ) - 1) / N) (m / N), mIdx N U = m) ∧
      (∀ m, 3 ≤ m → m ≤ N → ∀ U ∈ Set.Ioo (((m : ℝ) - 1) / N) (m / N),
        HasDerivAt (zeta N) (N * c m * zeta N U) U) ∧
      (∀ m, 3 ≤ m → m < N → zetaPiece N m (m / N) = zetaPiece N (m + 1) (m / N)) ∧
      zeta N 1 = 1 ∧
      zetaPiece N 3 (2 / N) = Real.exp (-Lambda N) ∧
      StrictMonoOn (zeta N) (Set.Ioc (2 / N) 1) ∧
      ∀ U ∈ Set.Ioc ((2 : ℝ) / N) 1, Real.exp (-Lambda N) < zeta N U ∧ zeta N U ≤ 1 := by
  have hn : 2 ≤ N := by omega
  have hp := castN_pos hn
  have hstrict := zeta_strict hn (le_refl N)
  rw [div_self hp.ne'] at hstrict
  refine ⟨fun _ hu => idx_two hn hu.2, fun m hm _ _ hu => idx_piece hn (by omega) hu,
    ?_, fun _ _ hm => piece_join hn hm, zeta_end hn, ?_,
    hstrict.mono Set.Ioc_subset_Icc_self, ?_⟩
  · intro m hm _ u hu
    have heq : zeta N =ᶠ[nhds u] zetaPiece N m := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hu] with y hy
      simp [zeta, idx_piece hn (by omega : 2 ≤ m) ⟨hy.1,hy.2.le⟩]
    rw [heq.eq_of_nhds]
    exact (piece_deriv N m u).congr_of_eventuallyEq heq
  · rw [← zeta_start hn]
    exact (zeta_on_closed hn (by decide : 2 ≤ 2) (by omega) ⟨by simp, by
      push_cast
      apply div_le_div_of_nonneg_right _ hp.le
      norm_num⟩).symm
  · intro u hu
    have h2 : (2 : ℝ)/N ≤ 1 := (hu.1.trans_le hu.2).le
    rw [← zeta_start hn, ← zeta_end hn]
    exact ⟨hstrict ⟨le_rfl,h2⟩ ⟨hu.1.le,hu.2⟩ hu.1,
      hstrict.monotoneOn ⟨hu.1.le,hu.2⟩ ⟨h2,le_rfl⟩ hu.2⟩

/-! ## Incentives (Section 5) -/

private def ahead {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) : Prop :=
  v j < v i ∨ (v i = v j ∧ i < j)

private lemma ahead_irrefl {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : ¬ahead v i i := by
  simp [ahead]

private lemma ahead_trans {N : ℕ} {v : Fin N → ℝ} {i j k} (h : ahead v i j) (h' : ahead v j k) :
    ahead v i k := by unfold ahead at *; grind

private lemma ahead_or {N : ℕ} (v : Fin N → ℝ) {i j} (h : i ≠ j) : ahead v i j ∨ ahead v j i := by
  unfold ahead; grind

private lemma rank_lt_of_ahead {N : ℕ} {v : Fin N → ℝ} {i j} (h : ahead v i j) :
    rank v i < rank v j := by
  classical
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).2 ?_
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ k, ahead_trans (mem_filter.mp hk).2 h⟩
  · exact ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, fun hi => ahead_irrefl v i (mem_filter.mp hi).2⟩

private lemma ahead_iff {N : ℕ} {v : Fin N → ℝ} {i j} :
    ahead v i j ↔ rank v i < rank v j := by
  refine ⟨rank_lt_of_ahead, fun h => ?_⟩
  exact (ahead_or v (show i ≠ j by rintro rfl; omega)).resolve_right
    (fun h' => h.not_ge (rank_lt_of_ahead h').le)

private lemma rank_inj {N : ℕ} (v : Fin N → ℝ) : Function.Injective (rank v) := by
  intro i j hij
  by_contra h
  rcases ahead_or v h with h | h <;> have := rank_lt_of_ahead h <;> omega

private lemma rank_lt_N {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : rank v i < N := by
  classical
  calc rank v i < univ.card := card_lt_card ((ssubset_iff_of_subset (filter_subset ..)).2
        ⟨i, mem_univ _, fun h => ahead_irrefl v i (mem_filter.mp h).2⟩)
       _ = N := by simp

private def rankEquiv {N : ℕ} (v : Fin N → ℝ) : Equiv.Perm (Fin N) :=
  let f := fun i => (⟨rank v i, rank_lt_N v i⟩ : Fin N)
  let hf : Function.Injective f := fun _ _ h => rank_inj v (congrArg Fin.val h)
  Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

private lemma exists_rank {N k : ℕ} (v : Fin N → ℝ) (hk : k < N) : ∃ i, rank v i = k := by
  obtain ⟨i, he⟩ := (rankEquiv v).surjective ⟨k,hk⟩
  exact ⟨i, congrArg Fin.val he⟩

private lemma ord_rank {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : vOrd v (rank v i) = v i := by
  classical
  simp [vOrd, (rank_inj v).eq_iff]

private lemma ord_of_rank {N k : ℕ} {v : Fin N → ℝ} {i} (h : rank v i = k) : vOrd v k = v i :=
  h ▸ ord_rank v i

private lemma val_le_of_rank {N : ℕ} {v : Fin N → ℝ} {i j} (h : rank v i ≤ rank v j) :
    v j ≤ v i := by
  by_contra! hh
  have := rank_lt_of_ahead (show ahead v j i from Or.inl hh)
  omega

private lemma ord_anti {N a b : ℕ} (v : Fin N → ℝ) (hab : a ≤ b) (hb : b < N) :
    vOrd v b ≤ vOrd v a := by
  obtain ⟨i, hi⟩ := exists_rank v (hab.trans_lt hb)
  obtain ⟨j, hj⟩ := exists_rank v hb
  rw [ord_of_rank hi, ord_of_rank hj]
  exact val_le_of_rank (hi ▸ hj ▸ hab)

private def insertBid {n : ℕ} (i : Fin (n+1)) (s : ℝ) (z : Fin n → ℝ) : Fin (n+1) → ℝ :=
  i.insertNth s z

open Classical in
private lemma rank_other {n : ℕ} (i : Fin (n+1)) (s : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    rank (insertBid i s z) (i.succAbove j) =
      rank z j + (if ahead (insertBid i s z) i (i.succAbove j) then 1 else 0) := by
  classical
  unfold rank
  simp_rw [card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  simp [ahead, insertBid, Fin.succAbove_lt_succAbove_iff, add_comm]

private lemma rank_self_anti {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℝ) {s t : ℝ} (h : s < t) :
    rank (insertBid i t z) i ≤ rank (insertBid i s z) i := by
  classical
  apply card_le_card
  intro j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have ha : ahead (insertBid i t z) j i := (mem_filter.mp hj).2
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i by rintro rfl; exact ahead_irrefl _ _ ha)
  simp [ahead, insertBid] at ha ⊢
  grind

private lemma other_eligible {n : ℕ} {i : Fin (n+1)} {s : ℝ} {z : Fin n → ℝ} {k : ℕ}
    (hi : rank (insertBid i s z) i < k) (j : Fin n) :
    rank (insertBid i s z) (i.succAbove j) < k ↔ rank z j < k-1 := by
  classical
  have he := rank_other i s z j
  by_cases hh : ahead (insertBid i s z) i (i.succAbove j)
  · simp [hh] at he
    omega
  · have ha := (ahead_or (insertBid i s z) (i.succAbove_ne j).symm).resolve_left hh
    have := rank_lt_of_ahead ha
    simp [hh] at he
    omega

private lemma first_above {n : ℕ} {i : Fin (n+1)} {s : ℝ} {z : Fin n → ℝ} {j : Fin n}
    (hj : rank z j = 0) (hi : rank (insertBid i s z) i ≠ 0) :
    rank (insertBid i s z) (i.succAbove j) = 0 := by
  have h := rank_other i s z j
  split at h
  next ha => have := rank_lt_of_ahead ha; omega
  next => omega

private lemma rank_pivot {n k : ℕ} {i : Fin (n+1)} {s : ℝ} {z : Fin n → ℝ} {j : Fin n}
    (hi : rank (insertBid i s z) i < k+1) (hj : rank z j = k) :
    rank (insertBid i s z) (i.succAbove j) = k+1 := by
  have h := rank_other i s z j
  have hn := other_eligible hi j
  split at h <;> omega

private lemma ord_top_pair {n : ℕ} (i : Fin (n+1)) (s : ℝ) (z : Fin n → ℝ) (hn : 0 < n)
    (hi : rank (insertBid i s z) i = 0) :
    vOrd (insertBid i s z) 0 = s ∧ vOrd (insertBid i s z) 1 = vOrd z 0 := by
  obtain ⟨j,hj⟩ := exists_rank z hn
  have h1 := rank_pivot (k := 0) (s := s) (i := i) (by omega : rank (insertBid i s z) i < 1) hj
  rw [ord_of_rank hi, ord_of_rank h1, ord_of_rank hj]
  simp [insertBid]

private lemma ord_other_pair {n : ℕ} (i : Fin (n+1)) (s : ℝ) (z : Fin n → ℝ) (hn : 1 < n)
    (hi : rank (insertBid i s z) i ≠ 0) :
    vOrd (insertBid i s z) 0 = vOrd z 0 ∧ vOrd (insertBid i s z) 1 = max s (vOrd z 1) := by
  obtain ⟨j,hj⟩ := exists_rank z (by omega : 0 < n)
  obtain ⟨l,hl⟩ := exists_rank z hn
  have hj' := first_above hj hi
  have h := rank_other i s z l
  refine ⟨by rw [ord_of_rank hj', ord_of_rank hj]; simp [insertBid], ?_⟩
  rw [ord_of_rank hl]
  by_cases hi' : rank (insertBid i s z) i = 1
  · have hl' := rank_pivot (k:=1) (by omega : rank (insertBid i s z) i < 2) hl
    have hv := val_le_of_rank (by omega : rank (insertBid i s z) i ≤ rank (insertBid i s z) (i.succAbove l))
    rw [ord_of_rank hi']
    simp [insertBid, max_eq_left (show z l ≤ s by simpa [insertBid] using hv)]
  · have hl' : rank (insertBid i s z) (i.succAbove l) = 1 := by
      split at h
      next ha => have := rank_lt_of_ahead ha; omega
      next => omega
    have hv := val_le_of_rank (by omega : rank (insertBid i s z) (i.succAbove l) ≤ rank (insertBid i s z) i)
    rw [ord_of_rank hl']
    simp [insertBid, max_eq_right (show s ≤ z l by simpa [insertBid] using hv)]

private lemma idx_bounds {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu : u ≤ 1) :
    2 ≤ mIdx N u ∧ mIdx N u ≤ N := by
  refine ⟨le_max_left .., max_le hN (Nat.ceil_le.mpr ?_)⟩
  simpa using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) N)

private lemma zeta_le_one {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu : u ≤ 1) (hm : mIdx N u ≠ 2) :
    zeta N u ≤ 1 := by
  obtain ⟨_,hb⟩ := idx_bounds hN hu
  have hb' := (idx_bounds hN hu).1
  exact ((zeta_pieces N (by omega)).2.2.2.2.2.2.2 u ⟨lt_of_not_ge (fun h => hm (idx_two hN h)),hu⟩).2

private def fav {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℝ) (k : ℕ) (σ : Equiv.Perm (Fin (n+1))) :=
  ∀ j, rank z j < k-1 → σ i ≤ σ (i.succAbove j)

private lemma best_iff {n k : ℕ} {i : Fin (n+1)} {s : ℝ} {z : Fin n → ℝ} {σ : Equiv.Perm (Fin (n+1))}
    (hi : rank (insertBid i s z) i < k) :
    (∀ j, rank (insertBid i s z) j < k → σ i ≤ σ j) ↔ fav i z k σ := by
  rw [i.forall_iff_succAbove]
  simp only [le_refl, implies_true, true_and, other_eligible hi]
  rfl

private lemma wins_two {N : ℕ} {v : Fin N → ℝ} {u σ i} (hm : mIdx N u = 2) :
    Wins v u σ i ↔ rank v i = 0 := by simp [Wins, hm]

private lemma wins_other {n : ℕ} {i : Fin (n+1)} {s : ℝ} {z : Fin n → ℝ} {u σ}
    (hm : mIdx (n+1) u ≠ 2) :
    Wins (insertBid i s z) u σ i ↔
      (rank (insertBid i s z) i = 0 ∧ Lead (insertBid i s z) u) ∨
      (rank (insertBid i s z) i < mIdx (n+1) u - 1 ∧ fav i z (mIdx (n+1) u - 1) σ ∧
        ¬ Lead (insertBid i s z) u) := by
  classical
  by_cases hl : Lead (insertBid i s z) u
  · simp [Wins, hm, hl]
  · simp only [Wins, hm, hl, or_self, ite_false, and_false, false_or, not_false_eq_true, and_true]
    exact and_congr_right fun hh => best_iff hh

private lemma update_eq_insert {n : ℕ} (v : Fin (n+1) → ℝ) (i : Fin (n+1)) (s : ℝ) :
    Function.update v i s = insertBid i s (fun j => v (i.succAbove j)) := by
  exact (i.insertNth_removeNth s v).symm

private lemma wins_increasing {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (u : ℝ) (hu : u ≤ 1)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) {s t : ℝ} (hst : s < t)
    (hw : Wins (Function.update v i s) u σ i) : Wins (Function.update v i t) u σ i := by
  obtain _ | n := N
  · omega
  rw [update_eq_insert] at hw ⊢
  let z := fun j => v (i.succAbove j)
  let V := fun r => insertBid i r z
  change Wins (V s) u σ i at hw
  change Wins (V t) u σ i
  have hr : rank (V t) i ≤ rank (V s) i := rank_self_anti i z hst
  obtain ⟨hm2,hmN⟩ := idx_bounds hN hu
  by_cases hm : mIdx (n+1) u = 2
  · apply (wins_two hm).2
    have := (wins_two hm).1 hw
    omega
  have hz := zeta_le_one hN hu hm
  apply (wins_other hm).2
  rcases (wins_other hm).1 hw with ⟨htop, hlead⟩ | ⟨hel,hfav,hnl⟩
  · change rank (V s) i = 0 at htop
    have ht' : rank (V t) i = 0 := by omega
    refine Or.inl ⟨ht', ?_⟩
    obtain ⟨hs0,hs1⟩ := ord_top_pair i s z (by omega) htop
    obtain ⟨ht0,ht1⟩ := ord_top_pair i t z (by omega) ht'
    unfold Lead at *
    rw [ht0,ht1]
    rw [hs0,hs1] at hlead
    linarith
  · by_cases hl : Lead (V t) u
    · refine Or.inl ⟨?_,hl⟩
      by_contra ht'
      change rank (V t) i ≠ 0 at ht'
      have hs' : rank (V s) i ≠ 0 := by omega
      obtain ⟨hs0,hs1⟩ := ord_other_pair i s z (by omega) hs'
      obtain ⟨ht0,ht1⟩ := ord_other_pair i t z (by omega) ht'
      apply hnl
      unfold Lead at *
      rw [hs0,hs1]
      rw [ht0,ht1] at hl
      have hb := max_le_max_right (vOrd z 1) hst.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hb)]
    · exact Or.inr ⟨hr.trans_lt hel,hfav,hl⟩

/-- Lemma 4: `W_i` is an up-set of `[0, 1]`. -/
theorem winSet_upper (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℝ) (hv : v ∈ cube N) (U : ℝ)
    (hU : U ∈ Set.Ioc (0 : ℝ) 1) (σ : Equiv.Perm (Fin N)) (i : Fin N) (s s' : ℝ)
    (hs : s ∈ winSet v U σ i) (hss' : s < s') (hs' : s' ≤ 1) : s' ∈ winSet v U σ i := by
  exact ⟨⟨hs.1.1.trans hss'.le, hs'⟩, wins_increasing hN v U hU.2 σ i hss' hs.2⟩

private lemma unique_winner {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (u : ℝ) (σ : Equiv.Perm (Fin N)) :
    ∃! i, Wins v u σ i := by
  classical
  obtain ⟨i,hi⟩ := exists_rank v (by omega : 0 < N)
  by_cases hl : mIdx N u = 2 ∨ Lead v u
  · simp only [Wins, hl, ite_true]
    exact ⟨i, hi, fun j hj => rank_inj v (hj.trans hi.symm)⟩
  · let S := univ.filter (fun j => rank v j < mIdx N u - 1)
    have hm : 2 ≤ mIdx N u := le_max_left ..
    have hS : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    obtain ⟨w,hw,hbest⟩ := S.exists_min_image σ hS
    simp only [Wins, hl, ite_false]
    exact ⟨w, ⟨(mem_filter.mp hw).2, fun j hj => hbest j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩,
      fun j hj => σ.injective (le_antisymm (hj.2 w (mem_filter.mp hw).2)
        (hbest j (mem_filter.mpr ⟨mem_univ _,hj.1⟩)))⟩

private lemma winSet_bdd {N : ℕ} (v : Fin N → ℝ) u σ i : BddBelow (winSet v u σ i) :=
  ⟨0, fun _ hs => hs.1.1⟩

private lemma winSet_update {N : ℕ} (v : Fin N → ℝ) i (s : ℝ) u σ :
    winSet (Function.update v i s) u σ i = winSet v u σ i := by
  ext r
  simp [winSet, Function.update_idem]

private lemma pay_range {N : ℕ} (v : Fin N → ℝ) u σ i : pay v u σ i ∈ Set.Icc (0:ℝ) 1 := by
  classical
  unfold pay
  split
  · by_cases h : (winSet v u σ i).Nonempty
    · obtain ⟨s,hs⟩ := h
      exact ⟨le_csInf ⟨s,hs⟩ (fun _ h => h.1.1), (csInf_le (winSet_bdd ..) hs).trans hs.1.2⟩
    · simp [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
  · simp

open Classical in
/-- Lemma 5, for every realisation `(U, σ)` and profile `v ∈ [0, 1]^N`: exactly one bidder wins;
bidding one's value is a dominant strategy among bids in `[0, 1]`; truthful utility is
nonnegative; the winner pays at most his bid; nobody else pays. -/
theorem realisation_dsic (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℝ) (hv : v ∈ cube N) (U : ℝ)
    (hU : U ∈ Set.Ioc (0 : ℝ) 1) (σ : Equiv.Perm (Fin N)) :
    (∃! i, Wins v U σ i) ∧
      ∀ i, (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (if Wins (Function.update v i s) U σ i then v i else 0) -
              pay (Function.update v i s) U σ i ≤
            (if Wins v U σ i then v i else 0) - pay v U σ i) ∧
        0 ≤ (if Wins v U σ i then v i else 0) - pay v U σ i ∧
        (Wins v U σ i → pay v U σ i ≤ v i) ∧
        (¬ Wins v U σ i → pay v U σ i = 0) := by
  classical
  refine ⟨unique_winner hN v U σ, fun i => ?_⟩
  have hi := hv i (Set.mem_univ i)
  have hmem : Wins v U σ i → v i ∈ winSet v U σ i :=
    fun hw => ⟨hi, by simpa using hw⟩
  have hb := winSet_bdd v U σ i
  by_cases hw : Wins v U σ i
  · have hp := csInf_le hb (hmem hw)
    simp only [pay, hw, ite_true, winSet_update, not_true_eq_false, false_implies]
    refine ⟨?_, sub_nonneg.mpr hp, fun _ => hp, trivial⟩
    intro s _
    split <;> simp_all
  · simp only [pay, hw, ite_false, winSet_update, sub_self, le_refl, false_implies, implies_true, and_true]
    intro s hs
    split
    next hsw =>
      have hnon : (winSet v U σ i).Nonempty := ⟨s, hs, hsw⟩
      apply sub_nonpos.mpr
      apply le_csInf hnon
      intro b hbw
      by_contra! hlt
      have := (winSet_upper N hN v hv U hU σ i b (v i) hbw hlt hi.2).2
      exact hw (by simpa using this)
    next => simp

private lemma mIdx_meas (N : ℕ) : Measurable (mIdx N) := by unfold mIdx; fun_prop
private lemma zeta_meas (N : ℕ) : Measurable (zeta N) := by
  have hc (k : ℕ) : Continuous (zetaPiece N k) :=
    continuous_iff_continuousAt.mpr fun u => (piece_deriv N k u).continuousAt
  have hh : Measurable (fun p : ℝ × ℕ => zetaPiece N p.2 p.1) :=
    measurable_from_prod_countable_left fun k => (hc k).measurable
  change Measurable ((fun p : ℝ × ℕ => zetaPiece N p.2 p.1) ∘ fun u => (u, mIdx N u))
  exact hh.comp (measurable_id.prodMk (mIdx_meas N))

private lemma rank_meas {N : ℕ} (i : Fin N) : Measurable (fun v : Fin N → ℝ => rank v i) := by
  classical
  simp only [rank,card_filter]
  apply Finset.measurable_fun_sum
  intro j _
  exact measurable_const.ite ((measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).union
    ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
      (MeasurableSet.const (j < i)))) measurable_const

private lemma ord_meas {N : ℕ} (k : ℕ) : Measurable (fun v : Fin N → ℝ => vOrd v k) := by
  classical
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_pi_apply i).ite (measurableSet_eq_fun (rank_meas i) measurable_const) measurable_const

private lemma wins_meas {α : Type*} [MeasurableSpace α] {N : ℕ} {V : α → Fin N → ℝ} {u : α → ℝ}
    (hV : Measurable V) (hu : Measurable u) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    MeasurableSet {a | Wins (V a) (u a) σ i} := by
  classical
  let m := fun a => mIdx N (u a)
  have hm : Measurable m := (mIdx_meas N).comp hu
  have hz := (zeta_meas N).comp hu
  have ho (k) := (ord_meas (N:=N) k).comp hV
  have hr (j) := (rank_meas j).comp hV
  have hlead : MeasurableSet {a | Lead (V a) (u a)} :=
    measurableSet_le (hz.mul (measurable_const.sub (ho 1))) ((ho 0).sub (ho 1))
  have hcond := (measurableSet_eq_fun hm (g := fun _ => 2) measurable_const).union hlead
  have hc (j) : MeasurableSet {a | rank (V a) j < m a - 1} :=
    measurableSet_lt (hr j) ((measurable_of_countable (fun k : ℕ => k-1)).comp hm)
  have hbest : MeasurableSet {a | ∀ j, rank (V a) j < m a - 1 → σ i ≤ σ j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (hc j).imp (MeasurableSet.const _)
  convert (hcond.inter (measurableSet_eq_fun (hr i) (g := fun _ => 0) measurable_const)).union
      (hcond.compl.inter ((hc i).inter hbest)) using 1
  ext a
  by_cases h : mIdx N (u a) = 2 ∨ Lead (V a) (u a) <;> simp [Wins, m, h] <;> tauto

private lemma winSet_nonempty_iff {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (u : ℝ) (hu : u ≤ 1) σ i :
    (winSet v u σ i).Nonempty ↔ Wins (Function.update v i 1) u σ i := by
  constructor
  · rintro ⟨s,hs,hw⟩
    rcases hs.2.eq_or_lt with h | h
    · simpa [h] using hw
    · exact wins_increasing hN v u hu σ i h hw
  · exact fun hw => ⟨1, ⟨zero_le_one,le_rfl⟩, hw⟩

private lemma threshold_lt_iff {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (u : ℝ) (hu : u ≤ 1) σ i
    (hn : (winSet v u σ i).Nonempty) (c : ℝ) : sInf (winSet v u σ i) < c ↔
      ∃ r : ℚ, (r:ℝ) < c ∧ (r:ℝ) ∈ winSet v u σ i := by
  refine ⟨fun h => ?_, fun ⟨r,hr,hw⟩ => (csInf_le (winSet_bdd ..) hw).trans_lt hr⟩
  obtain ⟨s,hs,hsc⟩ := exists_lt_of_csInf_lt hn h
  rcases hs.1.2.eq_or_lt with h | h
  · subst s
    exact ⟨1, by simpa using hsc, by simpa using hs⟩
  obtain ⟨r,hsr,hr⟩ := exists_rat_btwn (lt_min h hsc)
  exact ⟨r, (lt_min_iff.mp hr).2, ⟨hs.1.1.trans hsr.le,(lt_min_iff.mp hr).1.le⟩,
    wins_increasing hN v u hu σ i hsr hs.2⟩

private lemma pay_meas {α : Type*} [MeasurableSpace α] {N : ℕ} (hN : 2 ≤ N)
    {V : α → Fin N → ℝ} {u : α → ℝ} (hV : Measurable V) (hu : Measurable u)
    (hb : ∀ a, u a ≤ 1) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    Measurable (fun a => pay (V a) (u a) σ i) := by
  classical
  have hw (b : ℝ) : MeasurableSet {a | Wins (Function.update (V a) i b) (u a) σ i} :=
    wins_meas (measurable_update_left.comp hV) hu σ i
  let W := fun a => winSet (V a) (u a) σ i
  have he : MeasurableSet {a | (W a).Nonempty} := by
    simpa only [W,winSet_nonempty_iff hN _ _ (hb _) σ i] using hw 1
  have ht : Measurable (fun a => sInf (W a)) := by
    apply measurable_of_Iio
    intro c
    have hR : MeasurableSet {a | ∃ r : ℚ, (r:ℝ) < c ∧ (r:ℝ) ∈ W a} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun r => (MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter (hw (r:ℝ)))
    convert (he.inter hR).union (he.compl.inter (MeasurableSet.const (0<c))) using 1
    ext a
    by_cases hn : (W a).Nonempty
    · simpa [hn] using threshold_lt_iff hN (V a) (u a) (hb a) σ i hn c
    · simp [Set.not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty]
  exact ht.ite (wins_meas hV hu σ i) measurable_const

private def seedLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)
private instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw, Real.volume_Ioc]⟩
private lemma seed_mem : ∀ᵐ u ∂seedLaw, u ∈ Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

open Classical in
private def alloc {N : ℕ} (v : Fin N → ℝ) (i : Fin N) (u : ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  if Wins v u σ i then 1 else 0

private def avg {N : ℕ} (f : ℝ → Equiv.Perm (Fin N) → ℝ) : ℝ :=
  ∫ u, (∑ σ, f u σ) / (N.factorial:ℝ) ∂seedLaw

private def avgInt {N : ℕ} (f : ℝ → Equiv.Perm (Fin N) → ℝ) :=
  ∀ σ, Integrable (fun u => f u σ) seedLaw

private lemma avg_expand {N : ℕ} {f : ℝ → Equiv.Perm (Fin N) → ℝ} (hf : avgInt f) :
    avg f = (∑ σ, ∫ u, f u σ ∂seedLaw) / (N.factorial:ℝ) := by
  rw [avg,integral_div,integral_finsetSum _ (fun σ _ => hf σ)]

private lemma avg_const (N : ℕ) (x : ℝ) : avg (N:=N) (fun _ _ => x) = x := by
  simp [avg, Fintype.card_perm, Nat.factorial_ne_zero]

private lemma avg_mono {N : ℕ} {f g : ℝ → Equiv.Perm (Fin N) → ℝ} (hf : avgInt f)
    (hg : avgInt g) (hle : ∀ᵐ u ∂seedLaw, ∀ σ, f u σ ≤ g u σ) : avg f ≤ avg g := by
  rw [avg_expand hf, avg_expand hg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun σ _ => integral_mono_ae (hf σ) (hg σ) (hle.mono fun _ h => h σ)

private lemma avg_util {N : ℕ} (b : ℝ) {q t : ℝ → Equiv.Perm (Fin N) → ℝ} (hq : avgInt q)
    (ht : avgInt t) : avg (fun u σ => b*q u σ - t u σ) = b*avg q - avg t := by
  rw [avg_expand (f := fun u σ => b*q u σ-t u σ) (fun σ => ((hq σ).const_mul _).sub (ht σ)),
    avg_expand hq, avg_expand ht]
  simp_rw [integral_sub ((hq _).const_mul _) (ht _), integral_const_mul]
  rw [sum_sub_distrib, ← mul_sum]
  ring

private lemma avg_sum {N : ℕ} {f : Fin N → ℝ → Equiv.Perm (Fin N) → ℝ}
    (hf : ∀ i, avgInt (f i)) :
    avg (fun u σ => ∑ i, f i u σ) = ∑ i, avg (f i) := by
  rw [avg_expand (f := fun u σ => ∑ i, f i u σ) (fun σ => integrable_finsetSum _ (fun i _ => hf i σ))]
  simp_rw [integral_finsetSum _ (fun i _ => hf i _), avg_expand (hf _)]
  rw [sum_comm, sum_div]

private lemma alloc_int {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : avgInt (alloc v i) := by
  intro σ
  exact (integrable_const (1:ℝ)).indicator (wins_meas (u := id) measurable_const measurable_id σ i)

private lemma pay_int {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (i : Fin N) :
    avgInt (fun u σ => pay v u σ i) := by
  intro σ
  have hm := pay_meas hN (V := fun _ : ℝ => v) (u := fun u => min u 1) measurable_const
    (measurable_id.min measurable_const) (fun _ => min_le_right ..) σ i
  apply (integrable_const (1:ℝ)).mono' (hm.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [seed_mem] with u hu
    simp [min_eq_left hu.2]
  · filter_upwards with u
    have h := pay_range v u σ i
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

private lemma sum_alloc {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (u : ℝ) (σ : Equiv.Perm (Fin N)) :
    (∑ i, alloc v i u σ) = 1 := by
  classical
  obtain ⟨i,hi,huniq⟩ := unique_winner hN v u σ
  have hiff (j) : Wins v u σ j ↔ j=i := ⟨huniq j, fun h => h ▸ hi⟩
  simp [alloc,hiff]

private lemma MN_meas {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    Measurable ((MN N).q i) ∧ Measurable ((MN N).t i) := by
  classical
  have hq : Measurable (fun p : (Fin N → ℝ) × ℝ => (∑ σ : Equiv.Perm (Fin N),
      alloc p.1 i p.2 σ) / (N.factorial:ℝ)) :=
    (univ.measurable_fun_sum (fun σ _ => measurable_const.ite
      (wins_meas measurable_fst measurable_snd σ i) measurable_const)).div_const _
  have ht : Measurable (fun p : (Fin N → ℝ) × ℝ => (∑ σ : Equiv.Perm (Fin N),
      pay p.1 (min p.2 1) σ i) / (N.factorial:ℝ)) :=
    (univ.measurable_fun_sum (fun σ _ => pay_meas hN measurable_fst
      (measurable_snd.min measurable_const) (fun _ => min_le_right ..) σ i)).div_const _
  refine ⟨hq.stronglyMeasurable.integral_prod_right' (ν := seedLaw) |>.measurable, ?_⟩
  convert (ht.stronglyMeasurable.integral_prod_right' (ν := seedLaw)).measurable using 1
  funext v
  apply integral_congr_ae
  filter_upwards [seed_mem] with u hu
  simp [min_eq_left hu.2]

/-- `M_N` is a mechanism of Section 1: measurable, feasible, DSIC and ex-post IR. -/
theorem MN_admissible (N : ℕ) (hN : 2 ≤ N) : (MN N).Admissible := by
  classical
  refine ⟨MN_meas hN, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ avg (alloc v i) ∧ avg (alloc v i) ≤ 1
      constructor
      · rw [← avg_const N 0]
        apply avg_mono (fun _ => integrable_const _) (alloc_int v i)
        exact Filter.Eventually.of_forall fun u σ => by simp [alloc]; split <;> norm_num
      · rw [← avg_const N 1]
        apply avg_mono (alloc_int v i) (fun _ => integrable_const _)
        exact Filter.Eventually.of_forall fun u σ => by simp [alloc]; split <;> norm_num
    · change ∑ i, avg (alloc v i) ≤ 1
      rw [← avg_sum (f := fun i => alloc v i) (alloc_int v)]
      simp only [sum_alloc hN, avg_const, le_refl]
  · intro v hv i s hs
    let w := Function.update v i s
    change v i * avg (alloc w i) - avg (fun u σ => pay w u σ i) ≤
      v i * avg (alloc v i) - avg (fun u σ => pay v u σ i)
    rw [← avg_util _ (alloc_int w i) (pay_int hN w i), ← avg_util _ (alloc_int v i) (pay_int hN v i)]
    apply avg_mono (fun σ => ((alloc_int w i σ).const_mul _).sub (pay_int hN w i σ))
      (fun σ => ((alloc_int v i σ).const_mul _).sub (pay_int hN v i σ))
    filter_upwards [seed_mem] with u hu σ
    simpa [alloc, mul_ite] using ((realisation_dsic N hN v hv u hu σ).2 i).1 s hs
  · intro v hv i
    change 0 ≤ v i * avg (alloc v i) - avg (fun u σ => pay v u σ i)
    rw [← avg_util _ (alloc_int v i) (pay_int hN v i), ← avg_const N 0]
    apply avg_mono (fun _ => integrable_const _)
      (fun σ => ((alloc_int v i σ).const_mul _).sub (pay_int hN v i σ))
    filter_upwards [seed_mem] with u hu σ
    simpa [alloc,mul_ite] using ((realisation_dsic N hN v hv u hu σ).2 i).2.1

/-! ## Revenue (Section 6) -/

private lemma win_eligible {N : ℕ} {v : Fin N → ℝ} {u σ i} (hw : Wins v u σ i) :
    rank v i < mIdx N u - 1 := by
  have h2 : 2 ≤ mIdx N u := le_max_left ..
  unfold Wins at hw
  split at hw
  · omega
  · exact hw.1

private lemma ord_mem {N : ℕ} {v : Fin N → ℝ} (hv : v ∈ cube N) {k : ℕ} (hk : k<N) :
    vOrd v k ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨i,hi⟩ := exists_rank v hk
  rw [ord_of_rank hi]
  exact hv i (Set.mem_univ i)

private lemma sum_pay_winner {N : ℕ} {v : Fin N → ℝ} {u σ i} (hN : 2 ≤ N) (hw : Wins v u σ i) :
    (∑ j, pay v u σ j) = pay v u σ i := by
  classical
  obtain ⟨w,hw',hu⟩ := unique_winner hN v u σ
  apply sum_eq_single i
  · intro j _ hne
    have hj : ¬Wins v u σ j := fun h => hne ((hu j h).trans (hu i hw).symm)
    simp [pay,hj]
  · simp

private lemma win_pivot_lower {n : ℕ} (hN : 2 ≤ n+1) {v : Fin (n+1) → ℝ} {u σ i}
    (hv : v ∈ cube (n+1)) (hu : u ≤ 1) (hw : Wins v u σ i) : vOrd v (mIdx (n+1) u-1) ≤ pay v u σ i := by
  classical
  let m := mIdx (n+1) u
  let z := fun j => v (i.succAbove j)
  have hV : insertBid i (v i) z = v := i.insertNth_self_removeNth v
  obtain ⟨hm2,hmN⟩ := idx_bounds hN hu
  have he : m-1 = (m-2)+1 := by dsimp [m]; omega
  obtain ⟨p,hp⟩ := exists_rank z (show m-2 < n by dsimp [m]; omega)
  have hpos := win_eligible hw
  have hi : rank (insertBid i (v i) z) i < (m-2)+1 := by simpa [hV,← he] using hpos
  have hp' := rank_pivot hi hp
  rw [hV,← he] at hp'
  change vOrd v (m-1) ≤ _
  rw [ord_of_rank hp', pay, ite_eq_left hw]
  have hn : (winSet v u σ i).Nonempty := ⟨v i,hv i (Set.mem_univ i),by simpa using hw⟩
  apply le_csInf hn
  intro s hs
  have hw' := hs.2
  rw [update_eq_insert] at hw'
  have hi' : rank (insertBid i s z) i < (m-2)+1 := he ▸ win_eligible hw'
  have hp'' := rank_pivot hi' hp
  have := val_le_of_rank (hi'.le.trans hp''.ge)
  simpa [insertBid,z] using this

private lemma top_if_above {n : ℕ} (i : Fin (n+1)) (s : ℝ) (z : Fin n → ℝ)
    (hn : 0 < n) (h : vOrd z 0 < s) : rank (insertBid i s z) i = 0 := by
  by_contra hh
  obtain ⟨j,hj⟩ := exists_rank z hn
  have h0 := first_above hj hh
  have hv := val_le_of_rank (i := i.succAbove j) (j := i) (by rw [h0]; omega)
  rw [ord_of_rank hj] at h
  simp only [insertBid,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at hv
  linarith

private lemma second_price_payment {n : ℕ} (hN : 2 ≤ n+1) {v : Fin (n+1) → ℝ} (hv : v ∈ cube (n+1))
    {u σ i} (hu : u ≤ 1) (hm : mIdx (n+1) u = 2) (hw : Wins v u σ i) :
    pay v u σ i = vOrd v 1 := by
  classical
  apply le_antisymm _ (by simpa [hm] using win_pivot_lower hN hv hu hw)
  let z := fun j => v (i.succAbove j)
  have hV : insertBid i (v i) z = v := i.insertNth_self_removeNth v
  have hpair := ord_top_pair i (v i) z (by omega) (by rw [hV]; exact (wins_two hm).1 hw)
  rw [hV] at hpair
  have h0 := (ord_mem hv (by omega : 1 < n+1)).1
  have h1 := (pay_range v u σ i).2
  by_contra! hh
  obtain ⟨s,hs,hs'⟩ := exists_between hh
  have htop := top_if_above i s z (by omega) (hpair.2 ▸ hs)
  have hw' : s ∈ winSet v u σ i :=
    ⟨⟨h0.trans hs.le,hs'.le.trans h1⟩, (wins_two hm).2 (by rw [update_eq_insert]; exact htop)⟩
  have hle := csInf_le (winSet_bdd v u σ i) hw'
  rw [pay,ite_eq_left hw] at hs'
  exact hs'.not_ge hle

private def firstSet {N : ℕ} (v : Fin N → ℝ) (k : ℕ) := univ.filter (fun j => rank v j < k)

private lemma firstSet_card {N k : ℕ} (v : Fin N → ℝ) (hk : k<N) : (firstSet v k).card = k := by
  classical
  have he : (firstSet v k).map (rankEquiv v).toEmbedding = Finset.Iio (⟨k,hk⟩ : Fin N) := by
    ext j
    obtain ⟨i,rfl⟩ := (rankEquiv v).surjective j
    simp only [Equiv.toEmbedding_apply, mem_map, firstSet, mem_filter, mem_univ, true_and,
      (rankEquiv v).injective.eq_iff, exists_eq_right, mem_Iio]
    rfl
  rw [← card_map (f := (rankEquiv v).toEmbedding), he, Fin.card_Iio]

private def bestIn {N : ℕ} (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) (i : Fin N) : Prop :=
  ∀ j ∈ S, σ i ≤ σ j

open Classical in
private lemma count_best {N : ℕ} (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) :
    (S.card : ℝ) * (∑ σ : Equiv.Perm (Fin N), if bestIn S σ i then (1:ℝ) else 0) = N.factorial := by
  classical
  let b := fun (j : Fin N) (σ : Equiv.Perm (Fin N)) => if bestIn S σ j then (1:ℝ) else 0
  have hcount (j : Fin N) (hj : j ∈ S) : ∑ σ, b j σ = ∑ σ, b i σ := by
    let τ := Equiv.swap i j
    have hs (k : Fin N) (hk : k ∈ S) : τ k ∈ S := by
      by_cases h : k=i
      · simpa [h,τ] using hj
      by_cases h' : k=j
      · simpa [h',τ] using hi
      simpa [τ,Equiv.swap_apply_of_ne_of_ne h h'] using hk
    let e := Equiv.mulRight τ
    apply Fintype.sum_equiv e
    intro σ
    have hb : bestIn S σ j ↔ bestIn S (e σ) i := by
      constructor
      · intro h k hk
        simpa [e,τ,Equiv.Perm.mul_apply] using h (τ k) (hs k hk)
      · intro h k hk
        simpa [e,τ,Equiv.Perm.mul_apply] using h (τ k) (hs k hk)
    simp only [b,hb]
  have htot (σ : Equiv.Perm (Fin N)) : ∑ j ∈ S, b j σ = 1 := by
    obtain ⟨w,hw,hmin⟩ := S.exists_min_image σ ⟨i,hi⟩
    have hw' : bestIn S σ w := hmin
    rw [sum_eq_single w]
    · simp [b,hw']
    · intro j hj hne
      have hh : ¬bestIn S σ j := fun h => hne (σ.injective (le_antisymm (h w hw) (hmin j hj)))
      simp [b,hh]
    · simp [hw]
  calc (S.card:ℝ)*(∑ σ, b i σ) = ∑ _j ∈ S, ∑ σ, b i σ := by simp
       _ = ∑ j ∈ S, ∑ σ, b j σ := sum_congr rfl fun j hj => (hcount j hj).symm
       _ = ∑ σ, ∑ j ∈ S, b j σ := sum_comm
       _ = N.factorial := by simp [htot,Fintype.card_perm]

private lemma lead_price {n : ℕ} (hN : 2 ≤ n+1) {v : Fin (n+1) → ℝ} (hv : v ∈ cube (n+1))
    {u σ i} (hm : 3 ≤ mIdx (n+1) u) (hl : Lead v u) (ht : rank v i = 0)
    (hp : ¬bestIn (firstSet v (mIdx (n+1) u-1)) σ i) :
    vOrd v 1 + zeta (n+1) u * (1-vOrd v 1) ≤ pay v u σ i := by
  classical
  let z := fun j => v (i.succAbove j)
  have hV : insertBid i (v i) z = v := i.insertNth_self_removeNth v
  have hi : rank (insertBid i (v i) z) i < mIdx (n+1) u-1 := by rw [hV,ht]; omega
  have hnf : ¬fav i z (mIdx (n+1) u-1) σ := by
    intro hf
    have hh := (best_iff hi).2 hf
    rw [hV] at hh
    exact hp fun j hj => hh j (mem_filter.mp hj).2
  have hw : Wins v u σ i := by simp [Wins,hl,ht]
  have hne : (winSet v u σ i).Nonempty := ⟨v i, hv i (Set.mem_univ i), by simpa using hw⟩
  rw [pay, ite_eq_left hw]
  apply le_csInf hne
  intro s hs
  have hw' := hs.2
  rw [update_eq_insert] at hw'
  rcases (wins_other (by omega : mIdx (n+1) u ≠ 2)).1 hw' with ⟨ht',hl'⟩ | ⟨_,hf,_⟩
  swap
  · exact (hnf hf).elim
  have hs' := ord_top_pair i s z (by omega) ht'
  have hv' := ord_top_pair i (v i) z (by omega) (by rwa [hV])
  rw [hV] at hv'
  unfold Lead at hl'
  rw [hs'.1,hs'.2,← hv'.2] at hl'
  linarith

/-- Lemma 6, the threshold payments: for `v ∈ [0, 1]^N`, `U ∈ (0, 1]` and `m = m(U)`,
(a) `ρ = v_(2)` if `m = 2`; (b) `ρ ≥ v_(m)` if `m ≥ 3` and the lead event fails;
(c) `ρ ≥ v_(m) + c_m ζ(U) (1 - v_(2))` if `m ≥ 3` and the lead event holds. -/
theorem rho_bounds (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℝ) (hv : v ∈ cube N) (U : ℝ)
    (hU : U ∈ Set.Ioc (0 : ℝ) 1) :
    (mIdx N U = 2 → rho v U = vOrd v 1) ∧
      (3 ≤ mIdx N U → ¬ Lead v U → vOrd v (mIdx N U - 1) ≤ rho v U) ∧
      (3 ≤ mIdx N U → Lead v U →
        vOrd v (mIdx N U - 1) + c (mIdx N U) * zeta N U * (1 - vOrd v 1) ≤ rho v U) := by
  classical
  obtain _ | n := N
  · omega
  let m := mIdx (n+1) U
  have hb : m ≤ n+1 := (idx_bounds hN hU.2).2
  have hf : 0 < (((n+1).factorial : ℕ):ℝ) := by positivity
  have hbase (σ : Equiv.Perm (Fin (n+1))) : vOrd v (m-1) ≤ ∑ j, pay v U σ j := by
    obtain ⟨i,hi,_⟩ := unique_winner hN v U σ
    rw [sum_pay_winner hN hi]
    exact win_pivot_lower hN hv hU.2 hi
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have hh (σ : Equiv.Perm (Fin (n+1))) : (∑ j, pay v U σ j) = vOrd v 1 := by
      obtain ⟨i,hi,_⟩ := unique_winner hN v U σ
      rw [sum_pay_winner hN hi, second_price_payment hN hv hU.2 hm hi]
    simp [rho,hh,Fintype.card_perm,Nat.factorial_ne_zero]
  · intro _ _
    apply (le_div_iff₀ hf).2
    simpa [Fintype.card_perm,mul_comm] using sum_le_sum (s := univ) (fun σ _ => hbase σ)
  · intro hm hl
    change 3 ≤ m at hm
    obtain ⟨i,ht⟩ := exists_rank v (by omega : 0 < n+1)
    let S := firstSet v (m-1)
    let d := zeta (n+1) U*(1-vOrd v 1)
    have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have hcard : S.card = m-1 := firstSet_card v (by omega)
    have hcnt := count_best S i hi
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcnt
    have hbad : (∑ σ : Equiv.Perm (Fin (n+1)), if bestIn S σ i then (0:ℝ) else 1) =
        ((n+1).factorial:ℝ)*c m := by
      have heq (σ : Equiv.Perm (Fin (n+1))) : (if bestIn S σ i then (0:ℝ) else 1) =
          1-(if bestIn S σ i then 1 else 0) := by split <;> simp
      simp_rw [heq,sum_sub_distrib]
      simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_one]
      unfold c
      have hh : (m:ℝ)-1 ≠ 0 := by
        have : (3:ℝ) ≤ m := by exact_mod_cast hm
        linarith
      field_simp [hh]
      nlinarith
    have hσ (σ : Equiv.Perm (Fin (n+1))) :
        vOrd v (m-1) + (if bestIn S σ i then (0:ℝ) else 1)*d ≤ ∑ j, pay v U σ j := by
      split
      · simpa using hbase σ
      next h =>
        have hw : Wins v U σ i := by simp [Wins,hl,ht]
        rw [sum_pay_winner hN hw,one_mul]
        have hh := lead_price hN hv hm hl ht h
        exact (add_le_add_left (ord_anti v (by omega : 1 ≤ m-1) (by omega)) d).trans hh
    apply (le_div_iff₀ hf).2
    change (vOrd v (m-1)+c m*zeta (n+1) U*(1-vOrd v 1))*_ ≤ _
    apply le_trans _ (sum_le_sum (s := univ) (fun σ _ => hσ σ))
    rw [sum_add_distrib, ← sum_mul, hbad]
    simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    dsimp [d]
    linarith

private lemma clipped_piece_integral {a b : ℝ} (hab : a ≤ b) (P D : ℝ → ℝ)
    (hp : Continuous P) (hd : Continuous D) (hm : StrictMono P) (δ : ℝ)
    (hprim : ∀ u v : ℝ, (∫ w in u..v, D w) = P v-P u) :
    (∫ w in a..b, D w * (if P w ≤ δ then 1 else 0)) = min δ (P b) - min δ (P a) := by
  let f := fun w => D w * (if P w ≤ δ then 1 else 0)
  have hh := hm.monotone hab
  by_cases hl : δ ≤ P a
  · rw [min_eq_left (hl.trans hh), min_eq_left hl, sub_self]
    apply (intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro w hw
    simp [not_le.mpr (hl.trans_lt (hm hw.1))]
  by_cases hr : P b ≤ δ
  · rw [min_eq_right hr, min_eq_right (hh.trans hr), ← hprim]
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro w hw
    simp [(hm.monotone hw.2.le).trans hr]
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc hab hp.continuousOn
    (show δ ∈ Set.Icc (P a) (P b) from ⟨le_of_not_ge hl, le_of_not_ge hr⟩)
  have h1 : Set.EqOn f D (Set.Ioc a w) := by
    intro y hy
    simp [f, (hm.monotone hy.2).trans he.le]
  have h2 : Set.EqOn f (fun _ => (0:ℝ)) (Set.Ioc w b) := by
    intro y hy
    simp [f, not_le.mpr (he.ge.trans_lt (hm hy.1))]
  have hi1 : IntervalIntegrable f volume a w := (hd.intervalIntegrable _ _).congr
    (by simpa [Set.uIoc_of_le hw.1] using h1.symm)
  have hi2 : IntervalIntegrable f volume w b := (intervalIntegrable_const (c := (0:ℝ))).congr
    (by simpa [Set.uIoc_of_le hw.2] using h2.symm)
  change (∫ u in a..b, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_Ioo_of_le hw.1 (fun _ hy => h1 ⟨hy.1,hy.2.le⟩),
    intervalIntegral.integral_congr_Ioo_of_le hw.2 (fun _ hy => h2 ⟨hy.1,hy.2.le⟩),
    hprim, he, min_eq_left (le_of_not_ge hr), min_eq_right (le_of_not_ge hl)]
  simp

private lemma clipped_bin {N k : ℕ} (hk : 2 ≤ k) (hkN : k < N) (δ : ℝ) :
    (∫ u in ((k : ℝ)/N)..(((k+1:ℕ):ℝ)/N),
      c (mIdx N u) * zeta N u * (if zeta N u ≤ δ then 1 else 0)) =
      (min δ (zeta N (((k+1:ℕ):ℝ)/N)) - min δ (zeta N ((k:ℝ)/N))) / N := by
  have hN : 2 ≤ N := by omega
  have hn := castN_pos hN
  let P := zetaPiece N (k+1)
  have hp : Continuous P := by exact continuous_iff_continuousAt.mpr fun u => (piece_deriv N (k+1) u).continuousAt
  have hc : 0 < c (k+1) := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [c, Nat.cast_add, Nat.cast_one]
    apply div_pos <;> linarith
  have hm : StrictMono P := by
    intro u v huv
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos hc (mul_pos hn (sub_pos.mpr huv))]
  let D := fun u => (N:ℝ)*c (k+1)*P u
  have hd : Continuous D := continuous_const.mul hp
  have hprim (u v : ℝ) : (∫ w in u..v, D w) = P v - P u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => piece_deriv N (k+1) w)
      (hd.intervalIntegrable ..)
  have hab : (k:ℝ)/N ≤ ((k+1:ℕ):ℝ)/N := div_le_div_of_nonneg_right (by simp) hn.le
  have hpL := zeta_on_closed hN hk hkN (Set.left_mem_Icc.mpr hab)
  have hpR := zeta_on_closed hN hk hkN (Set.right_mem_Icc.mpr hab)
  rw [hpL,hpR, ← clipped_piece_integral hab P D hp hd hm δ hprim, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro w hw
  have he := idx_piece hN (show 2 ≤ k+1 by omega) (u := w) ⟨by simpa using hw.1,hw.2.le⟩
  simp only [zeta, he, D, P]
  field_simp


open Classical in
/-- Lemma 7: for `δ ∈ [0, 1]`, `∫_{2/N}^1 c_{m(U)} ζ(U) 1{ζ(U) ≤ δ} dU = (δ - e^(-Λ_N))⁺ / N`. -/
theorem lead_integral (N : ℕ) (hN : 2 ≤ N) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ U in Set.Ioc (2 / (N : ℝ)) 1, c (mIdx N U) * zeta N U * (if zeta N U ≤ δ then 1 else 0) =
      max (δ - Real.exp (-Lambda N)) 0 / N := by
  have hn := castN_pos hN
  let f := fun u => c (mIdx N u)*zeta N u*(if zeta N u ≤ δ then 1 else 0)
  have hi (k : ℕ) (hk : 2 ≤ k) (hkN : k < N) :
      IntervalIntegrable f volume ((k:ℝ)/N) (((k+1:ℕ):ℝ)/N) := by
    have hab : (k:ℝ)/N ≤ ((k+1:ℕ):ℝ)/N := div_le_div_of_nonneg_right (by simp) hn.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hme : Measurable f := by
      exact (((measurable_of_countable c).comp (mIdx_meas N)).mul (zeta_meas N)).mul
        (measurable_const.ite (measurableSet_le (zeta_meas N) measurable_const) measurable_const)
    have hg : Continuous (fun u => c (k+1) * zetaPiece N (k+1) u) := by unfold zetaPiece; fun_prop
    apply (hg.intervalIntegrable _ _).1.norm.mono' hme.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have he := idx_piece hN (show 2 ≤ k+1 by omega) (u := u) ⟨by simpa using hu.1,hu.2⟩
    dsimp [f,zeta]
    simp only [he]
    split <;> simp
    positivity
  have hsum (k : ℕ) (hk : 2 ≤ k) (hkN : k ≤ N) :
      IntervalIntegrable f volume (2/N) ((k:ℝ)/N) ∧
      (∫ u in (2/N)..((k:ℝ)/N), f u) = (min δ (zeta N ((k:ℝ)/N))-min δ (zeta N (2/N))) / N := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      obtain ⟨hprev, hval⟩ := ih (by omega)
      have hnext := hi k hk (by omega)
      exact ⟨hprev.trans hnext, by
        rw [← intervalIntegral.integral_add_adjacent_intervals hprev hnext, hval, clipped_bin hk (by omega)]
        ring⟩
  have hh := (hsum N hN le_rfl).2
  rw [div_self hn.ne', zeta_end hN, zeta_start hN, min_eq_left hδ1,
    intervalIntegral.integral_of_le (show (2:ℝ)/N ≤ 1 from (div_le_one hn).2 (by exact_mod_cast hN))] at hh
  apply hh.trans
  congr 1
  rcases le_total δ (Real.exp (-Lambda N)) with h | h <;> simp [h, sub_nonneg]

private lemma sum_ordered {N : ℕ} (v : Fin N → ℝ) :
    (∑ k ∈ range N, vOrd v k) = ∑ i, v i := by
  calc _ = ∑ j : Fin N, vOrd v j := (Fin.sum_univ_eq_sum_range (vOrd v) N).symm
       _ = ∑ i, vOrd v (rank v i) := (Equiv.sum_comp (rankEquiv v) (fun j : Fin N => vOrd v j)).symm
       _ = _ := by simp only [ord_rank]

private lemma base_integral {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    Integrable (fun u => vOrd v (mIdx N u-1)) seedLaw ∧
    (∫ u, vOrd v (mIdx N u-1) ∂seedLaw) = ((∑ i, v i) + vOrd v 1 - vOrd v 0) / N := by
  have hn := castN_pos hN
  let f := fun u => vOrd v (mIdx N u-1)
  have hsum (k : ℕ) (hk : 2 ≤ k) (hkN : k ≤ N) :
      IntervalIntegrable f volume 0 ((k:ℝ)/N) ∧ (∫ u in 0..((k:ℝ)/N), f u) =
        ((∑ j ∈ range k, vOrd v j) + vOrd v 1 - vOrd v 0) / N := by
    induction k, hk using Nat.le_induction with
    | base =>
      push_cast
      have hab : (0 : ℝ) ≤ 2/N := by positivity
      have he : Set.EqOn f (fun _ => vOrd v 1) (Set.Ioc 0 (2/N)) :=
        fun u hu => by simp [f,idx_two hN hu.2]
      refine ⟨(intervalIntegrable_const (c := vOrd v 1)).congr (by rw [Set.uIoc_of_le hab]; exact he.symm), ?_⟩
      rw [intervalIntegral.integral_congr_Ioo_of_le hab (fun _ h => he ⟨h.1,h.2.le⟩),
        intervalIntegral.integral_const,smul_eq_mul]
      simp [sum_range_succ]
      ring
    | succ k hk ih =>
      have hab : (k:ℝ)/N ≤ ((k+1:ℕ):ℝ)/N := div_le_div_of_nonneg_right (by simp) hn.le
      have he : Set.EqOn f (fun _ => vOrd v k) (Set.Ioc ((k:ℝ)/N) (((k+1:ℕ):ℝ)/N)) := by
        intro u hu
        simp [f,idx_piece hN (show 2 ≤ k+1 by omega) (u:=u) ⟨by simpa using hu.1,hu.2⟩]
      have hint : IntervalIntegrable f volume ((k:ℝ)/N) (((k+1:ℕ):ℝ)/N) :=
        (intervalIntegrable_const (c:=vOrd v k)).congr (by rw [Set.uIoc_of_le hab]; exact he.symm)
      obtain ⟨hprev,hval⟩ := ih (by omega)
      refine ⟨hprev.trans hint, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hprev hint,hval,
        intervalIntegral.integral_congr_Ioo_of_le hab (fun _ h => he ⟨h.1,h.2.le⟩),
        intervalIntegral.integral_const,smul_eq_mul,sum_range_succ]
      push_cast
      ring
  obtain ⟨hi,he⟩ := hsum N hN le_rfl
  rw [div_self hn.ne'] at hi he
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),sum_ordered] at he
  exact ⟨hi.1,he⟩

private lemma lead_full_integral {N : ℕ} (hN : 2 ≤ N) (δ : ℝ) (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    let f := fun u => c (mIdx N u)*zeta N u*(if zeta N u ≤ δ then 1 else 0)
    Integrable f seedLaw ∧ (∫ u, f u ∂seedLaw) = max (δ-Real.exp (-Lambda N)) 0 / N := by
  intro f
  have hn := castN_pos hN
  have ha : 0 ≤ (2:ℝ)/N := by positivity
  have hb : (2:ℝ)/N ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hN)
  have hm : Measurable f :=
    (((measurable_of_countable c).comp (mIdx_meas N)).mul (zeta_meas N)).mul
      (measurable_const.ite (measurableSet_le (zeta_meas N) measurable_const) measurable_const)
  have hi : Integrable f seedLaw := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [seed_mem] with u hu
    by_cases h2 : mIdx N u = 2
    · simp [f,h2,c]
    have hz := zeta_le_one hN hu.2 h2
    have hz0 : 0 ≤ zeta N u := (Real.exp_pos _).le
    have h2' : (2:ℝ) ≤ mIdx N u := by exact_mod_cast (idx_bounds hN hu.2).1
    have hc : 0 ≤ c (mIdx N u) := div_nonneg (by linarith) (by linarith)
    have hc' : c (mIdx N u) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    dsimp [f]
    split <;> simp [abs_of_nonneg, hc, hz0]
    exact (mul_le_mul_of_nonneg_left hz hc).trans (by simpa using hc')
  refine ⟨hi, ?_⟩
  have hL : Set.EqOn f (fun _ => (0:ℝ)) (Set.Ioc 0 (2/N)) := fun u hu => by simp [f,idx_two hN hu.2,c]
  have hl : IntervalIntegrable f volume 0 (2/N) :=
    intervalIntegrable_const.congr (by simpa [Set.uIoc_of_le ha] using hL.symm)
  have hiOn : IntegrableOn f (Set.Ioc 0 1) volume := hi
  have hr : IntervalIntegrable f volume (2/N) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 (hiOn.mono_set (Set.Ioc_subset_Ioc_left ha))
  change (∫ u in Set.Ioc 0 1, f u) = _
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals hl hr,
    intervalIntegral.integral_congr_Ioo_of_le ha (fun _ h => hL ⟨h.1,h.2.le⟩)]
  simpa [f,intervalIntegral.integral_of_le hb] using lead_integral N hN δ hδ.1 hδ.2

private lemma rho_int {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    Integrable (rho v) seedLaw :=
  (integrable_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun i _ => pay_int hN v i σ))).div_const _

private lemma rev_rho {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    (MN N).rev v = ∫ u, rho v u ∂seedLaw :=
  (avg_sum (fun i => pay_int hN v i)).symm

private lemma second_sum {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (hv : v ∈ cube N) :
    (∑ j, v j) ≤ ((N:ℝ)-1)*vOrd v 1 + 1 := by
  classical
  obtain ⟨i,hi⟩ := exists_rank v (by omega : 0 < N)
  have hrest : ∑ j ∈ univ.erase i, v j ≤ ∑ _j ∈ univ.erase i, vOrd v 1 := by
    apply sum_le_sum
    intro j hj
    have hne : rank v j ≠ 0 := fun h => (mem_erase.mp hj).1 (rank_inj v (h.trans hi.symm))
    simpa only [ord_rank] using ord_anti v (by omega : 1 ≤ rank v j) (rank_lt_N v j)
  rw [sum_const, card_erase_of_mem (mem_univ i), card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at hrest
  rw [← sum_erase_add _ _ (mem_univ i)]
  exact add_le_add hrest (hv i (Set.mem_univ i)).2

/-- Theorem 8: for every `v ∈ [0, 1]^N`,
`R(v) ≥ mean(v) - e^(-Λ_N) (1 - v_(2))/N ≥ mean(v) - ε_N (1 - mean(v))`. -/
theorem MN_revenue (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℝ) (hv : v ∈ cube N) :
    mean v - Real.exp (-Lambda N) * (1 - vOrd v 1) / N ≤ (MN N).rev v ∧
      mean v - epsN N * (1 - mean v) ≤ mean v - Real.exp (-Lambda N) * (1 - vOrd v 1) / N := by
  classical
  have hn := castN_pos hN
  have hn1 : 0 < (N:ℝ)-1 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let D := 1-vOrd v 1
  let d := vOrd v 0-vOrd v 1
  let δ := d/D
  have htop := (ord_mem hv (by omega : 0 < N)).2
  have hsec := (ord_mem hv (by omega : 1 < N)).2
  have hD : 0 ≤ D := sub_nonneg.mpr hsec
  have hd : 0 ≤ d := sub_nonneg.mpr (ord_anti v (by decide : 0 ≤ 1) (by omega))
  have hdD : d ≤ D := sub_le_sub_right htop _
  have hδ : δ ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hd hD, ?_⟩
    rcases hD.eq_or_lt with h | h
    · simp [δ,← h]
    · exact (div_le_one h).2 hdD
  have hprod : δ*D = d := by
    rcases hD.eq_or_lt with h | h
    · have : d=0 := by linarith
      simp [this,← h]
    · exact div_mul_cancel₀ d h.ne'
  let F := fun u => c (mIdx N u)*zeta N u*(if zeta N u ≤ δ then 1 else 0)
  let B := fun u => vOrd v (mIdx N u-1)
  obtain ⟨hB,hBI⟩ := base_integral hN v
  obtain ⟨hF,hFI⟩ := lead_full_integral hN δ hδ
  have hAE : ∀ᵐ u ∂seedLaw, B u + D*F u ≤ rho v u := by
    filter_upwards [seed_mem] with u hu
    obtain ⟨h2,hno,hyes⟩ := rho_bounds N hN v hv u hu
    by_cases hm : mIdx N u = 2
    · simp [B,F,hm,c,h2 hm]
    have hm' : 3 ≤ mIdx N u := by have := (idx_bounds hN hu.2).1; omega
    have hc : 0 ≤ c (mIdx N u) := by
      have : (3:ℝ) ≤ mIdx N u := by exact_mod_cast hm'
      apply div_nonneg <;> linarith
    by_cases hz : zeta N u ≤ δ
    · have hlead : Lead v u := (mul_le_mul_of_nonneg_right hz hD).trans hprod.le
      simpa [B,F,hz,D,mul_comm,mul_left_comm,mul_assoc] using hyes hm' hlead
    · simp only [B,F,ite_eq_right hz,mul_zero,add_zero]
      by_cases hl : Lead v u
      · exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) hD)).trans (hyes hm' hl)
      · exact hno hm' hl
  have hpoint := integral_mono_ae (hB.add (hF.const_mul D)) (rho_int hN v) hAE
  change (∫ u, B u+D*F u ∂seedLaw) ≤ ∫ u, rho v u ∂seedLaw at hpoint
  rw [integral_add hB (hF.const_mul D), integral_const_mul, hBI, hFI, ← rev_rho hN v] at hpoint
  have hmax := mul_le_mul_of_nonneg_left (le_max_left (δ-Real.exp (-Lambda N)) 0) hD
  have hsum : mean v * N = ∑ i, v i := div_mul_cancel₀ _ hn.ne'
  refine ⟨?_, ?_⟩
  · apply le_trans _ hpoint
    rw [← mul_div_assoc, ← add_div]
    apply (le_div_iff₀ hn).2
    change (mean v - Real.exp (-Lambda N)*D/N)*N ≤ _
    rw [sub_mul, div_mul_cancel₀ _ hn.ne',hsum]
    dsimp [d] at hprod
    nlinarith
  · have hs := second_sum hN v hv
    have hb : ((N:ℝ)-1)*D ≤ N*(1-mean v) := by dsimp [D]; nlinarith
    have he := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-Lambda N)).le
    apply sub_le_sub_left
    unfold epsN
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hn hn1]
    dsimp [D] at he
    linarith

/-- Theorem 8, with Lemma 1: `M_N` has loss `ε_N` for every value law and every joint law. -/
theorem MN_hasLoss (N : ℕ) (hN : 2 ≤ N) : (MN N).HasLoss (epsN N) := by
  intro F hF π hπ
  let := hF.1
  let := hπ.1
  have hn := castN_pos hN
  have he : 0 ≤ epsN N := div_nonneg (Real.exp_pos _).le (by
    have h : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hc := coupling_cube hF hπ
  have hM := MN_admissible N hN
  have hcoord (i : Fin N) : MeasurePreserving (fun v : Fin N → ℝ => v i) π F :=
    ⟨measurable_pi_apply i, hπ.2 i⟩
  have hi (i : Fin N) : Integrable (fun v : Fin N → ℝ => v i) π :=
    (hcoord i).integrable_comp_of_integrable (unitLaw_int hF)
  have hmean : Integrable (@mean N) π := (integrable_finsetSum _ (fun i _ => hi i)).div_const _
  have hval : (∫ v, mean v ∂π) = ∫ v, v ∂F := by
    have hm (i : Fin N) : (∫ v : Fin N → ℝ, v i ∂π) = ∫ x, x ∂F := by
      have e := integral_map (μ := π) (φ := fun v : Fin N → ℝ => v i) (f := fun x : ℝ => x)
        (hcoord i).measurable.aemeasurable (by fun_prop)
      rwa [(hcoord i).map_eq, eq_comm] at e
    simp only [mean,integral_div,integral_finsetSum _ (fun i _ => hi i),hm,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hl := hmean.sub (((integrable_const 1).sub hmean).const_mul (epsN N))
  have hbound : ∀ᵐ v ∂π, mean v - epsN N*(1-mean v) ≤ (MN N).rev v :=
    hc.mono fun v hv => (MN_revenue N hN v hv).2.trans (MN_revenue N hN v hv).1
  have hr : Integrable (MN N).rev π := by
    apply (integrable_const ((N:ℝ)+epsN N)).mono' (Finset.measurable_fun_sum _
      (fun i _ => (hM.1 i).2)).aestronglyMeasurable
    filter_upwards [hc,hbound] with v hv hb
    have h0 : 0 ≤ mean v := div_nonneg (sum_nonneg fun i _ => (hv i (Set.mem_univ i)).1) hn.le
    have h1 : (MN N).rev v ≤ (N:ℝ) := by
      simpa [Mechanism.rev] using (sum_le_sum (s := univ) (fun i _ => payment_le_one hM hv i))
    rw [Real.norm_eq_abs]
    change |(MN N).rev v| ≤ (N : ℝ) + epsN N
    exact abs_le.mpr ⟨by nlinarith [mul_nonneg h0 he], by linarith⟩
  refine ⟨hr, ?_⟩
  have hh := integral_mono_ae hl hr hbound
  have hi1 : Integrable (fun v => 1-mean v) π := (integrable_const 1).sub hmean
  change (∫ v, mean v - epsN N*(1-mean v) ∂π) ≤ _ at hh
  rw [integral_sub hmean (hi1.const_mul (epsN N)),integral_const_mul,
    integral_sub (integrable_const _) hmean, hval, integral_const, probReal_univ, one_smul] at hh
  rwa [integral_sub (integrable_const _) (unitLaw_int hF), integral_const, probReal_univ, one_smul]

/-! ## Theorem 1 and its Corollary -/

private lemma epsN_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ epsN N := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  exact div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h)

private lemma epsN_mem {N : ℕ} (hN : 2 ≤ N) :
    epsN N ∈ {ε | 0 ≤ ε ∧ ∃ M : Mechanism N, M.Admissible ∧ M.HasLoss ε} :=
  ⟨epsN_nonneg hN, MN N, MN_admissible N hN, MN_hasLoss N hN⟩

/-- Theorem 1: every `Φ_N(x)`, `0 < x < 1`, is a lower bound on `ε*_N`. -/
theorem Phi_le_epsStar (N : ℕ) (hN : 2 ≤ N) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Phi N x ≤ epsStar N := by
  apply le_csInf ⟨epsN N, epsN_mem hN⟩
  rintro ε ⟨_, M, hM, hε⟩
  exact loss_ge_Phi N hN M hM ε hε x hx0 hx1

/-- Theorem 1: for every `N ≥ 2`,
`e^-N < e^-N/(1 - (N+1)e^-N) ≤ ε*_N ≤ e^(-Λ_N)/(N-1) = e^(1+H_{N-1}) e^-N/(N-1)`. -/
theorem epsStar_bounds (N : ℕ) (hN : 2 ≤ N) :
    Real.exp (-N) < Real.exp (-N) / (1 - (N + 1) * Real.exp (-N)) ∧
      Real.exp (-N) / (1 - (N + 1) * Real.exp (-N)) ≤ epsStar N ∧
      epsStar N ≤ epsN N ∧
      epsN N = Real.exp (1 + H (N - 1)) * Real.exp (-N) / ((N : ℝ) - 1) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨_, _, hlt, hle⟩ := Phi_exp_neg N hN
  refine ⟨hlt, hle.trans (Phi_le_epsStar N hN _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith))), csInf_le ⟨0, fun _ h => h.1⟩ (epsN_mem hN), ?_⟩
  rw [epsN, Lambda_eq N hN, ← Real.exp_add]
  congr 2
  ring

/-- The Corollary: `N - 1 - (H_{N-1} - ln(N-1)) ≤ ln(1/ε*_N) < N`, and `N - 2 ≤ ln(1/ε*_N)`. -/
theorem log_inv_epsStar (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) - 1 - (H (N - 1) - Real.log ((N : ℝ) - 1)) ≤ Real.log (1 / epsStar N) ∧
      Real.log (1 / epsStar N) < N ∧
      (N : ℝ) - 2 ≤ Real.log (1 / epsStar N) := by
  have hden : 0 < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  obtain ⟨hlt, hlo, hup, _⟩ := epsStar_bounds N hN
  have hs := (Real.exp_pos _).trans (hlt.trans_le hlo)
  have hu : 0 < epsN N := hs.trans_le hup
  have hu' := Real.log_le_log hs hup
  rw [epsN, Real.log_div (Real.exp_ne_zero _) hden.ne', Real.log_exp, Lambda_eq N hN] at hu'
  have hl := Real.log_lt_log (Real.exp_pos _) (hlt.trans_le hlo)
  rw [Real.log_exp] at hl
  have hh := harmonic_le_one_add_log (N-1)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hh
  rw [one_div, Real.log_inv]
  unfold H at *
  simp only [one_div] at *
  exact ⟨by linarith, by linarith, by linarith⟩

end MaxminRate
