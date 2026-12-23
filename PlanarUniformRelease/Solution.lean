module
public import Mathlib

@[expose] public section

/- Explicit harmonic tilt of projected sphere area. -/

section MixedFormulaSection

set_option maxHeartbeats 2000000
open scoped BigOperators
namespace PlanarUniform

noncomputable def b (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4^k
noncomputable def c (k : ℕ) : ℝ := Real.sqrt (((4 : ℝ)*k+1)/2) * b k
noncomputable def delta (k : ℕ) : ℝ := 1 / ((4*(k:ℝ)+1)*(2*k+2)^2)

theorem b_pos (k : ℕ) : 0 < b k := by
  unfold b Nat.centralBinom
  have h : 0 < (2*k).choose k := Nat.choose_pos (by omega)
  exact div_pos (by exact_mod_cast h) (by positivity)

theorem c_pos (k : ℕ) : 0 < c k := by
  unfold c
  exact mul_pos (Real.sqrt_pos.2 (by positivity)) (b_pos k)

theorem b_succ (k : ℕ) :
    b (k+1) = b k * ((2*(k:ℝ)+1)/(2*k+2)) := by
  have hh := Nat.succ_mul_centralBinom_succ k
  have h : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
      2 * (2*(k:ℝ)+1) * (Nat.centralBinom k : ℝ) := by exact_mod_cast hh
  unfold b
  rw [pow_succ]
  field_simp
  nlinarith

theorem c_sq (k : ℕ) : c k ^ 2 = ((4*(k:ℝ)+1)/2) * b k ^ 2 := by
  unfold c
  rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem c_one_sq : c 1 ^ 2 = 5/8 := by
  rw [c_sq]
  norm_num [b, Nat.centralBinom, Nat.choose]

theorem c_ratio (k : ℕ) :
    c (k+1)^2 = c k^2 * (1 + delta k) := by
  rw [c_sq, c_sq, b_succ]
  unfold delta
  push_cast
  field_simp
  ring

theorem delta_pos (k : ℕ) : 0 < delta k := by
  unfold delta
  positivity

theorem c_mono_step (k : ℕ) : c k ≤ c (k+1) := by
  have h1 := c_pos k
  have h2 := c_pos (k+1)
  have h3 := delta_pos k
  have h4 := c_ratio k
  nlinarith [mul_nonneg (sq_nonneg (c k)) h3.le]

theorem c_mono : Monotone c := monotone_nat_of_le_succ c_mono_step

noncomputable def envelope (k : ℕ) : ℝ := 10*k/(15*k+1)

theorem envelope_ratio (k : ℕ) (hk : 1 ≤ k) :
    envelope k * (1 + delta k) ≤ envelope (k+1) := by
  unfold envelope delta
  push_cast
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ (k:ℝ)-1 := by linarith
  field_simp
  nlinarith [sq_nonneg ((k:ℝ)-1), mul_nonneg h0 (sq_nonneg ((k:ℝ)-1)),
    mul_nonneg (sq_nonneg ((k:ℝ)-1)) (sq_nonneg ((k:ℝ)-1))]

theorem c_envelope (k : ℕ) (hk : 1 ≤ k) : c k^2 ≤ envelope k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      rw [c_one_sq]
      norm_num [envelope]
    · have hk' : 1 ≤ k := by omega
      rw [c_ratio]
      exact le_trans (mul_le_mul_of_nonneg_right (ih hk') (by have := delta_pos k; positivity))
        (envelope_ratio k hk')

theorem c_sq_bound (k : ℕ) (hk : 1 ≤ k) : c k^2 ≤ 2/3 := by
  refine le_trans (c_envelope k hk) ?_
  unfold envelope
  apply (div_le_iff₀ (by positivity)).2
  linarith

theorem c_bound (k : ℕ) (hk : 1 ≤ k) : c k ≤ Real.sqrt (2/3) := by
  exact (Real.le_sqrt (c_pos k).le (by positivity)).2 (c_sq_bound k hk)

theorem delta_weight_bound (k : ℕ) (hk : 1 ≤ k) :
    (k:ℝ)*delta k ≤ (1/16:ℝ)*(1/k - 1/(k+1)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold delta
  field_simp
  nlinarith [sq_nonneg ((k:ℝ)), mul_nonneg (by positivity : 0 ≤ (k:ℝ)) (sq_nonneg (k:ℝ))]

theorem c_step_bound (k : ℕ) (hk : 1 ≤ k) : c (k+1) - c k ≤ delta k / 2 := by
  have hp := c_pos k
  have hm := c_mono_step k
  have hb := c_sq_bound k hk
  have hr := c_ratio k
  have hd := delta_pos k
  have hc : c k ≤ 1 := by nlinarith
  have hmul : (c (k+1) - c k) * (2*c k) ≤ delta k * c k^2 := by
    nlinarith [sq_nonneg (c (k+1) - c k)]
  have hc' : delta k * c k^2 ≤ delta k * c k := by
    nlinarith [mul_nonneg hd.le (mul_nonneg hp.le (sub_nonneg.mpr hc))]
  have hh := le_trans hmul hc'
  apply (le_of_mul_le_mul_right ?_ hp)
  nlinarith

noncomputable def tail (k : ℕ) : ℝ := 1/(32*(k:ℝ)*(k+1))

theorem delta_tail_bound (k : ℕ) (hk : 1 ≤ k) :
    delta k/2 ≤ tail k - tail (k+1) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold delta tail
  push_cast
  field_simp
  nlinarith [sq_nonneg (k:ℝ), mul_nonneg (by positivity : 0 ≤ (k:ℝ)) (sq_nonneg (k:ℝ)),
    mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg (k:ℝ))]

theorem tail_control_step (k : ℕ) (hk : 1 ≤ k) :
    c (k+1) + tail (k+1) ≤ c k + tail k := by
  have h := c_step_bound k hk
  have h' := delta_tail_bound k hk
  linarith

theorem tail_control (k j : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) :
    c j + tail j ≤ c k + tail k := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hh : k ≤ j
    · exact le_trans (tail_control_step j (by omega)) (ih hh)
    · have eq : k = j+1 := by omega
      subst k
      exact le_rfl

noncomputable def cStar : ℝ := sSup (Set.range c)

theorem c_bdd : BddAbove (Set.range c) := by
  refine ⟨Real.sqrt (2/3), ?_⟩
  rintro _ ⟨k,rfl⟩
  by_cases hk : 1 ≤ k
  · exact c_bound k hk
  · have hz : k=0 := by omega
    subst k
    exact (c_mono_step 0).trans (c_bound 1 (by omega))

theorem c_le_star (k : ℕ) : c k ≤ cStar := le_csSup c_bdd ⟨k,rfl⟩

theorem star_bound : cStar ≤ Real.sqrt (2/3) := by
  apply csSup_le (Set.range_nonempty c)
  rintro _ ⟨k,rfl⟩
  by_cases hk : 1 ≤ k
  · exact c_bound k hk
  · have hz : k=0 := by omega
    subst k
    exact (c_mono_step 0).trans (c_bound 1 (by omega))

theorem star_sub_bound (k : ℕ) (hk : 1 ≤ k) :
    cStar - c k ≤ tail k := by
  suffices hh : cStar ≤ c k + tail k by linarith
  apply csSup_le (Set.range_nonempty c)
  rintro _ ⟨j,rfl⟩
  by_cases hkj : k ≤ j
  · have h := tail_control k j hk hkj
    have ht : 0 ≤ tail j := by unfold tail; positivity
    linarith
  · have h := c_mono (show j ≤ k by omega)
    have ht : 0 ≤ tail k := by unfold tail; positivity
    linarith

theorem tail_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, tail (k+1)) = (1/32:ℝ)*(1-1/((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold tail
    push_cast
    field_simp
    ring

theorem deficits_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (cStar - c (k+1)) ≤ 1/32 := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, tail (k+1) := Finset.sum_le_sum fun k _ => star_sub_bound (k+1) (by omega)
    _ = (1/32:ℝ)*(1-1/((n:ℝ)+1)) := tail_sum n
    _ ≤ 1/32 := by
      have h : 0 ≤ (1:ℝ)/((n:ℝ)+1) := by positivity
      linarith

theorem deficits_nonneg (k : ℕ) : 0 ≤ cStar - c (k+1) := sub_nonneg.mpr (c_le_star _)

theorem deficits_summable : Summable (fun k : ℕ => cStar - c (k+1)) :=
  summable_of_sum_range_le deficits_nonneg deficits_sum

theorem deficits_tsum : ∑' k : ℕ, (cStar - c (k+1)) ≤ 1/32 :=
  deficits_summable.tsum_le_of_sum_range_le deficits_sum

theorem residual_constant : 5/48 < 1 - cStar - 2*(∑' k : ℕ, (cStar - c (k+1))) := by
  have hs : Real.sqrt (2/3) < 5/6 := by
    apply (Real.sqrt_lt' (by norm_num)).2
    norm_num
  linarith [star_bound, deficits_tsum]

/-- The exact residual kernel, with the closed disk allowed. -/
noncomputable def residual (z : ℂ) : ℝ :=
  ∑' k : ℕ, (cStar - c (k+1)) * (z^(2*(k+1))).re

theorem residual_summable (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Summable (fun k : ℕ => (cStar - c (k+1)) * (z^(2*(k+1))).re) := by
  apply Summable.of_norm_bounded deficits_summable
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (deficits_nonneg k)]
  have h : |(z^(2*(k+1))).re| ≤ 1 := by
    calc
      _ ≤ ‖z^(2*(k+1))‖ := Complex.abs_re_le_norm _
      _ = ‖z‖^(2*(k+1)) := norm_pow _ _
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  simpa using mul_le_mul_of_nonneg_left h (deficits_nonneg k)

theorem residual_upper (z : ℂ) (hz : ‖z‖ ≤ 1) :
    residual z ≤ ∑' k : ℕ, (cStar - c (k+1)) := by
  unfold residual
  apply Summable.tsum_le_tsum _ (residual_summable z hz) deficits_summable
  intro k
  have h : (z^(2*(k+1))).re ≤ 1 := by
    calc
      _ ≤ ‖z^(2*(k+1))‖ := Complex.re_le_norm _
      _ = ‖z‖^(2*(k+1)) := norm_pow _ _
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  simpa using mul_le_mul_of_nonneg_left h (deficits_nonneg k)

theorem cStar_nonneg : 0 ≤ cStar := (c_pos 1).le.trans (c_le_star 1)

noncomputable def H (z : ℂ) : ℝ :=
    1 + 2 * (∑' k : ℕ, c (k+1) * (z^(2*(k+1))).re)

theorem re_geo_hasSum (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (z^(2*(k+1))).re) ((z^2 / (1-z^2)).re) := by
  have hww : ‖z^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have h := (hasSum_geometric_of_norm_lt_one hww).mul_left (z^2)
  have h' := Complex.reCLM.hasSum h
  convert h' using 1
  · funext k
    simp [pow_mul, pow_succ', Complex.reCLM_apply]
  · simp [div_eq_mul_inv]

theorem H_decomposition (z : ℂ) (hz : ‖z‖ < 1) :
    H z = cStar * (1 + 2*(z^2/(1-z^2)).re) + (1-cStar) - 2*residual z := by
  have hgeo := (re_geo_hasSum z hz).mul_left cStar
  have hres := residual_summable z hz.le
  have hfun : (fun k : ℕ => c (k+1) * (z^(2*(k+1))).re) =
      (fun k : ℕ => cStar * (z^(2*(k+1))).re -
        (cStar-c (k+1))*(z^(2*(k+1))).re) := by
    funext k
    ring
  unfold H residual
  rw [hfun, hgeo.summable.tsum_sub hres, hgeo.tsum_eq]
  ring

theorem geo_kernel_nonneg (w : ℂ) (hw : ‖w‖ < 1) :
    0 ≤ 1 + 2*(w/(1-w)).re := by
  have hne : 1-w ≠ 0 := by
    intro heq
    have hh : w=1 := (sub_eq_zero.mp heq).symm
    subst w
    simp at hw
  have hn : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr hne
  rw [Complex.div_re]
  have hnorm : w.re*w.re + w.im*w.im = ‖w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  field_simp
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.normSq_apply]
  nlinarith [norm_nonneg w]

theorem H_positive (z : ℂ) (hz : ‖z‖ < 1) : 5/48 < H z := by
  rw [H_decomposition z hz]
  have hw : ‖z^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hgeo := geo_kernel_nonneg (z^2) hw
  have hterm := mul_nonneg cStar_nonneg hgeo
  have hres := residual_upper z hz.le
  linarith [residual_constant]

#print axioms H_positive
#print axioms H_decomposition
#print axioms residual_constant
#print axioms deficits_summable
#print axioms c_ratio
#print axioms c_sq_bound
#print axioms delta_weight_bound
#print axioms c_step_bound
end PlanarUniform


set_option maxHeartbeats 2500000
open MeasureTheory
open scoped BigOperators
namespace PlanarUniformAngular

noncomputable def wave (m : ℕ) (x : ℝ) : ℂ := Complex.exp ((m:ℂ)*Complex.I*(x:ℂ))

theorem waveIntegral (m : ℕ) (hm : 0 < m) :
    (∫ x in 0..(2*Real.pi), wave m x) = 0 := by
  unfold wave
  rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0) Complex.I_ne_zero)]
  have h : Complex.exp ((m:ℂ)*Complex.I*((2*Real.pi:ℝ):ℂ)) = 1 := by
    push_cast
    rw [show (m:ℂ)*Complex.I*(2*(Real.pi:ℂ)) = (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I m
  rw [h]
  simp

noncomputable def term (a : ℕ → ℝ) (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
    a k * r^(2*(k+1)) * (wave (2*(k+1)) x).re

theorem term_cont (a : ℕ → ℝ) (r : ℝ) (k : ℕ) : Continuous (term a r k) := by
  unfold term wave
  fun_prop

theorem termIntegral (a : ℕ → ℝ) (r : ℝ) (k : ℕ) :
    (∫ x in 0..(2*Real.pi), term a r k x) = 0 := by
  unfold term
  rw [intervalIntegral.integral_const_mul]
  change a k*r^(2*(k+1))*(∫ x in 0..(2*Real.pi), Complex.reCLM (wave (2*(k+1)) x))=0
  have hi : IntervalIntegrable (wave (2*(k+1))) volume 0 (2*Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  rw [Complex.reCLM.intervalIntegral_comp_comm hi, waveIntegral _ (by omega)]
  simp

theorem waveNorm (m : ℕ) (x : ℝ) : ‖wave m x‖ = 1 := by
  unfold wave
  rw [show (m:ℂ)*Complex.I*(x:ℂ) = ((m:ℝ)*x:ℝ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem term_bound (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ k, |a k| ≤ 1) (k : ℕ) (x : ℝ) : ‖term a r k x‖ ≤ r^(2*(k+1)) := by
  have h : |(wave (2*(k+1)) x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (waveNorm _ _)
  unfold term
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r^(2*(k+1)))]
  calc
    _ ≤ 1*r^(2*(k+1))*1 := by gcongr; exact ha k
    _ = _ := by ring

noncomputable def angular (a : ℕ → ℝ) (r x : ℝ) : ℝ :=
    1 + 2*(∑' k : ℕ, term a r k x)

theorem angular_integral (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ k, |a k| ≤ 1) :
    (∫ x in 0..(2*Real.pi), angular a r x) = 2*Real.pi := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) (2*Real.pi))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hgeo : Summable (fun k : ℕ => r^(2*(k+1))) := by
    have hh : ‖r^2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; nlinarith
    convert ((hasSum_geometric_of_norm_lt_one hh).mul_left (r^2)).summable using 1
    funext k
    rw [pow_mul, pow_succ']
  have hsum (x : ℝ) : Summable (fun k : ℕ => term a r k x) :=
    Summable.of_norm_bounded hgeo fun k => term_bound a r hr ha k x
  have h_meas : Measurable (fun x : ℝ => ∑' k : ℕ, term a r k x) :=
    Measurable.tsum fun k => (term_cont a r k).measurable
  have h_bound (x : ℝ) : ‖∑' k : ℕ, term a r k x‖ ≤ ∑' k : ℕ, r^(2*(k+1)) :=
    (norm_tsum_le_tsum_norm (hsum x).norm).trans (Summable.tsum_le_tsum (fun k => term_bound a r hr ha k x) (hsum x).norm hgeo)
  have h_int : Integrable (fun x : ℝ => ∑' k : ℕ, term a r k x) μ :=
    (integrable_const (∑' k : ℕ, r^(2*(k+1)))).mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall h_bound)
  have hx : ∫ x : ℝ, (∑' k : ℕ, term a r k x) ∂μ = 0 := by
    have ht := hasSum_integral_of_dominated_convergence (μ:=μ) (F:=fun k x => term a r k x)
      (f:=fun x => ∑' k : ℕ, term a r k x)
      (fun k _ => r^(2*(k+1)))
      (fun k => (term_cont a r k).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall (term_bound a r hr ha k))
      (Filter.Eventually.of_forall (fun _ => hgeo)) (integrable_const _)
      (Filter.Eventually.of_forall fun x => (hsum x).hasSum)
    have hzero (k : ℕ) : ∫ x, term a r k x ∂μ = 0 := by
      unfold μ
      rw [← intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi), termIntegral]
    simpa only [hzero, tsum_zero] using ht.tsum_eq.symm
  unfold angular
  rw [intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)]
  change (∫ x : ℝ, 1+2*(∑' k : ℕ, term a r k x) ∂μ) = _
  rw [integral_add (integrable_const _) (h_int.const_mul _), MeasureTheory.integral_const_mul, hx]
  unfold μ
  simp [Real.pi_nonneg]

#print axioms angular_integral
end PlanarUniformAngular


namespace PlanarUniform
noncomputable def polar (r x : ℝ) : ℂ := (r:ℂ) * Complex.exp ((x:ℂ)*Complex.I)
theorem polar_norm (r x : ℝ) : ‖polar r x‖ = |r| := by
  unfold polar
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
theorem H_polar (r x : ℝ) :
    H (polar r x) = PlanarUniformAngular.angular (fun k => c (k+1)) r x := by
  unfold H PlanarUniformAngular.angular
  congr 2
  apply tsum_congr
  intro k
  unfold PlanarUniformAngular.term PlanarUniformAngular.wave polar
  rw [mul_pow, ← Complex.exp_nat_mul]
  rw [show ((2*(k+1):ℕ):ℂ)*((x:ℂ)*Complex.I) =
      ((2*(k+1):ℕ):ℂ)*Complex.I*(x:ℂ) by ring]
  rw [show (r:ℂ)^(2*(k+1)) = ((r^(2*(k+1)):ℝ):ℂ) by norm_cast, Complex.mul_re]
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  push_cast
  ring
theorem H_angular_integral (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫ x in 0..(2*Real.pi), H (polar r x)) = 2*Real.pi := by
  simp_rw [H_polar]
  apply PlanarUniformAngular.angular_integral _ r hr hr1
  intro k
  rw [abs_of_nonneg (c_pos (k+1)).le]
  have h := c_sq_bound (k+1) (by omega)
  have hc := c_pos (k+1)
  nlinarith
end PlanarUniform
#print axioms PlanarUniform.H_angular_integral

open MeasureTheory
namespace PlanarUniform
noncomputable def radius (t : ℝ) : ℝ := if t=0 then 0 else Real.sqrt (1-t^2)
theorem radius_nonneg (t : ℝ) : 0 ≤ radius t := by
  unfold radius
  split <;> positivity
theorem radius_lt_one (t : ℝ) : radius t < 1 := by
  unfold radius
  split
  · norm_num
  · apply (Real.sqrt_lt' (by norm_num)).2
    nlinarith [sq_pos_of_ne_zero (by assumption : t ≠ 0)]
noncomputable def direction (p : ℝ × ℝ) : ℂ := polar (radius p.1) p.2
theorem direction_measurable : Measurable direction := by
  have h : Measurable radius := by
    unfold radius
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  unfold direction polar
  fun_prop
theorem H_measurable : Measurable H := by
  unfold H
  exact measurable_const.add (measurable_const.mul (Measurable.tsum (fun k => by fun_prop)))
noncomputable def heightMeasure : Measure ℝ := volume.restrict (Set.Ioc (-1) 1)
noncomputable def angleMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 (2*Real.pi))
noncomputable def physicalJoint : Measure (ℝ × ℝ) :=
    (heightMeasure.prod angleMeasure).withDensity (fun p => ENNReal.ofReal (H (direction p)))
theorem physicalJoint_mass : physicalJoint Set.univ = ENNReal.ofReal (4*Real.pi) := by
  unfold physicalJoint
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (H (direction p))) (heightMeasure.prod angleMeasure) := (H_measurable.comp direction_measurable).ennreal_ofReal.aemeasurable
  rw [lintegral_prod (μ:=heightMeasure) (ν:=angleMeasure) _ hmeas]
  have hh (t : ℝ) : (∫⁻ x, ENNReal.ofReal (H (direction (t,x))) ∂angleMeasure) = ENNReal.ofReal (2*Real.pi) := by
    have h := H_angular_integral (radius t) (radius_nonneg _) (radius_lt_one _)
    rw [intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)] at h
    change (∫ x, H (direction (t,x)) ∂angleMeasure) = _ at h
    have hi := Integrable.of_integral_ne_zero (h.trans_ne (by positivity : 2*Real.pi ≠ 0))
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · rw [h]
    · exact Filter.Eventually.of_forall fun x => (lt_trans (by norm_num) (H_positive _ (by
        change ‖polar (radius t) x‖ < 1
        rw [polar_norm, abs_of_nonneg (radius_nonneg _)]
        exact radius_lt_one _))).le
  simp_rw [hh]
  rw [lintegral_const]
  unfold heightMeasure
  simp
  norm_num
  ring
noncomputable def planarMeasure : Measure ℂ :=
  Measure.map (fun p => direction p / 2) ((ENNReal.ofReal (4*Real.pi))⁻¹ • physicalJoint)
theorem planarMeasure_probability : IsProbabilityMeasure planarMeasure := by
  constructor
  unfold planarMeasure
  rw [Measure.map_apply ((direction_measurable.div_const _)) MeasurableSet.univ]
  simp only [Set.preimage_univ, smul_apply, smul_eq_mul, physicalJoint_mass]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
#print axioms planarMeasure_probability
end PlanarUniform

namespace PlanarUniform
theorem direction_norm_lt_one (p : ℝ × ℝ) : ‖direction p‖<1 := by
  unfold direction
  rw [polar_norm,abs_of_nonneg (radius_nonneg _)]
  exact radius_lt_one _
noncomputable def unscaledMeasure : Measure ℂ :=
  Measure.map direction ((ENNReal.ofReal (4*Real.pi))⁻¹ • physicalJoint)
theorem unscaled_probability : IsProbabilityMeasure unscaledMeasure := by
  constructor
  unfold unscaledMeasure
  rw [Measure.map_apply direction_measurable MeasurableSet.univ]
  simp only [Set.preimage_univ, smul_apply, smul_eq_mul, physicalJoint_mass]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
theorem unscaled_support : unscaledMeasure {z | 1<‖z‖}=0 := by
  unfold unscaledMeasure
  rw [Measure.map_apply direction_measurable (measurableSet_lt measurable_const continuous_norm.measurable)]
  have h : direction ⁻¹' {z : ℂ | 1<‖z‖}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (not_lt_of_ge (direction_norm_lt_one p).le) hp
  rw [h]
  simp
theorem planar_is_scaled : planarMeasure=Measure.map (fun z : ℂ=>z/2) unscaledMeasure := by
  unfold planarMeasure unscaledMeasure
  have h : Measurable (fun z : ℂ => z/2) := by fun_prop
  rw [Measure.map_map h direction_measurable]
  rfl
#print axioms unscaled_probability
#print axioms unscaled_support
#print axioms planar_is_scaled
end PlanarUniform

namespace PlanarUniform
theorem unscaled_mixed_fubini (a b : ℕ) :
    (∫ z, z^a*(star z)^b ∂unscaledMeasure) =
      ((4*Real.pi)⁻¹:ℝ) • (∫ t, ∫ x, (H (direction (t,x))) •
        ((direction (t,x))^a*(star (direction (t,x)))^b) ∂angleMeasure ∂heightMeasure) := by
  unfold unscaledMeasure
  rw [integral_map direction_measurable.aemeasurable (by fun_prop), integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity : 0≤4*Real.pi)]
  have hmeas : Measurable (fun p => ENNReal.ofReal (H (direction p))) :=
    (H_measurable.comp direction_measurable).ennreal_ofReal
  have hn (p : ℝ × ℝ) : 0≤H (direction p) := (lt_trans (by norm_num) (H_positive _ (direction_norm_lt_one _))).le
  have hfin : IsFiniteMeasure physicalJoint := ⟨by rw [physicalJoint_mass]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun p => (direction p)^a*(star (direction p))^b) physicalJoint := by
    have hd : Measurable direction := direction_measurable
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro p
    rw [norm_mul,norm_pow,norm_pow,norm_star]
    calc
      _ ≤ 1*1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) (direction_norm_lt_one p).le)
        (pow_le_one₀ (norm_nonneg _) (direction_norm_lt_one p).le) (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have htop : ∀ᵐ p ∂heightMeasure.prod angleMeasure, ENNReal.ofReal (H (direction p)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold physicalJoint at hi ⊢
  rw [integral_withDensity_eq_integral_toReal_smul hmeas htop]
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  apply congrArg _
  have hif := (integrable_withDensity_iff_integrable_smul' hmeas htop).mp hi
  simp_rw [ENNReal.toReal_ofReal (hn _)] at hif
  have : IsFiniteMeasure angleMeasure := by unfold angleMeasure; infer_instance
  have : IsFiniteMeasure heightMeasure := by unfold heightMeasure; infer_instance
  exact integral_prod _ hif
#print axioms unscaled_mixed_fubini
end PlanarUniform


set_option maxHeartbeats 2500000
open MeasureTheory
namespace PlanarUniformFourier
noncomputable def wave (m : ℤ) (x : ℝ) : ℂ := Complex.exp ((m:ℂ)*Complex.I*(x:ℂ))
theorem wave_add (m k : ℤ) (x : ℝ) : wave m x*wave k x=wave (m+k) x := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring
theorem waveIntegral (m : ℤ) :
    (∫ x in 0..(2*Real.pi), wave m x) = if m=0 then (2*Real.pi:ℝ) else 0 := by
  by_cases hm : m=0
  · subst m
    simp [wave]
  · unfold wave
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm : (m:ℂ) ≠ 0) Complex.I_ne_zero)]
    have h : Complex.exp ((m:ℂ)*Complex.I*((2*Real.pi:ℝ):ℂ)) = 1 := by
      push_cast
      rw [show (m:ℂ)*Complex.I*(2*(Real.pi:ℂ)) = (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h]
    simp [hm]
theorem wave_conj (m : ℤ) (x : ℝ) : star (wave m x)=wave (-m) x := by
  unfold wave
  change (starRingEnd ℂ) (Complex.exp ((m:ℂ)*Complex.I*(x:ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp
theorem wave_re (m : ℤ) (x : ℝ) : ((wave m x).re:ℂ)=(wave m x+wave (-m) x)/2 := by
  rw [← wave_conj]
  have h : wave m x + star (wave m x) = 2 * ((wave m x).re:ℂ) := by simpa using Complex.add_conj (wave m x)
  linear_combination -h/2
end PlanarUniformFourier

namespace PlanarUniformFourier
theorem wave_norm (m : ℤ) (x : ℝ) : ‖wave m x‖=1 := by
  unfold wave
  rw [show (m:ℂ)*Complex.I*(x:ℂ)=((m:ℝ)*x:ℝ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
theorem wave_cont (m : ℤ) : Continuous (wave m) := by unfold wave; fun_prop
noncomputable def term (a : ℕ→ℝ) (r : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (a k * r^(2*(k+1)):ℝ)*(wave (2*(k+1):ℕ) x+wave (-(2*(k+1):ℕ):ℤ) x)
theorem term_integral (a : ℕ→ℝ) (r : ℝ) (m : ℤ) (k : ℕ) :
    (∫ x in 0..(2*Real.pi), wave m x*term a r k x) =
      (a k * r^(2*(k+1)):ℝ)*((if m+(2*(k+1):ℕ)=0 then (2*Real.pi:ℝ) else 0:ℂ) +
       (if m-(2*(k+1):ℕ)=0 then (2*Real.pi:ℝ) else 0:ℂ)) := by
  unfold term
  have h (x : ℝ) : wave m x *
      ((↑(a k * r ^ (2 * (k + 1))) : ℂ) *
       (wave (↑(2 * (k + 1))) x + wave (-↑(2 * (k + 1))) x)) =
      (a k * r^(2*(k+1)):ℝ) * (wave (m+(2*(k+1):ℕ)) x + wave (m-(2*(k+1):ℕ)) x) := by
    rw [show m-(2*(k+1):ℕ)=m+(-(2*(k+1):ℕ):ℤ) by ring,
      ← wave_add, ← wave_add]
    push_cast
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((wave_cont _).intervalIntegrable _ _) ((wave_cont _).intervalIntegrable _ _)]
  simp_rw [waveIntegral]
  split_ifs <;> simp
#print axioms term_integral
end PlanarUniformFourier

namespace PlanarUniformFourier
theorem term_cont (a : ℕ→ℝ) (r : ℝ) (k : ℕ) : Continuous (term a r k) := by
  unfold term wave
  fun_prop
theorem term_bound (a : ℕ→ℝ) (r : ℝ) (hr : 0≤r) (ha : ∀ k, |a k|≤1)
    (k : ℕ) (x : ℝ) : ‖term a r k x‖≤2*r^(2*(k+1)) := by
  unfold term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0≤r^(2*(k+1)))]
  calc
    _ ≤ 1*r^(2*(k+1))*(‖wave (2*(k+1):ℕ) x‖+‖wave (-(2*(k+1):ℕ):ℤ) x‖) := by
      gcongr
      · exact ha k
      · exact norm_add_le _ _
    _ = _ := by simp only [wave_norm]; ring
noncomputable def angular (a : ℕ→ℝ) (r x : ℝ) : ℂ := 1+∑' k, term a r k x
theorem weightedIntegral (a : ℕ→ℝ) (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (ha : ∀ k, |a k|≤1) (m : ℤ) :
    (∫ x in 0..(2*Real.pi), wave m x*angular a r x) =
      (∫ x in 0..(2*Real.pi), wave m x) +
      ∑' k, (∫ x in 0..(2*Real.pi), wave m x*term a r k x) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) (2*Real.pi))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hgeo : Summable (fun k : ℕ => 2*r^(2*(k+1))) := by
    have hh : ‖r^2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; nlinarith
    convert ((hasSum_geometric_of_norm_lt_one hh).mul_left (2*r^2)).summable using 1
    funext k
    rw [pow_mul,pow_succ']
    ring
  have hs (x : ℝ) : Summable (fun k : ℕ => term a r k x) :=
    Summable.of_norm_bounded hgeo fun k => term_bound a r hr ha k x
  have hprod (k : ℕ) (x : ℝ) : ‖wave m x * term a r k x‖ ≤ 2*r^(2*(k+1)) := by
    rw [norm_mul,wave_norm,one_mul]
    exact term_bound a r hr ha k x
  have hsum := hasSum_integral_of_dominated_convergence
    (μ:=μ) (F:=fun k x => wave m x * term a r k x)
    (f:=fun x => wave m x * (∑' k, term a r k x))
    (fun k _ => 2*r^(2*(k+1)))
    (fun k => ((wave_cont m).mul (term_cont a r k)).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall (hprod k))
    (Filter.Eventually.of_forall (fun _ => hgeo)) (integrable_const _)
    (Filter.Eventually.of_forall fun x => (hs x).hasSum.mul_left (wave m x))
  have hw : Integrable (wave m) μ := by
    unfold μ
    exact ((wave_cont m).intervalIntegrable 0 (2*Real.pi)).1
  have ht : Integrable (fun x => wave m x*(∑' k, term a r k x)) μ := by
    apply (integrable_const (∑' k, 2*r^(2*(k+1)) : ℝ)).mono'
    · exact ((wave_cont m).measurable.mul (Measurable.tsum fun k => (term_cont a r k).measurable)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul,wave_norm,one_mul]
      exact (norm_tsum_le_tsum_norm (hs x).norm).trans (Summable.tsum_le_tsum (fun k => term_bound a r hr ha k x) (hs x).norm hgeo)
  simp_rw [intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)]
  change (∫ x, wave m x * angular a r x ∂μ) = (∫ x, wave m x ∂μ)+∑' k, ∫ x, wave m x*term a r k x ∂μ
  simp_rw [angular,mul_add,mul_one]
  rw [integral_add hw ht,hsum.tsum_eq]
#print axioms weightedIntegral
end PlanarUniformFourier

namespace PlanarUniformFourier
theorem weightedIntegral_zero (a : ℕ→ℝ) (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (ha : ∀ k, |a k|≤1) :
    (∫ x in 0..(2*Real.pi), wave 0 x*angular a r x) = (2*Real.pi:ℝ) := by
  rw [weightedIntegral a r hr hr1 ha, waveIntegral]
  have ht (k : ℕ) : (∫ x in 0..(2*Real.pi), wave 0 x*term a r k x)=0 := by
    rw [term_integral]
    have h : ((2*(k+1):ℕ):ℤ)≠0 := by omega
    split_ifs <;> simp_all
  simp [ht]
theorem weightedIntegral_pos_even (a : ℕ→ℝ) (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (ha : ∀ k, |a k|≤1) (j : ℕ) :
    (∫ x in 0..(2*Real.pi), wave (2*(j+1):ℕ) x*angular a r x) =
      (a j*r^(2*(j+1))*(2*Real.pi):ℝ) := by
  rw [weightedIntegral a r hr hr1 ha, waveIntegral]
  have hj : ((2*(j+1):ℕ):ℤ)≠0 := by omega
  simp only [ite_eq_right hj, Complex.ofReal_zero, zero_add]
  rw [tsum_eq_single j]
  · rw [term_integral]
    have h : ((2*(j+1):ℕ):ℤ)+((2*(j+1):ℕ):ℤ) ≠ 0 := by omega
    rw [ite_eq_right h, sub_self, ite_eq_left rfl]
    push_cast
    ring
  · intro k hkj
    rw [term_integral]
    have h1 : ((2*(j+1):ℕ):ℤ)+((2*(k+1):ℕ):ℤ) ≠ 0 := by omega
    have h2 : ((2*(j+1):ℕ):ℤ)-((2*(k+1):ℕ):ℤ) ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    simp
theorem weightedIntegral_neg_even (a : ℕ→ℝ) (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (ha : ∀ k, |a k|≤1) (j : ℕ) :
    (∫ x in 0..(2*Real.pi), wave (-(2*(j+1):ℕ):ℤ) x*angular a r x) =
      (a j*r^(2*(j+1))*(2*Real.pi):ℝ) := by
  rw [weightedIntegral a r hr hr1 ha, waveIntegral]
  have hj : (-((2*(j+1):ℕ):ℤ))≠0 := by omega
  simp only [ite_eq_right hj, Complex.ofReal_zero, zero_add]
  rw [tsum_eq_single j]
  · rw [term_integral]
    have h : -((2*(j+1):ℕ):ℤ)-((2*(j+1):ℕ):ℤ) ≠ 0 := by omega
    rw [neg_add_cancel, ite_eq_left rfl, ite_eq_right h]
    push_cast
    ring
  · intro k hkj
    rw [term_integral]
    have h1 : -((2*(j+1):ℕ):ℤ)+((2*(k+1):ℕ):ℤ) ≠ 0 := by omega
    have h2 : -((2*(j+1):ℕ):ℤ)-((2*(k+1):ℕ):ℤ) ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    simp
theorem weightedIntegral_odd (a : ℕ→ℝ) (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (ha : ∀ k, |a k|≤1) (j : ℤ) :
    (∫ x in 0..(2*Real.pi), wave (2*j+1) x*angular a r x) = 0 := by
  rw [weightedIntegral a r hr hr1 ha, waveIntegral]
  have hj : 2*j+1≠0 := by omega
  simp only [ite_eq_right hj, Complex.ofReal_zero, zero_add]
  have ht (k : ℕ) : (∫ x in 0..(2*Real.pi), wave (2*j+1) x*term a r k x)=0 := by
    rw [term_integral]
    have h1 : 2*j+1+((2*(k+1):ℕ):ℤ) ≠ 0 := by omega
    have h2 : 2*j+1-((2*(k+1):ℕ):ℤ) ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    simp
  simp [ht]
#print axioms weightedIntegral_zero
#print axioms weightedIntegral_pos_even
#print axioms weightedIntegral_neg_even
#print axioms weightedIntegral_odd
end PlanarUniformFourier

namespace PlanarUniform
theorem Fourier_H (r x : ℝ) :
    ((H (polar r x)):ℂ) = PlanarUniformFourier.angular (fun k => c (k+1)) r x := by
  rw [H_polar]
  unfold PlanarUniformAngular.angular PlanarUniformFourier.angular
  push_cast
  rw [← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  unfold PlanarUniformFourier.term PlanarUniformAngular.term
  have hw : PlanarUniformAngular.wave (2*(k+1)) x = PlanarUniformFourier.wave (2*(k+1):ℕ) x := by
    unfold PlanarUniformAngular.wave PlanarUniformFourier.wave
    push_cast
    rfl
  rw [hw]
  push_cast
  rw [PlanarUniformFourier.wave_re]
  ring
theorem polar_mixed (r x : ℝ) (a b : ℕ) :
    (polar r x)^a * (star (polar r x))^b =
      ((r^(a+b):ℝ):ℂ)*PlanarUniformFourier.wave ((a:ℤ)-b) x := by
  unfold polar PlanarUniformFourier.wave
  change ((r:ℂ)*Complex.exp ((x:ℂ)*Complex.I))^a*
    ((starRingEnd ℂ) ((r:ℂ)*Complex.exp ((x:ℂ)*Complex.I)))^b=_
  rw [map_mul,← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [mul_pow,mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  rw [show ((r:ℂ)^a*Complex.exp ((a:ℂ)*((x:ℂ)*Complex.I)))*
      ((r:ℂ)^b*Complex.exp ((b:ℂ)*((x:ℂ)*(-Complex.I))))=
    ((r:ℂ)^a*(r:ℂ)^b)*(Complex.exp ((a:ℂ)*((x:ℂ)*Complex.I))*
       Complex.exp ((b:ℂ)*((x:ℂ)*(-Complex.I)))) by ring,
    ← pow_add, ← Complex.exp_add]
  push_cast
  congr 2
  ring
#print axioms Fourier_H
#print axioms polar_mixed
end PlanarUniform

set_option maxHeartbeats 2000000
open MeasureTheory intervalIntegral
namespace PlanarUniformRadial

noncomputable def radialMoment (n : ℕ) : ℝ := (1/2:ℝ) * ∫ x in (-1:ℝ)..1, (1-x*x)^n

theorem moment_zero : radialMoment 0 = 1 := by
  norm_num [radialMoment]

theorem derivative_identity (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t*(1-t*t)^(n+1))
      ((1-x*x)^(n+1) - 2*(n+1)*x*x*(1-x*x)^n) x := by
  have h := (hasDerivAt_id x).mul (((hasDerivAt_const x (1:ℝ)).sub
    ((hasDerivAt_id x).mul (hasDerivAt_id x))).pow (n+1))
  convert h using 1
  · funext t
    rfl
  · simp
    ring

theorem moment_step (n : ℕ) :
    (2*(n:ℝ)+3) * radialMoment (n+1) = (2*n+2)*radialMoment n := by
  let f : ℝ → ℝ := fun x => (1-x*x)^(n+1)
  let g : ℝ → ℝ := fun x => x*x*(1-x*x)^n
  have hf : IntervalIntegrable f volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have hg : IntervalIntegrable g volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    unfold g
    fun_prop
  have h : ∫ x : ℝ in (-1:ℝ)..1, (f x - (2*(n:ℝ)+2)*g x) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t*(1-t*t)^(n+1))]
    · norm_num
    · intro x _
      convert derivative_identity n x using 1
      unfold f g
      ring
    · exact hf.sub (hg.const_mul _)
  rw [integral_sub hf (hg.const_mul _), intervalIntegral.integral_const_mul] at h
  have hfg : (∫ x in (-1:ℝ)..1, g x) = (∫ x in (-1:ℝ)..1, (1-x*x)^n) -
      (∫ x in (-1:ℝ)..1, f x) := by
    rw [← integral_sub (by apply Continuous.intervalIntegrable; fun_prop) hf]
    apply integral_congr
    intro x _
    change x*x*(1-x*x)^n = (1-x*x)^n - (1-x*x)^(n+1)
    rw [pow_succ]
    ring
  rw [hfg] at h
  unfold radialMoment
  linarith

theorem radial_formula (n : ℕ) :
    radialMoment n = (4:ℝ)^n * (n.factorial:ℝ)^2/((2*n+1).factorial:ℝ) := by
  induction n with
  | zero => norm_num [moment_zero]
  | succ n ih =>
    have h := moment_step n
    rw [ih] at h
    have hsolve : radialMoment (n+1) = ((2*(n:ℝ)+2)*((4:ℝ)^n*(n.factorial:ℝ)^2/((2*n+1).factorial:ℝ)))/(2*(n:ℝ)+3) := (eq_div_iff (by positivity)).2 (by linarith)
    rw [hsolve, show 2*(n+1)+1=2*n+1+1+1 by omega]
    simp only [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring

#print axioms derivative_identity
#print axioms moment_step
#print axioms radial_formula
end PlanarUniformRadial

namespace PlanarUniform
theorem actual_radial_formula (n : ℕ) :
    (∫ t : ℝ, radius t^(2*n) ∂heightMeasure) = 2*PlanarUniformRadial.radialMoment n := by
  have ht : ∀ᵐ t ∂heightMeasure, t∈Set.Ioc (-1:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have h0 : ∀ᵐ t ∂heightMeasure, t≠0 := by
    apply ae_iff.mpr
    have h : {t : ℝ | ¬ t≠0} = {0} := by ext t; simp
    rw [h]
    unfold heightMeasure
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    simp
  rw [show (∫ t : ℝ, radius t^(2*n) ∂heightMeasure) =
    (∫ t : ℝ, (1-t*t)^n ∂heightMeasure) by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ht,h0] with t hmem hne
    have hp : 0≤1-t^2 := by nlinarith [hmem.1,hmem.2,mul_nonneg (show 0≤t+1 by linarith [hmem.1]) (show 0≤1-t by linarith [hmem.2])]
    rw [radius,ite_eq_right hne,pow_mul,Real.sq_sqrt hp]
    congr 1
    ring]
  unfold heightMeasure PlanarUniformRadial.radialMoment
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  ring
#print axioms actual_radial_formula
end PlanarUniform

namespace PlanarUniform
noncomputable def mix (a b : ℕ) : ℂ :=
  ∫ z, z^a*(star z)^b ∂unscaledMeasure
theorem c_abs_bound (k : ℕ) : |c (k+1)| ≤ 1 := by
  rw [abs_of_nonneg (c_pos (k+1)).le]
  nlinarith [c_sq_bound (k+1) (by omega), c_pos (k+1)]
theorem mix_via_fourier (a b : ℕ) :
    mix a b = ((4*Real.pi)⁻¹:ℝ) •
      (∫ t, ((radius t^(a+b):ℝ):ℂ) *
        (∫ x in 0..(2*Real.pi), PlanarUniformFourier.wave ((a:ℤ)-b) x *
          PlanarUniformFourier.angular (fun k => c (k+1)) (radius t) x) ∂heightMeasure) := by
  unfold mix
  rw [unscaled_mixed_fubini]
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp_rw [direction,polar_mixed,Complex.real_smul,Fourier_H]
  have h (x : ℝ) : PlanarUniformFourier.angular (fun k => c (k+1)) (radius t) x *
      (((radius t^(a+b):ℝ):ℂ)*PlanarUniformFourier.wave ((a:ℤ)-b) x) =
      ((radius t^(a+b):ℝ):ℂ)*(PlanarUniformFourier.wave ((a:ℤ)-b) x*
        PlanarUniformFourier.angular (fun k => c (k+1)) (radius t) x) := by ring
  simp_rw [h, MeasureTheory.integral_const_mul]
  unfold angleMeasure
  rw [intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)]
theorem mix_diagonal (a : ℕ) : mix a a = ((PlanarUniformRadial.radialMoment a):ℂ) := by
  rw [mix_via_fourier]
  simp only [sub_self, PlanarUniformFourier.weightedIntegral_zero _ _ (radius_nonneg _) (radius_lt_one _) c_abs_bound]
  simp_rw [show a+a=2*a by omega, MeasureTheory.integral_mul_const, integral_complex_ofReal, actual_radial_formula]
  rw [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring
theorem mix_even_pos (a k : ℕ) :
    mix (a+2*(k+1)) a = ((c (k+1)*PlanarUniformRadial.radialMoment (a+2*(k+1)):ℝ):ℂ) := by
  rw [mix_via_fourier]
  have hf (t : ℝ) : (∫ x in 0..(2*Real.pi), PlanarUniformFourier.wave (((a+2*(k+1):ℕ):ℤ)-a) x*
      PlanarUniformFourier.angular (fun k => c (k+1)) (radius t) x)=
      ((c (k+1)*radius t^(2*(k+1))*(2*Real.pi):ℝ):ℂ) := by
    rw [show (((a+2*(k+1):ℕ):ℤ)-a)=((2*(k+1):ℕ):ℤ) by omega]
    exact PlanarUniformFourier.weightedIntegral_pos_even _ _ (radius_nonneg _) (radius_lt_one _) c_abs_bound k
  simp_rw [hf]
  have h (t : ℝ) : ((radius t^((a+2*(k+1))+a):ℝ):ℂ) *
      ((c (k+1)*radius t^(2*(k+1))*(2*Real.pi):ℝ):ℂ) =
      ((c (k+1)*(2*Real.pi):ℝ):ℂ)*((radius t^(2*(a+2*(k+1))):ℝ):ℂ) := by
    push_cast
    rw [show (2*(a+2*(k+1)))=(a+2*(k+1)+a)+2*(k+1) by omega, pow_add]
    ring
  simp_rw [h,MeasureTheory.integral_const_mul,integral_complex_ofReal,actual_radial_formula]
  rw [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring
theorem mix_even_neg (a k : ℕ) :
    mix a (a+2*(k+1)) = ((c (k+1)*PlanarUniformRadial.radialMoment (a+2*(k+1)):ℝ):ℂ) := by
  rw [mix_via_fourier]
  have hf (t : ℝ) : (∫ x in 0..(2*Real.pi), PlanarUniformFourier.wave ((a:ℤ)-((a+2*(k+1):ℕ):ℤ)) x*
      PlanarUniformFourier.angular (fun k => c (k+1)) (radius t) x)=
      ((c (k+1)*radius t^(2*(k+1))*(2*Real.pi):ℝ):ℂ) := by
    rw [show ((a:ℤ)-((a+2*(k+1):ℕ):ℤ))=(-((2*(k+1):ℕ):ℤ)) by omega]
    exact PlanarUniformFourier.weightedIntegral_neg_even _ _ (radius_nonneg _) (radius_lt_one _) c_abs_bound k
  simp_rw [hf,show a+(a+2*(k+1))=a+2*(k+1)+a by omega]
  have h (t : ℝ) : ((radius t^((a+2*(k+1))+a):ℝ):ℂ) *
      ((c (k+1)*radius t^(2*(k+1))*(2*Real.pi):ℝ):ℂ) =
      ((c (k+1)*(2*Real.pi):ℝ):ℂ)*((radius t^(2*(a+2*(k+1))):ℝ):ℂ) := by
    push_cast
    rw [show (2*(a+2*(k+1)))=(a+2*(k+1)+a)+2*(k+1) by omega, pow_add]
    ring
  simp_rw [h,MeasureTheory.integral_const_mul,integral_complex_ofReal,actual_radial_formula]
  rw [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring
theorem mix_odd (a b : ℕ) (h : ∃ j : ℤ, (a:ℤ)-b=2*j+1) : mix a b=0 := by
  obtain ⟨j,hj⟩:=h
  rw [mix_via_fourier]
  simp_rw [hj, PlanarUniformFourier.weightedIntegral_odd _ _ (radius_nonneg _) (radius_lt_one _) c_abs_bound j]
  simp
#print axioms mix_diagonal
#print axioms mix_even_pos
#print axioms mix_even_neg
#print axioms mix_odd
end PlanarUniform

end MixedFormulaSection

section EvenMomentIdentitySection
set_option maxHeartbeats 3000000
open scoped BigOperators
namespace PlanarUniformMoments

noncomputable def b (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4^k

theorem b_succ (k : ℕ) :
    b (k+1) = b k * ((2*(k:ℝ)+1)/(2*k+2)) := by
  have hh := Nat.succ_mul_centralBinom_succ k
  have h : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
      2 * (2*(k:ℝ)+1) * (Nat.centralBinom k : ℝ) := by exact_mod_cast hh
  unfold b
  rw [pow_succ]
  field_simp
  nlinarith

noncomputable def f (n k : ℕ) : ℝ :=
    if 2*k ≤ n then (4*(k:ℝ)+1) * b k ^ 2 * ((2*n).factorial : ℝ) /
      (((n-2*k).factorial : ℝ) * ((n+2*k+1).factorial : ℝ)) else 0

theorem f_n_step (n k : ℕ) :
    f n k = f (n+1) k *
      ((((n:ℝ)+1-2*k)*(n+2*k+2))/(2*(n+1)*(2*n+1))) := by
  by_cases h : 2*k ≤ n
  · have h' : 2*k ≤ n+1 := by omega
    unfold f
    rw [ite_eq_left h, ite_eq_left h']
    rw [show 2*(n+1)=2*n+1+1 by omega,
      show n+1-2*k=n-2*k+1 by omega,
      show n+1+2*k+1=n+2*k+1+1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, Nat.cast_sub h]
    have hr : (2:ℝ)*k ≤ n := by exact_mod_cast h
    field_simp (disch := first | positivity | linarith)
    ring
  · by_cases h' : 2*k ≤ n+1
    · have hh : 2*k=n+1 := by omega
      have hh' : (2:ℝ)*k=(n:ℝ)+1 := by exact_mod_cast hh
      unfold f
      rw [ite_eq_right h, ite_eq_left h']
      rw [show (n:ℝ)+1-2*k=0 by linarith]
      simp
    · simp [f,h,h']

theorem f_k_step (m k : ℕ) :
    f m (k+1) * ((4*(k:ℝ)+1)*(2*k+2)^2*(m+2*k+2)*(m+2*k+3)) =
    f m k * ((4*(k:ℝ)+5)*(2*k+1)^2*((m:ℝ)-2*k)*((m:ℝ)-2*k-1)) := by
  by_cases h : 2*(k+1) ≤ m
  · have h' : 2*k ≤ m := by omega
    unfold f
    rw [ite_eq_left h, ite_eq_left h', b_succ]
    rw [show m-2*k=m-2*(k+1)+1+1 by omega,
      show m+2*(k+1)+1=m+2*k+1+1+1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, Nat.cast_sub h]
    have hr : (2:ℝ)*((k:ℝ)+1) ≤ m := by exact_mod_cast h
    field_simp (disch := first | positivity | linarith)
    ring
  · by_cases h' : 2*k ≤ m
    · unfold f
      rw [ite_eq_right h, ite_eq_left h']
      rcases (show m=2*k ∨ m=2*k+1 by omega) with hh|hh
      · have hh' : (m:ℝ)=2*k := by exact_mod_cast hh
        rw [show (m:ℝ)-2*k=0 by linarith]
        ring
      · have hh' : (m:ℝ)=2*k+1 := by exact_mod_cast hh
        rw [show (m:ℝ)-2*k-1=0 by linarith]
        ring
    · simp [f,h,h']

noncomputable def g (m k : ℕ) : ℝ :=
    -2/(m:ℝ) * (k:ℝ)^2 * (m+2*k)*(m+2*k+1)/(4*k+1) * f m k

theorem g_next (m k : ℕ) (hm : 0 < m) :
    g m (k+1) =
      -2/(m:ℝ) * (2*k+1)^2*((m:ℝ)-2*k)*((m:ℝ)-2*k-1)/(4*(4*k+1)) * f m k := by
  have h := f_k_step m k
  have hh : f m (k+1) = f m k * ((4*(k:ℝ)+5)*(2*k+1)^2*((m:ℝ)-2*k)*((m:ℝ)-2*k-1)) /
      ((4*(k:ℝ)+1)*(2*k+2)^2*(m+2*k+2)*(m+2*k+3)) := (eq_div_iff (by positivity)).2 h
  unfold g
  rw [hh]
  push_cast
  field_simp
  ring

theorem telescoping (n k : ℕ) :
    ((n:ℝ)+1)^2 * f (n+1) k - (2*n+1)^2 * f n k = g (n+1) (k+1) - g (n+1) k := by
  rw [f_n_step n k, g_next _ _ (by omega)]
  unfold g
  push_cast
  field_simp
  ring

noncomputable def F (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), f n k

theorem g_zero (m : ℕ) : g m 0 = 0 := by simp [g]
theorem g_beyond (m k : ℕ) (hk : m < 2*k) : g m k=0 := by simp [g,f,show ¬ 2 * k ≤ m by omega]

theorem sum_g (m N : ℕ) :
    ∑ k ∈ Finset.range N, (g m (k+1)-g m k) = g m N := by
  induction N with
  | zero => simp [g_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem F_step (n : ℕ) : ((n:ℝ)+1)^2 * F (n+1) = (2*n+1)^2 * F n := by
  have h := Finset.sum_congr rfl (fun k (_ : k∈Finset.range (n+2)) => telescoping n k)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_g] at h
  rw [g_beyond (n+1) (n+2) (by omega)] at h
  have he : ∑ k ∈ Finset.range (n+2), f n k = F n := by
    rw [Finset.sum_range_succ, show f n (n+1)=0 by simp [f,show ¬2*(n+1)≤n by omega]]
    simp [F]
  rw [he] at h
  change ((n:ℝ)+1)^2 * (∑ k ∈ Finset.range (n+2), f (n+1) k) = (2*n+1)^2 * F n
  exact sub_eq_zero.mp h

theorem F_zero : F 0 = 1 := by norm_num [F, f, b, Nat.centralBinom]

theorem F_exact (n : ℕ) :
    F n = (Nat.centralBinom n : ℝ)^2 / 4^n := by
  induction n with
  | zero => norm_num [F_zero,Nat.centralBinom]
  | succ n ih =>
    have hs := F_step n
    rw [ih] at hs
    have hcb : ((n:ℝ)+1) * (Nat.centralBinom (n+1):ℝ) =
        2*(2*n+1)*(Nat.centralBinom n:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    change F (n+1) = (Nat.centralBinom (n+1):ℝ)^2 / 4^(n+1)
    rw [pow_succ]
    have hh : ((n:ℝ)+1) ≠ 0 := by positivity
    have hex : (Nat.centralBinom (n+1):ℝ) = 2*(2*n+1)*(Nat.centralBinom n:ℝ)/((n:ℝ)+1) := by
      apply (eq_div_iff hh).2
      nlinarith
    have hsolve : F (n+1) = ((2*n+1)^2*((Nat.centralBinom n:ℝ)^2/4^n))/((n:ℝ)+1)^2 := by
      apply (eq_div_iff (pow_ne_zero _ hh)).2
      linarith
    rw [hex,hsolve]
    field_simp
    ring

noncomputable def R (n : ℕ) : ℝ :=
    (4:ℝ)^n*(n.factorial:ℝ)^2/((2*n+1).factorial:ℝ)

noncomputable def W (n : ℕ) : ℝ :=
    ∑ k ∈ Finset.range (n+1), if 2*k≤n then
      (4*(k:ℝ)+1)*b k^2*((2*n+1).choose (n-2*k):ℝ) else 0

theorem W_eq (n : ℕ) : W n = (2*(n:ℝ)+1)*F n := by
  unfold W F
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  by_cases hk : 2*k ≤ n
  · simp only [f, ite_eq_left hk]
    rw [Nat.cast_choose ℝ (by omega : n-2*k≤2*n+1), show 2*n+1-(n-2*k)=n+2*k+1 by omega]
    rw [Nat.factorial_succ]
    push_cast
    ring
  · simp [f,hk]

theorem R_central (n : ℕ) :
    R n * (2*(n:ℝ)+1) * (Nat.centralBinom n:ℝ) = 4^n := by
  unfold R Nat.centralBinom
  rw [Nat.cast_choose ℝ (by omega : n≤2*n), show 2*n-n=n by omega, Nat.factorial_succ]
  push_cast
  field_simp

theorem exact_grouped_even_moment (n : ℕ) :
    R n^2 * W n = (4:ℝ)^n/(2*n+1) := by
  rw [W_eq,F_exact]
  have h := R_central n
  have h2 := congrArg (fun x : ℝ => x^2) h
  have hn : 0 < (2*(n:ℝ)+1) := by positivity
  have hp : 0 < (4:ℝ)^n := by positivity
  apply (eq_div_iff hn.ne').2
  field_simp
  nlinarith only [h2]

theorem R_pos (n : ℕ) : 0 < R n := by unfold R; positivity

theorem R_step (n : ℕ) :
    R (n+1) = R n * ((2*(n:ℝ)+2)/(2*n+3)) := by
  unfold R
  rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
  simp only [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp
  ring

theorem choose_succ_formula (r : ℝ) (j : ℕ) :
    Ring.choose r (j+1) * ((j:ℝ)+1) = Ring.choose r j*(r-j) := by
  have h := Ring.choose_smul_choose r (n:=j+1) (k:=j) (by omega)
  rw [Nat.choose_succ_self_right, show j+1-j=1 by omega, Ring.choose_one_right] at h
  simpa [nsmul_eq_mul,mul_comm] using h

theorem R_choose_bridge (n j : ℕ) (hjn : j ≤ n) :
    (n.choose j:ℝ)*R (n-j) = R n * Ring.choose ((n:ℝ)+1/2) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : j ≤ n := by omega
    have hk : n-j-1+1 = n-j := by omega
    have hR := R_step (n-j-1)
    rw [hk, show n-j-1=n-(j+1) by omega] at hR
    have hC := Nat.choose_succ_right_eq n j
    have hC' : ((n.choose (j+1):ℝ))*((j:ℝ)+1) =
        (n.choose j:ℝ)*((n:ℝ)-j) := by exact_mod_cast hC
    have hG := choose_succ_formula ((n:ℝ)+1/2) j
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hjn
    have hR' : R (n-j) = R (n-(j+1))*((2*((n:ℝ)-j))/(2*((n:ℝ)-j)+1)) := by
      push_cast [Nat.cast_sub (show j+1 ≤ n by omega)] at hR
      convert hR using 1
      congr 2 <;> ring
    have hR2 : R (n-(j+1))* (2*((n:ℝ)-j)) = R (n-j)*(2*((n:ℝ)-j)+1) := by
      apply Eq.symm
      apply (eq_div_iff (by linarith : (2*((n:ℝ)-j)+1) ≠ 0)).1
      rw [hR']
      ring
    have hIH := ih hj
    have hJ : 0 < ((j:ℝ)+1) := by positivity
    have hN : 0 < (n:ℝ)-j := by linarith
    apply (mul_right_cancel₀ (show ((j:ℝ)+1)*(2*((n:ℝ)-j)) ≠ 0 by positivity))
    calc
      _ = (((n.choose (j+1):ℝ))*((j:ℝ)+1))*(R (n-(j+1))*(2*((n:ℝ)-j))) := by ring
      _ = ((n.choose j:ℝ)*((n:ℝ)-j))*(R (n-j)*(2*((n:ℝ)-j)+1)) := by rw [hC',hR2]
      _ = (R n*Ring.choose ((n:ℝ)+1/2) j)*(((n:ℝ)-j)*(2*((n:ℝ)-j)+1)) := by rw [←hIH]; ring
      _ = (R n*Ring.choose ((n:ℝ)+1/2) (j+1))*(((j:ℝ)+1)*(2*((n:ℝ)-j))) := by
        nlinarith only [congrArg (fun x : ℝ => x*(R n*(2*((n:ℝ)-j)))) hG]

theorem diagonal_convolution (n k : ℕ) (hk : 2*k ≤ n) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n-2*k),
      ((n.choose ij.1:ℝ)*R (n-ij.1))*((n.choose ij.2:ℝ)*R (n-ij.2)))
      = R n^2 * ((2*n+1).choose (n-2*k):ℝ) := by
  have hv := Ring.add_choose_eq (R:=ℝ) (n-2*k)
    (Commute.all ((n:ℝ)+1/2) ((n:ℝ)+1/2))
  rw [show (n:ℝ)+1/2+((n:ℝ)+1/2)=(2*n+1:ℕ) by push_cast; ring, Ring.choose_natCast] at hv
  rw [hv,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ij hij
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [R_choose_bridge n ij.1 (by omega), R_choose_bridge n ij.2 (by omega)]
  ring

#print axioms diagonal_convolution
#print axioms exact_grouped_even_moment
#print axioms f_n_step
#print axioms f_k_step
#print axioms telescoping
#print axioms F_exact
end PlanarUniformMoments

end EvenMomentIdentitySection

section EvenMomentUniquenessSection

open MeasureTheory ProbabilityTheory Filter Complex Set
open scoped ENNReal

namespace PlanarUniformMoments

private theorem sq_complexMGF_series (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Set.Icc 0 1)ᶜ = 0) (z : ℂ) :
    HasSum (fun n : ℕ => ∫ x : ℝ, (z * ((x ^ 2 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) ∂μ)
      (complexMGF (fun x : ℝ => x ^ 2) μ z) := by
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hs
  unfold complexMGF
  refine hasSum_integral_of_dominated_convergence
    (fun n : ℕ => fun _ : ℝ => ‖z‖ ^ n / (n.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
  · intro n
    fun_prop
  · intro n
    filter_upwards [hmem] with x hx
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_natCast]
    have hx2 : ‖x ^ 2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
      nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    gcongr
    simpa using mul_le_mul_of_nonneg_left hx2 (norm_nonneg z)
  · exact ae_of_all _ fun _ => NormedSpace.expSeries_div_summable ‖z‖
  · exact integrable_const _
  · exact ae_of_all _ fun x => by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _

theorem even_moments_determine (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ (Set.Icc 0 1)ᶜ = 0)
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ n : ℕ, ∫ x : ℝ, x ^ (2 * n) ∂μ = ∫ x : ℝ, x ^ (2 * n) ∂ν) :
    μ = ν := by
  have hs (z : ℂ) (n : ℕ) :
      (∫ x : ℝ, (z * ((x ^ 2 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) ∂μ) =
      ∫ x : ℝ, (z * ((x ^ 2 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) ∂ν := by
    have hpoint (x : ℝ) : (z * ((x ^ 2 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) =
        (z ^ n / (n.factorial : ℂ)) * ((x ^ (2 * n) : ℝ) : ℂ) := by
      rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul]
      ring
    simp_rw [hpoint, integral_const_mul, integral_complex_ofReal, h n]
  have hmgf : complexMGF (fun x : ℝ => x ^ 2) μ = complexMGF (fun x : ℝ => x ^ 2) ν := by
    funext z
    have hm := sq_complexMGF_series μ hμ z
    have hn := sq_complexMGF_series ν hν z
    simp_rw [hs z] at hm
    exact hm.unique hn
  have hmeas : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have hmap := Measure.ext_of_complexMGF_eq hmeas.aemeasurable hmeas.aemeasurable hmgf
  have hsqrt : Measurable Real.sqrt := by fun_prop
  have hleft (θ : Measure ℝ) (hθ : θ (Set.Icc 0 1)ᶜ = 0) :
      Measure.map Real.sqrt (Measure.map (fun x : ℝ => x ^ 2) θ) = θ := by
    rw [Measure.map_map hsqrt hmeas]
    calc
      Measure.map (Real.sqrt ∘ fun x : ℝ => x ^ 2) θ = Measure.map id θ := by
        apply Measure.map_congr
        have hmem : ∀ᵐ x ∂θ, x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hθ
        filter_upwards [hmem] with x hx
        exact Real.sqrt_sq hx.1
      _ = θ := Measure.map_id
  rw [← hleft μ hμ, ← hleft ν hν, hmap]

#print axioms even_moments_determine

end PlanarUniformMoments

end EvenMomentUniquenessSection

section UniformReferenceSection

open MeasureTheory Set
open scoped ENNReal
namespace PlanarUniformMoments

noncomputable def unitUniform : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unitUniform where
  measure_univ := by
    simp [unitUniform, Measure.restrict_apply, Real.volume_Icc]

theorem unitUniform_support : unitUniform (Set.Icc 0 1)ᶜ = 0 := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Icc.compl]
  simp

theorem unitUniform_even_moment (n : ℕ) :
    (∫ x : ℝ, x ^ (2*n) ∂unitUniform) = 1 / ((2*n : ℕ) + 1 : ℝ) := by
  unfold unitUniform
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_pow]
  simp

#print axioms unitUniform_even_moment
end PlanarUniformMoments

end UniformReferenceSection

section DistanceExpansionSection

open MeasureTheory Finset Complex
open scoped BigOperators

namespace PlanarUniformMoments

noncomputable def mixedMoment (μ : Measure ℂ) (a b : ℕ) : ℂ :=
  ∫ z : ℂ, z ^ a * star z ^ b ∂μ

private theorem mixedIntegrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (a b : ℕ) :
    Integrable (fun z : ℂ => z ^ a * star z ^ b) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hμ] with z hz
  rw [norm_mul, norm_pow, norm_pow, norm_star]
  calc
    ‖z‖ ^ a * ‖z‖ ^ b ≤ 1 * ‖z‖ ^ b := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (pow_nonneg (norm_nonneg _) _)
    _ ≤ 1 := by simpa using (pow_le_one₀ (norm_nonneg z) hz : ‖z‖ ^ b ≤ 1)

private theorem difference_expand (z w : ℂ) (n : ℕ) :
    (w-z)^n = ∑ a ∈ Finset.range (n+1), (n.choose a : ℂ) * (-1:ℂ)^a * z^a * w^(n-a) := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro a _
  rw [neg_pow]
  ring

private theorem point_expansion (z w : ℂ) (n : ℕ) :
    ((dist z w ^ (2*n):ℝ):ℂ) =
      ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1),
        (n.choose a : ℂ) * (n.choose b : ℂ) * (-1:ℂ)^(a+b) *
        ((z^a * star z^b) * (w^(n-a) * star w^(n-b))) := by
  have hnorm : ((dist z w ^ (2*n) : ℝ) : ℂ) = (w-z)^n * (star w-star z)^n := by
    rw [dist_comm, dist_eq_norm, pow_mul, Complex.sq_norm, Complex.ofReal_pow, ← Complex.mul_conj, mul_pow, map_sub]
    rfl
  rw [hnorm, difference_expand, difference_expand, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [pow_add]
  ring

theorem iid_complex_distance_moment (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (n : ℕ) :
    (∫ p : ℂ × ℂ, ((dist p.1 p.2 ^ (2*n) : ℝ) : ℂ) ∂μ.prod μ) =
      ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1),
        (n.choose a : ℂ) * (n.choose b : ℂ) * (-1:ℂ)^(a+b) *
        mixedMoment μ a b * mixedMoment μ (n-a) (n-b) := by
  classical
  let F (a b : ℕ) (p : ℂ × ℂ) :=
    (n.choose a : ℂ) * (n.choose b : ℂ) * (-1:ℂ)^(a+b) *
      ((p.1^a * star p.1^b) * (p.2^(n-a) * star p.2^(n-b)))
  have hF (a b : ℕ) : Integrable (F a b) (μ.prod μ) :=
    ((mixedIntegrable μ hμ a b).mul_prod (mixedIntegrable μ hμ (n-a) (n-b))).const_mul _
  have hfun : (fun p : ℂ × ℂ => ((dist p.1 p.2 ^ (2*n):ℝ):ℂ)) =
      fun p => ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), F a b p := by
    funext p
    exact point_expansion p.1 p.2 n
  rw [hfun, integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hF a b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ fun b _ => hF a b]
  apply Finset.sum_congr rfl
  intro b _
  unfold F mixedMoment
  rw [integral_const_mul]
  have hh := integral_prod_mul (μ := μ) (ν := μ)
    (fun z : ℂ => z ^ a * star z ^ b) (fun z : ℂ => z ^ (n-a) * star z ^ (n-b))
  rw [hh]
  ring

#print axioms iid_complex_distance_moment
end PlanarUniformMoments

end DistanceExpansionSection

section DistanceUniformEndpointSection

open MeasureTheory Set
open scoped ENNReal

namespace PlanarUniformMoments

noncomputable def normalizedDistanceLaw (μ : Measure ℂ) : Measure ℝ :=
  Measure.map (fun p : ℂ × ℂ => dist p.1 p.2 / 2) (μ.prod μ)

theorem normalizedDistanceLaw_probability (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (normalizedDistanceLaw μ) := by
  constructor
  unfold normalizedDistanceLaw
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

theorem normalizedDistanceLaw_uniform (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1)
    (hm : ∀ n : ℕ,
     (∫ p : ℂ × ℂ, dist p.1 p.2 ^ (2*n) ∂μ.prod μ) = 4^n / ((2*n : ℕ)+1 : ℝ)) :
    normalizedDistanceLaw μ = unitUniform := by
  let _ := normalizedDistanceLaw_probability μ
  refine even_moments_determine _ _ ?_ unitUniform_support ?_
  · unfold normalizedDistanceLaw
    have hf : Measurable (fun p : ℂ × ℂ => dist p.1 p.2 / 2) := by fun_prop
    rw [Measure.map_apply hf measurableSet_Icc.compl]
    have hae : ∀ᵐ p : ℂ × ℂ ∂μ.prod μ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
      rw [Measure.ae_prod_iff_ae_ae (by measurability)]
      filter_upwards [hμ] with x hx
      filter_upwards [hμ] with y hy
      exact ⟨hx,hy⟩
    have hgood : ∀ᵐ p : ℂ × ℂ ∂μ.prod μ, dist p.1 p.2 / 2 ∈ Set.Icc (0:ℝ) 1 := by
      filter_upwards [hae] with p hp
      have hdist : dist p.1 p.2 ≤ 2 := by
        rw [dist_eq_norm]
        calc
          ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith [hp.1,hp.2]
      constructor <;> linarith [dist_nonneg (x := p.1) (y := p.2)]
    exact ae_iff.mp hgood
  · intro n
    rw [unitUniform_even_moment, normalizedDistanceLaw]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [div_pow]
    rw [integral_div, hm n, pow_mul]
    norm_num
    field_simp

#print axioms normalizedDistanceLaw_uniform
end PlanarUniformMoments

end DistanceUniformEndpointSection

section RegroupSection
open Finset
open scoped BigOperators
namespace PlanarUniformMoments

theorem regroup_even_square (n : ℕ) (F : ℕ → ℕ → ℂ)
    (hsym : ∀ a b, F a b = F b a)
    (hzero : ∀ a b, b ≤ a → (a-b)%2 ≠ 0 → F a b=0) :
    (∑ a ∈ range (n+1), ∑ b ∈ range (n+1), F a b) =
      ∑ k ∈ range (n+1), if 2*k≤n then
        ∑ j ∈ range (n-2*k+1), if k=0 then F j j else 2*F (j+2*k) j else 0 := by
  classical
  let G (a b : ℕ) : ℂ := if b≤a ∧ (a-b)%2=0 then
    if a=b then F a b else 2*F a b else 0
  have hg (a b : ℕ) : G a b+G b a=2*F a b := by
    by_cases h : a=b
    · subst b; simp [G]; ring
    by_cases hba : b≤a
    · have hab : ¬a≤b := by omega
      by_cases he : (a-b)%2=0
      · simp [G,hba,hab,he,h]
      · simp [G,hba,hab,he,hzero a b hba he]
    · have hab : a≤b := by omega
      by_cases he : (b-a)%2=0
      · simp [G,hba,hab,he,Ne.symm h,hsym b a]
      · simp [G,hba,hab,he,hzero b a hab he,hsym a b]
  have hsum : (∑ a ∈ range (n+1), ∑ b ∈ range (n+1), F a b) =
      ∑ a ∈ range (n+1), ∑ b ∈ range (n+1), G a b := by
    have hh : (∑ a ∈ range (n+1), ∑ b ∈ range (n+1), (G a b+G b a)) =
        ∑ a ∈ range (n+1), ∑ b ∈ range (n+1), 2 * F a b := by simp_rw [hg]
    simp_rw [sum_add_distrib, ← mul_sum] at hh
    have hcomm : (∑ a ∈ range (n+1), ∑ b ∈ range (n+1), G b a) =
        ∑ a ∈ range (n+1), ∑ b ∈ range (n+1), G a b := sum_comm
    rw [hcomm] at hh
    linear_combination (-1/2:ℂ) * hh
  rw [hsum]
  let S := (range (n+1) ×ˢ range (n+1)).filter (fun p : ℕ×ℕ => p.2≤p.1 ∧ (p.1-p.2)%2=0)
  let T := (range (n+1) ×ˢ range (n+1)).filter (fun p : ℕ×ℕ => 2*p.1+p.2≤n)
  have hS (a b : ℕ) : (a,b) ∈ S ↔ a≤n ∧ b≤n ∧ b≤a ∧ (a-b)%2=0 := by
    simp [S]; tauto
  have hT (k j : ℕ) : (k,j) ∈ T ↔ 2*k+j≤n := by
    simp [T]; omega
  let G' (p : ℕ×ℕ) := if p.1=p.2 then F p.1 p.2 else 2*F p.1 p.2
  let K (p : ℕ×ℕ) := if p.1=0 then F p.2 p.2 else 2*F (p.2+2*p.1) p.2
  have hfrom : (∑ a ∈ range (n+1), ∑ b ∈ range (n+1), G a b) = ∑ p ∈ S, G' p := by
    dsimp only [S]
    rw [← sum_product', sum_filter]
  have hbij : (∑ p ∈ S, G' p) = ∑ p ∈ T, K p := by
    refine sum_bij' (fun p _ => ((p.1-p.2)/2,p.2)) (fun p _ => (p.2+2*p.1,p.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ hp
      have h := (hS a b).mp hp
      apply (hT _ _).mpr
      omega
    · rintro ⟨k,j⟩ hp
      have h := (hT k j).mp hp
      apply (hS _ _).mpr
      omega
    · rintro ⟨a,b⟩ hp
      have h := (hS a b).mp hp
      apply Prod.ext
      · simp; omega
      · rfl
    · rintro ⟨k,j⟩ hp
      apply Prod.ext <;> simp
    · rintro ⟨a,b⟩ hp
      have h := (hS a b).mp hp
      have hz : a=b ↔ (a-b)/2=0 := by omega
      have ha : b+2*((a-b)/2)=a := by omega
      by_cases hab : a=b
      · subst a; simp [G',K]
      · simp [G', K, ←hz, ha, hab]
  rw [hfrom,hbij]
  dsimp only [T]
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro k _
  by_cases hk : 2*k≤n
  · rw [ite_eq_left hk]
    rw [← sum_filter]
    have he : (range (n+1)).filter (fun j => 2*k+j≤n)=range (n-2*k+1) := by
      ext j
      simp
      omega
    rw [he]
  · simp [show ∀ j : ℕ, ¬2*k+j≤n by intro j; omega, hk]

#print axioms regroup_even_square
end PlanarUniformMoments

end RegroupSection

section GroupedMixedSection
open Finset
open scoped BigOperators
namespace PlanarUniformMoments

theorem grouped_mixed_sum (n : ℕ) (M : ℕ → ℕ → ℂ) (R c b : ℕ → ℝ)
    (hsym : ∀ a b, M a b = M b a)
    (hdiag : ∀ a, M a a = (R a : ℂ))
    (hpos : ∀ a k, 0<k → M (a+2*k) a = ((c k * R (a+2*k) : ℝ):ℂ))
    (hodd : ∀ a b, b≤a → (a-b)%2 ≠ 0 → M a b=0)
    (hc : ∀ k, 0<k → 2*c k^2=(4*(k:ℝ)+1)*b k^2)
    (hb0 : b 0=1)
    (hconv : ∀ k, 2*k≤n →
      (∑ j ∈ range (n-2*k+1), ((n.choose j:ℝ)*R (n-j))*
        ((n.choose (n-2*k-j):ℝ)*R (n-(n-2*k-j)))) = R n^2*((2*n+1).choose (n-2*k):ℝ)) :
    (∑ a ∈ range (n+1), ∑ b' ∈ range (n+1),
      (n.choose a:ℂ)*(n.choose b':ℂ)*(-1:ℂ)^(a+b')*M a b'*M (n-a) (n-b')) =
      ((R n^2 * (∑ k ∈ range (n+1), if 2*k≤n then
        (4*(k:ℝ)+1)*b k^2*((2*n+1).choose (n-2*k):ℝ) else 0):ℝ):ℂ) := by
  let F (a b' : ℕ) := (n.choose a:ℂ)*(n.choose b':ℂ)*(-1:ℂ)^(a+b')*M a b'*M (n-a) (n-b')
  have hFs (a b' : ℕ) : F a b'=F b' a := by
    unfold F
    rw [hsym a b', hsym (n-a) (n-b'), Nat.add_comm a b']
    ring
  have hF0 (a b' : ℕ) (hba : b'≤a) (h : (a-b')%2≠0) : F a b'=0 := by simp [F,hodd a b' hba h]
  change (∑ a ∈ range (n+1), ∑ b' ∈ range (n+1), F a b') = _
  rw [regroup_even_square n F hFs hF0]
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases hk : 2*k≤n
  · simp only [ite_eq_left hk]
    let weight : ℝ := (4*(k:ℝ)+1)*b k^2
    let T (j : ℕ) : ℝ := ((n.choose j:ℝ)*R (n-j))*((n.choose (n-2*k-j):ℝ)*R (n-(n-2*k-j)))
    have hpoint (j : ℕ) (hj : j ∈ range (n-2*k+1)) :
        (if k=0 then F j j else 2*F (j+2*k) j) = (weight*T j : ℝ) := by
      have hj' : j+2*k≤n := by
        have h := mem_range.mp hj
        omega
      have hchoose : n.choose (n-2*k-j)=n.choose (j+2*k) := by
        rw [show n-2*k-j=n-(j+2*k) by omega, Nat.choose_symm hj']
      have hR : n-(n-2*k-j)=j+2*k := by omega
      have hsign : (-1:ℂ)^((j+2*k)+j)=1 := by
        rw [show (j+2*k)+j=2*(j+k) by omega,pow_mul]
        norm_num
      by_cases hzero : k=0
      · subst k
        simp only [F,hdiag]
        have hs : (-1:ℂ)^(j+j)=1 := by
          rw [show j+j=2*j by omega,pow_mul]; norm_num
        rw [hs]
        unfold weight T
        simp [hb0]
        rw [Nat.choose_symm (show j≤n by omega), show n-(n-j)=j by omega]
        ring
      · have kp : 0<k := Nat.pos_of_ne_zero hzero
        simp only [ite_eq_right hzero,F]
        have hm2 : M (n-(j+2*k)) (n-j)=((c k * R (n-j):ℝ):ℂ) := by
          calc
            _ = M (n-j) (n-(j+2*k)) := hsym _ _
            _ = ((c k * R (n-j):ℝ):ℂ) := by
              rw [show n-j=(n-(j+2*k))+2*k by omega, hpos _ _ kp]
        rw [hsign, hpos j k kp, hm2]
        unfold weight T
        rw [←hc k kp,hchoose,hR]
        push_cast
        ring
    rw [sum_congr rfl hpoint]
    simp_rw [Complex.ofReal_mul]
    rw [← Finset.mul_sum]
    have hc' : (∑ j ∈ range (n-2*k+1), (T j : ℂ)) = ((R n^2*((2*n+1).choose (n-2*k):ℝ):ℝ):ℂ) := by
      exact_mod_cast hconv k hk
    rw [hc']
    unfold weight
    push_cast
    ring
  · simp [hk]

#print axioms grouped_mixed_sum
end PlanarUniformMoments

end GroupedMixedSection

section ActualConclusionSection

open MeasureTheory Set Finset
open scoped BigOperators
namespace PlanarUniform
open PlanarUniformMoments

theorem radial_eq_R (n : ℕ) : PlanarUniformRadial.radialMoment n = R n :=
  PlanarUniformRadial.radial_formula n

private theorem mix_symmetric_of_le (a b' : ℕ) (h : b'≤a) : mix a b'=mix b' a := by
  by_cases he : a=b'
  · subst a; rfl
  by_cases hp : (a-b')%2=0
  · let k := (a-b')/2-1
    have hk : a=b'+2*(k+1) := by dsimp [k]; omega
    rw [hk,mix_even_pos,mix_even_neg]
  · have h1 : ∃ j : ℤ, (a:ℤ)-b'=2*j+1 := ⟨((a-b')/2 : ℕ),by omega⟩
    have h2 : ∃ j : ℤ, (b':ℤ)-a=2*j+1 := ⟨-(((a-b')/2 : ℕ):ℤ)-1,by omega⟩
    rw [mix_odd a b' h1,mix_odd b' a h2]

theorem mix_symmetric (a b' : ℕ) : mix a b'=mix b' a := by
  rcases le_total b' a with h|h
  · exact mix_symmetric_of_le a b' h
  · exact (mix_symmetric_of_le b' a h).symm

theorem unscaled_all_even_moments (n : ℕ) :
    (∫ p : ℂ × ℂ, dist p.1 p.2 ^ (2*n) ∂unscaledMeasure.prod unscaledMeasure) =
      4^n / ((2*n:ℕ)+1:ℝ) := by
  let _ := unscaled_probability
  have hs : ∀ᵐ z ∂unscaledMeasure, ‖z‖≤1 := by
    apply ae_iff.mpr
    simpa only [not_le] using unscaled_support
  have H := iid_complex_distance_moment unscaledMeasure hs n
  rw [integral_complex_ofReal] at H
  have hM : ∀ a b', mixedMoment unscaledMeasure a b'=mix a b' := by intros; rfl
  simp_rw [hM] at H
  have hmDiag (a : ℕ) : mix a a = (R a : ℂ) := by
    rw [mix_diagonal,radial_eq_R]
  have hmPos (a k : ℕ) (hk : 0<k) : mix (a+2*k) a = ((c k*R (a+2*k):ℝ):ℂ) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [mix_even_pos,radial_eq_R]
  have hmOdd (a b' : ℕ) (hab : b'≤a) (ho : (a-b')%2≠0) : mix a b'=0 :=
    mix_odd _ _ ⟨((a-b')/2:ℕ),by omega⟩
  have hc' (k : ℕ) (_hk : 0<k) : 2*c k^2=(4*(k:ℝ)+1)*PlanarUniformMoments.b k^2 := by
    rw [c_sq]
    unfold PlanarUniform.b PlanarUniformMoments.b
    ring
  have hb0 : PlanarUniformMoments.b 0=1 := by norm_num [PlanarUniformMoments.b,Nat.centralBinom]
  have hconv (k : ℕ) (hk : 2*k≤n) := diagonal_convolution n k hk
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.succ_eq_add_one] at hconv
  rw [grouped_mixed_sum n mix R c PlanarUniformMoments.b mix_symmetric hmDiag hmPos hmOdd hc' hb0 hconv] at H
  change ((∫ p : ℂ × ℂ, dist p.1 p.2^(2*n) ∂unscaledMeasure.prod unscaledMeasure:ℝ):ℂ) =
    ((R n^2 * W n : ℝ):ℂ) at H
  rw [exact_grouped_even_moment] at H
  exact_mod_cast H

theorem literal_normalized_distance_uniform : normalizedDistanceLaw unscaledMeasure = unitUniform := by
  let _ := unscaled_probability
  apply normalizedDistanceLaw_uniform
  · apply ae_iff.mpr
    simpa only [not_le] using unscaled_support
  · exact unscaled_all_even_moments

theorem literal_planar_distance_uniform :
    Measure.map (fun p : ℂ × ℂ => dist p.1 p.2) (planarMeasure.prod planarMeasure) = unitUniform := by
  let _ := unscaled_probability
  rw [planar_is_scaled]
  have hf : Measurable (fun z : ℂ => z/2) := by fun_prop
  rw [Measure.map_prod_map _ _ hf hf]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have heq : (fun p : ℂ × ℂ => dist p.1 p.2) ∘ Prod.map (fun z : ℂ => z/2) (fun z : ℂ => z/2) =
      (fun p : ℂ × ℂ => dist p.1 p.2/2) := by
    funext p
    change dist (p.1/2) (p.2/2) = dist p.1 p.2/2
    rw [dist_eq_norm,dist_eq_norm,← sub_div,norm_div]
    norm_num
  rw [heq]
  exact literal_normalized_distance_uniform

#print axioms literal_planar_distance_uniform
#print axioms literal_normalized_distance_uniform
end PlanarUniform

end ActualConclusionSection

section NonradialSection
open MeasureTheory

namespace PlanarUniform
theorem second_moment_nonzero : (∫ z : ℂ, z^2 ∂unscaledMeasure) ≠ 0 := by
  have h := mix_even_pos 0 0
  unfold mix at h
  norm_num at h
  rw [h]
  have hc := c_pos 1
  have hr : 0 < PlanarUniformRadial.radialMoment 2 := by
    rw [PlanarUniformRadial.radial_formula]
    positivity
  exact_mod_cast mul_ne_zero hc.ne' hr.ne'
theorem nonradial_quarter_turn :
    Measure.map (fun z : ℂ => Complex.I*z) unscaledMeasure ≠ unscaledMeasure := by
  intro h
  have heq : (∫ z : ℂ, z^2 ∂Measure.map (fun z : ℂ => Complex.I*z) unscaledMeasure) =
      ∫ z : ℂ, z^2 ∂unscaledMeasure := by rw [h]
  rw [integral_map (by fun_prop : AEMeasurable (fun z : ℂ => Complex.I*z) unscaledMeasure)
    (by fun_prop)] at heq
  simp_rw [mul_pow,Complex.I_sq,neg_one_mul,integral_neg] at heq
  exact second_moment_nonzero (by linear_combination -heq/2)
#print axioms nonradial_quarter_turn
end PlanarUniform

end NonradialSection


open MeasureTheory
namespace PlanarUniform

theorem planar_halfdisk_mass_outside :
    planarMeasure {z : ℂ | (1/2 : ℝ) < ‖z‖} = 0 := by
  unfold planarMeasure
  rw [Measure.map_apply (direction_measurable.div_const _) (measurableSet_lt measurable_const continuous_norm.measurable)]
  have h : (fun p : ℝ × ℝ => direction p / 2) ⁻¹' {z : ℂ | (1/2 : ℝ) < ‖z‖} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    change (1/2 : ℝ) < ‖direction p / 2‖ at hp
    rw [norm_div] at hp
    norm_num at hp
    linarith [direction_norm_lt_one p]
  rw [h]
  simp

theorem planar_second_moment_nonzero :
    (∫ z : ℂ, z^2 ∂planarMeasure) ≠ 0 := by
  rw [planar_is_scaled]
  rw [integral_map (by fun_prop : AEMeasurable (fun z : ℂ => z/2) unscaledMeasure)
    (by fun_prop)]
  simp_rw [div_pow]
  rw [integral_div]
  exact div_ne_zero second_moment_nonzero (by norm_num)

theorem planar_nonradial_quarter_turn :
    Measure.map (fun z : ℂ => Complex.I*z) planarMeasure ≠ planarMeasure := by
  intro h
  have heq : (∫ z : ℂ, z^2 ∂Measure.map (fun z : ℂ => Complex.I*z) planarMeasure) =
      ∫ z : ℂ, z^2 ∂planarMeasure := by rw [h]
  rw [integral_map (by fun_prop : AEMeasurable (fun z : ℂ => Complex.I*z) planarMeasure)
    (by fun_prop)] at heq
  simp_rw [mul_pow,Complex.I_sq,neg_one_mul,integral_neg] at heq
  exact planar_second_moment_nonzero (by linear_combination -heq/2)

theorem exists_planar_uniform_iid_distance :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
      μ {z : ℂ | (1/2 : ℝ) < ‖z‖} = 0 ∧
      Measure.map (fun p : ℂ × ℂ => dist p.1 p.2) (μ.prod μ) =
        volume.restrict (Set.Icc (0 : ℝ) 1) ∧
      Measure.map (fun z : ℂ => Complex.I*z) μ ≠ μ := by
  exact ⟨planarMeasure, planarMeasure_probability, planar_halfdisk_mass_outside,
    literal_planar_distance_uniform, planar_nonradial_quarter_turn⟩

#print axioms planar_halfdisk_mass_outside
#print axioms planar_second_moment_nonzero
#print axioms planar_nonradial_quarter_turn
#print axioms exists_planar_uniform_iid_distance
end PlanarUniform

namespace PlanarUniform
open MeasureTheory

theorem real_cos_distance_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    0 ≤ ∫ p : ℝ × ℝ, Real.cos (t*dist p.1 p.2) ∂μ.prod μ := by
  have hp (p : ℝ × ℝ) :
      Real.cos (t*dist p.1 p.2) =
        Real.cos (t*p.1)*Real.cos (t*p.2)+Real.sin (t*p.1)*Real.sin (t*p.2) := by
    rw [Real.dist_eq]
    have h : Real.cos (t*|p.1-p.2|) = Real.cos (t*(p.1-p.2)) := by
      rcases le_total 0 (p.1-p.2) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,mul_neg,Real.cos_neg]
    rw [h,mul_sub,Real.cos_sub]
  simp_rw [hp]
  have hc : Integrable (fun p : ℝ × ℝ => Real.cos (t*p.1)*Real.cos (t*p.2)) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs,abs_mul]
    exact le_trans (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one) (by norm_num)
  have hs : Integrable (fun p : ℝ × ℝ => Real.sin (t*p.1)*Real.sin (t*p.2)) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs,abs_mul]
    exact le_trans (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one) (by norm_num)
  rw [integral_add hc hs, integral_prod_mul (fun x : ℝ => Real.cos (t*x)) (fun x : ℝ => Real.cos (t*x)),
    integral_prod_mul (fun x : ℝ => Real.sin (t*x)) (fun x : ℝ => Real.sin (t*x))]
  nlinarith [sq_nonneg (∫ x, Real.cos (t*x) ∂μ),sq_nonneg (∫ x, Real.sin (t*x) ∂μ)]

theorem real_no_uniform_iid_distance (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (fun p : ℝ × ℝ => dist p.1 p.2) (μ.prod μ) ≠ volume.restrict (Set.Icc 0 1) := by
  intro h
  let t : ℝ := 3*Real.pi/2
  have ht : 0<t := by unfold t; positivity
  have hmean : ∫ x : ℝ, Real.cos (t*x) ∂volume.restrict (Set.Icc 0 1) = -1/t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => Real.sin (t*x)/t)]
    · have hsin : Real.sin t = -1 := by
        unfold t
        rw [show 3*Real.pi/2=Real.pi+Real.pi/2 by ring, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
        ring
      simp [hsin]
    · intro x _
      have hh := ((Real.hasDerivAt_sin (t*x)).comp x ((hasDerivAt_const x t).mul (hasDerivAt_id x))).div_const t
      convert hh using 1
      · rfl
      · field_simp [ht.ne']
        ring
    · apply Continuous.intervalIntegrable
      fun_prop
  have hn := real_cos_distance_nonneg μ t
  have hh : (∫ x : ℝ, Real.cos (t*x) ∂Measure.map (fun p : ℝ × ℝ => dist p.1 p.2) (μ.prod μ)) =
      ∫ p : ℝ × ℝ, Real.cos (t*dist p.1 p.2) ∂μ.prod μ := by
    exact integral_map (by fun_prop) (by fun_prop)
  rw [h,hmean] at hh
  rw [← hh] at hn
  rw [neg_div] at hn
  exact (not_le_of_gt (one_div_pos.mpr ht)) (neg_nonneg.mp hn)
#print axioms real_no_uniform_iid_distance
end PlanarUniform

