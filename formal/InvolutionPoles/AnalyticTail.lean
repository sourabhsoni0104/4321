module

public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

open Filter Set
open scoped Topology

namespace InvolutionPoles.Tail

noncomputable def u (j : ℕ) (s : ℂ) := s*(1+s^2)*(s^2)^j / (1-s^2)^2
noncomputable def v (j : ℕ) (s : ℂ) := (s*(s^2)^(j+1) / (1-s^2)^2)^2

/-- Truncation of the normalized reciprocal tail after k diagonal entries. -/
noncomputable def trunc (j : ℕ) : ℕ → ℂ → ℂ
  | 0 => 0
  | k+1 => fun z => (1-u j z-v j z*trunc (j+1) k z)⁻¹

private theorem small_on_disk {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ N, ∀ j ≥ N, ∀ z : ℂ, ‖z‖ < r → ‖u j z‖ ≤ 1/16 ∧ ‖v j z‖ ≤ 1/16 := by
  let c := (1-r^2)^2
  have hρ : r^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0 < 1+r by linarith [hr.1])]
  have hc : 0 < c := sq_pos_of_pos (sub_pos.mpr hρ)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hρ).eventually_lt_const
    (show 0 < c/32 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨N,fun j hj z hz => ?_⟩
  have hs : ‖z‖ ≤ 1 := hz.le.trans hr.2.le
  have hsq : ‖z‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) hz.le _
  have hden : c ≤ ‖(1:ℂ)-z^2‖^2 := by
    have h₁ := norm_sub_norm_le (1:ℂ) (z^2)
    rw [norm_one,norm_pow] at h₁
    exact pow_le_pow_left₀ (sub_nonneg.mpr hρ.le) (by linarith) _
  have hsum : ‖(1:ℂ)+z^2‖ ≤ 2 := by
    have := norm_add_le (1:ℂ) (z^2)
    rw [norm_one,norm_pow] at this
    linarith
  have hpow : (‖z‖^2)^j ≤ (r^2)^j :=
    pow_le_pow_left₀ (sq_nonneg _) hsq _
  have hprod : ‖z‖*‖(1:ℂ)+z^2‖ ≤ 2 := by
    calc
      _ ≤ 1*2 := mul_le_mul hs hsum (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have hju := hN j hj
  have hdpos := hc.trans_le hden
  constructor
  · simp only [u,norm_div,norm_mul,norm_pow]
    apply (div_le_iff₀ hdpos).mpr
    have hbound := mul_le_mul hprod hpow (by positivity) (by norm_num : (0:ℝ) ≤ 2)
    linarith
  · have hedge : ‖z*(z^2)^(j+1)/(1-z^2)^2‖ ≤ 1/16 := by
      rw [norm_div,norm_mul,norm_pow,norm_pow,norm_pow]
      apply (div_le_iff₀ hdpos).mpr
      have hpow' : (‖z‖^2)^(j+1) ≤ (r^2)^j :=
        by rw [pow_succ]; exact (mul_le_of_le_one_right (by positivity) (hsq.trans hρ.le)).trans hpow
      have hbound := mul_le_mul hs hpow' (by positivity) zero_le_one
      linarith
    rw [v,norm_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hedge)
      (add_nonneg (norm_nonneg (z*(z^2)^(j+1)/(1-z^2)^2)) (by norm_num : 0 ≤ (1:ℝ)/16))]

private theorem denom_lower {a b w : ℂ} (ha : ‖a‖ ≤ 1/16) (hb : ‖b‖ ≤ 1/16) (hw : ‖w‖ ≤ 2) :
    (1:ℝ)/2 ≤ ‖1-a-b*w‖ := by
  have h₁ := norm_sub_norm_le (1:ℂ) a
  have h₂ := norm_sub_norm_le (1-a) (b*w)
  rw [norm_one] at h₁
  rw [norm_mul] at h₂
  have := mul_le_mul hb hw (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/16)
  linarith

private theorem inv_bound {z : ℂ} (h : (1:ℝ)/2 ≤ ‖z‖) : ‖z⁻¹‖ ≤ 2 := by
  rw [norm_inv,inv_eq_one_div,div_le_iff₀ (by linarith)]
  linarith

private theorem contraction {a b w w' : ℂ} (ha : ‖a‖ ≤ 1/16) (hb : ‖b‖ ≤ 1/16)
    (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2) :
    dist (1-a-b*w)⁻¹ (1-a-b*w')⁻¹ ≤ (1/4)*dist w w' := by
  let d := 1-a-b*w
  let e := 1-a-b*w'
  have hd := denom_lower ha hb hw
  have he := denom_lower ha hb hw'
  have hd' : d ≠ 0 := norm_ne_zero_iff.mp (by change ‖1-a-b*w‖ ≠ 0; linarith)
  have he' : e ≠ 0 := norm_ne_zero_iff.mp (by change ‖1-a-b*w'‖ ≠ 0; linarith)
  have id : d⁻¹-e⁻¹ = d⁻¹*e⁻¹*b*(w-w') := by
    dsimp [d,e] at *
    field_simp
    ring
  rw [dist_eq_norm, dist_eq_norm]
  change ‖d⁻¹-e⁻¹‖ ≤ _
  rw [id,norm_mul,norm_mul,norm_mul]
  have hi := mul_le_mul (inv_bound hd) (inv_bound he) (norm_nonneg _) (by norm_num)
  have hmul : ‖d⁻¹‖*‖e⁻¹‖*‖b‖ ≤ (1:ℝ)/4 := by
    have hle := mul_le_mul hi hb (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2*2)
    exact hle.trans (by norm_num)
  exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- Canonical tail value wherever the truncations converge. -/
noncomputable def value (j : ℕ) (z : ℂ) : ℂ := limUnder atTop (fun k => trunc j k z)

/-- Every disk of radius strictly below one admits an analytic continued-fraction
tail. The truncations converge uniformly there with an explicit error bound. -/
theorem analytic_tail {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ N, ∀ j ≥ N,
      DifferentiableOn ℂ (value j) (Metric.ball 0 r) ∧
      TendstoUniformlyOn (trunc j) (value j) atTop (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball 0 r, ∀ k : ℕ, dist (trunc j k z) (value j z) ≤ 2*(1/4)^k/(1-1/4) := by
  obtain ⟨N,hN⟩ := small_on_disk hr
  let B := Metric.ball (0:ℂ) r
  have sm (j) (hj : N ≤ j) (z) (hz : z ∈ B) := hN j hj z (by simpa [B] using hz)
  have hb (k j : ℕ) (hj : N ≤ j) (z : ℂ) (hz : z ∈ B) : ‖trunc j k z‖ ≤ 2 := by
    induction k generalizing j with
    | zero => simp [trunc]
    | succ k ih =>
      obtain ⟨hu,hv⟩ := sm j hj z hz
      exact inv_bound (denom_lower hu hv (ih (j+1) (by omega)))
  have hd (k j : ℕ) (hj : N ≤ j) (z : ℂ) (hz : z ∈ B) :
      dist (trunc j k z) (trunc j (k+1) z) ≤ 2*(1/4)^k := by
    induction k generalizing j with
    | zero => simpa [trunc] using hb 1 j hj z hz
    | succ k ih =>
      obtain ⟨hu,hv⟩ := sm j hj z hz
      have hcon := contraction hu hv (hb k (j+1) (by omega) z hz) (hb (k+1) (j+1) (by omega) z hz)
      exact hcon.trans (by nlinarith [ih (j+1) (by omega), pow_succ ((1:ℝ)/4) k])
  have hdiff (k j : ℕ) (hj : N ≤ j) : DifferentiableOn ℂ (trunc j k) B := by
    induction k generalizing j with
    | zero => exact differentiableOn_const 0
    | succ k ih =>
      intro z hz
      have hzlt : ‖z‖ < 1 := (show ‖z‖ < r by simpa [B] using hz).trans hr.2
      have hden : (1:ℂ)-z^2 ≠ 0 := by
        apply sub_ne_zero.mpr
        intro heq
        have := congrArg norm heq
        rw [norm_one,norm_pow] at this
        nlinarith [norm_nonneg z, sq_nonneg (1-‖z‖), mul_pos (sub_pos.mpr hzlt) (by positivity : 0 < 1+‖z‖)]
      have hu : DifferentiableWithinAt ℂ (u j) B z := by unfold u; fun_prop (disch := positivity)
      have hv : DifferentiableWithinAt ℂ (v j) B z := by unfold v; fun_prop (disch := positivity)
      have hne : 1-u j z-v j z*trunc (j+1) k z ≠ 0 := by
        apply norm_ne_zero_iff.mp
        have := denom_lower (sm j hj z hz).1 (sm j hj z hz).2 (hb k (j+1) (by omega) z hz)
        linarith
      exact (((differentiableWithinAt_const 1).sub hu).sub (hv.mul (ih (j+1) (by omega) z hz))).inv hne
  refine ⟨N,fun j hj => ?_⟩
  let g := fun z => limUnder atTop (fun k => trunc j k z)
  have lim (z) (hz : z ∈ B) : Tendsto (fun k => trunc j k z) atTop (𝓝 (g z)) :=
    (cauchySeq_of_le_geometric (1/4) 2 (by norm_num) (fun k => hd k j hj z hz)).tendsto_limUnder
  have err (z) (hz : z ∈ B) := dist_le_of_le_geometric_of_tendsto (1/4) 2
    (by norm_num) (fun k => hd k j hj z hz) (lim z hz)
  have huni : TendstoUniformlyOn (trunc j) g atTop B := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hgeom : Tendsto (fun k : ℕ => 2*((1:ℝ)/4)^k/(1-1/4)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1:ℝ)/4 < 1)).const_mul 2).div_const (1-1/4)
    filter_upwards [hgeom.eventually_lt_const hε] with k hk
    intro z hz
    rw [dist_comm]
    exact (err z hz k).trans_lt hk
  exact ⟨huni.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun k => hdiff k j hj)) Metric.isOpen_ball, huni, err⟩

#print axioms analytic_tail

end InvolutionPoles.Tail
