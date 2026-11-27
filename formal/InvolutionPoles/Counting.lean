module

public import InvolutionPoles.ContinuedFraction
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace InvolutionPoles

/-- Taylor coefficients at the origin of the explicit continued fraction,
in the original variable x. -/
noncomputable def fractionCoeff (n : ℕ) : ℂ := diff CF.G n 0 / n.factorial

private theorem diff_add_order (f : ℂ → ℂ) (n k : ℕ) :
    iteratedDeriv n (diff f k) = diff f (n+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ,ih,Nat.succ_add,diff]

private theorem column_sum (a k : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => odeColumn fractionCoeff a k n*z^n)
      (z^a*diff CF.G k z) := by
  have analytic (i : ℕ) : AnalyticAt ℂ (diff CF.G i) 0 := by
    induction i with
    | zero => exact CF.analytic_G
    | succ i ih => exact ih.deriv
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (analytic k).eventually_analyticAt
  have hdiff : DifferentiableOn ℂ (diff CF.G k) (Metric.ball 0 r) :=
    fun _ hz => (hball hz).differentiableAt.differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  let term := fun n => odeColumn fractionCoeff a k n*z^n
  have tail : HasSum (fun n => term (n+a)) (z^a*diff CF.G k z) := by
    apply ((Complex.hasSum_taylorSeries_on_ball hdiff hz).mul_left (z^a)).congr_fun
    intro n
    have hfac : (n.factorial : ℂ)*((n+k).descFactorial k : ℂ) = ((n+k).factorial : ℂ) := by
      exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left k n))
    have hpos : ((n+k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [term,odeColumn,Nat.le_add_left,ite_true,Nat.add_sub_cancel,
      fractionCoeff,pow_add,sub_zero,smul_eq_mul,diff_add_order]
    field_simp
    linear_combination (z^n*z^a*diff CF.G (n+k) 0)*hfac
  have head : ∑ i ∈ Finset.range a, term i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [term,odeColumn,not_le.mpr (Finset.mem_range.mp hi)]
  simpa only [head,add_zero] using (hasSum_nat_add_iff a).mp tail

private theorem lower_sum (p : ℕ → ℂ[X]) (f : ℂ → ℂ) (d : ℕ) (z : ℂ) :
    lower p f d z = ∑ k ∈ Finset.range d, (p k).eval z*diff f k z := by
  induction d with
  | zero => simp [lower]
  | succ d ih => simpa [lower,Finset.sum_range_succ] using congrArg (· + (p d).eval z*diff f d z) ih

/-- The Taylor series of the explicit fraction is not D-finite, in the
coefficient-by-coefficient sense defined by HasFormalODE. -/
theorem fraction_series_non_dfinite : ¬ HasFormalODE fractionCoeff := by
  classical
  rintro ⟨m,I,q,⟨j,hj⟩,rel⟩
  let p (k : ℕ) : ℂ[X] := ∑ i, if (I i).2 = k then monomial (I i).1 (q i) else 0
  have pc (i : Fin m) : (p (I i).2).coeff (I i).1 = q i := by
    unfold p
    rw [finsetSum_coeff,Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      by_cases hk : (I l).2 = (I i).2
      · have ha : (I l).1 ≠ (I i).1 := fun h => hli (I.injective (Prod.ext h hk))
        simp [hk,coeff_monomial,Ne.symm ha]
      · simp [hk]
    · simp
  have nz (i : Fin m) (hi : q i ≠ 0) : p (I i).2 ≠ 0 := by
    intro h
    have he := pc i
    simp [h,hi.symm] at he
  let M := Finset.univ.sup (fun i : Fin m => (I i).2)
  have bound (i : Fin m) : (I i).2 ≤ M := Finset.le_sup (f := fun i : Fin m => (I i).2) (Finset.mem_univ i)
  let d := Nat.findGreatest (fun k => p k ≠ 0) M
  have hp : p d ≠ 0 := Nat.findGreatest_spec (P := fun k => p k ≠ 0) (bound j) (nz j hj)
  have max' (i : Fin m) (h : q i ≠ 0) : (I i).2 ≤ d :=
    Nat.le_findGreatest (P := fun k => p k ≠ 0) (bound i) (nz i h)
  apply CF.continued_fraction_non_dfinite p d hp
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [Filter.eventually_all.mpr (fun i : Fin m => column_sum (I i).1 (I i).2)] with z hz
  have rhs : ∑ i, q i*(z^(I i).1*diff CF.G (I i).2 z) = 0 := by
    have hs := hasSum_sum (s := Finset.univ) (fun i _ => (hz i).mul_left (q i))
    have he : (fun n => ∑ i, q i*(odeColumn fractionCoeff (I i).1 (I i).2 n*z^n)) = 0 := by
      funext n
      simp_rw [← mul_assoc,← Finset.sum_mul,rel,zero_mul,Pi.zero_apply]
    rw [he] at hs
    exact hs.unique hasSum_zero
  rw [lower_sum]
  calc
    _ = ∑ k ∈ Finset.range (d+1), ∑ i : Fin m,
          if (I i).2 = k then q i*(z^(I i).1*diff CF.G k z) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [p,eval_finsetSum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Eq.trans _ rhs
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq]
      by_cases h : q i = 0
      · simp [h]
      · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le (max' i h))]

/-- Exact interface to the enumerative input (the specialization of BCS
Theorem 8.18). The argument is a hypothesis, never a declared axiom. -/
theorem conjecture_of_enumeration (enumeration : ∀ n, counts n = fractionCoeff n) :
    (¬ HasFormalODE counts) ∧ (¬ HasFormalODE descentPolynomial) := by
  have h : ¬ HasFormalODE counts := fun eq =>
    fraction_series_non_dfinite (funext enumeration ▸ eq)
  exact ⟨h,descent_refinement h⟩

#print axioms fraction_series_non_dfinite
#print axioms conjecture_of_enumeration

end InvolutionPoles
