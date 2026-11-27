module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace InvolutionPoles

/-- The diagonal and upper off-diagonal magnitude of the specialized Jacobi matrix. -/
def diag (s : ℝ) : ℕ → ℝ
  | 0 => 1 - s^2 - s
  | j+1 => (1-s^2)^2 - s * (1+s^2) * (s^2)^(j+1)

def edge (s : ℝ) (j : ℕ) : ℝ := s * (s^2)^(j+1)

/-- No cancellation in the trailing-minor recurrence, for an arbitrary final
diagonal (in particular, one modified by a Schur complement). -/
theorem continuant_nonzero {K : Type*} [Field K] (a b D : ℕ → K) (N : ℕ)
    (last : D N = 1) (edges : ∀ j, j+2 ≤ N → b j ≠ 0)
    (rec : ∀ j, j+2 ≤ N → D j = a j * D (j+1) - (b j)^2 * D (j+2))
    (first : D 0 = 0) (hN : 0 < N) : D 1 ≠ 0 := by
  intro second
  have pair : ∀ k, k < N → D k = 0 ∧ D (k+1) = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨first, second⟩
    | succ k ih =>
      intro hk
      obtain ⟨h₀,h₁⟩ := ih (by omega)
      have step := rec k (by omega)
      rw [h₀,h₁,mul_zero,zero_sub,eq_comm,neg_eq_zero] at step
      exact ⟨h₁,(mul_eq_zero.mp step).resolve_left (pow_ne_zero _ (edges k (by omega)))⟩
  have h := (pair (N-1) (by omega)).2
  rw [Nat.sub_add_cancel hN,last] at h
  exact one_ne_zero h

/-- Arbitrarily many selected nonadjacent diagonal entries are strictly negative
at a common parameter inside the unit interval. -/
theorem negative_even_diagonals (m : ℕ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ i : Fin m, diag t (2*i.val+2) < 0 := by
  have hlim (i : Fin m) : ContinuousAt (fun s => diag s (2*i.val+2)) 1 := by
    simp only [diag]
    fun_prop
  have he (i : Fin m) : ∀ᶠ s in 𝓝 (1 : ℝ), diag s (2*i.val+2) < 0 := by
    apply (hlim i).eventually_lt continuousAt_const
    simp [diag]
  have hall := Filter.eventually_all.mpr he
  have hleft := hall.filter_mono (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hpos : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, h₀, h₁⟩ := (hleft.and (hpos.and self_mem_nhdsWithin)).exists
  exact ⟨t, ⟨h₀,h₁⟩, ht⟩

/-- Distinct zero crossings for continuous branches with no simultaneous zeros. -/
theorem distinct_crossings {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (v : Fin m → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (v i) (Icc 0 t))
    (start : ∀ i, 0 < v i 0) (finish : ∀ i, v i t < 0)
    (simple : ∀ s ∈ Ioo 0 t, ∀ i j, v i s = 0 → v j s = 0 → i = j) :
    ∃ z : Fin m ↪ ℝ, ∀ i, z i ∈ Ioo 0 t ∧ v i (z i) = 0 := by
  classical
  have ex (i : Fin m) : ∃ s ∈ Ioo 0 t, v i s = 0 := by
    obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' ht (hc i)
      (show (0 : ℝ) ∈ Icc (v i t) (v i 0) from ⟨(finish i).le, (start i).le⟩)
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 (by rintro rfl; linarith [start i]),
      lt_of_le_of_ne hs.2 (by rintro rfl; linarith [finish i])⟩, hz⟩
  choose z hmem hz using ex
  exact ⟨⟨z, fun i j eq => simple (z i) (hmem i) i j (hz i) (eq ▸ hz j)⟩,
    fun i => ⟨hmem i,hz i⟩⟩

/-- The order-k complex derivative. -/
noncomputable def diff (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | k+1 => deriv (diff f k)

private theorem diff_meromorphic {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f x) (k : ℕ) :
    MeromorphicAt (diff f k) x := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.deriv

private theorem diff_order {f : ℂ → ℂ} {x : ℂ} {n : ℤ} (hn : n < 0)
    (ho : meromorphicOrderAt f x = n) (k : ℕ) :
    meromorphicOrderAt (diff f k) x = ↑(n-(k : ℤ)) := by
  induction k with
  | zero => simpa [diff] using ho
  | succ k ih =>
    have hne : ((n-(k : ℤ) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n-(k : ℤ) ≠ 0)
    simpa [diff, sub_sub] using meromorphicOrderAt_deriv_eq_sub_one hne ih

/-- The sum of the terms of orders zero through k-1 of a polynomial ODE. -/
noncomputable def lower (p : ℕ → ℂ[X]) (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => 0
  | k+1 => lower p f k + (fun x => (p k).eval x) * diff f k

private theorem coeff_analytic (p : ℂ[X]) (x : ℂ) :
    AnalyticAt ℂ (fun z => p.eval z) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | monomial n a =>
    simpa [Pi.mul_def, Pi.pow_def, id_def] using (analyticAt_const (v := a) (𝕜 := ℂ) (x := x)).mul
      ((analyticAt_id (𝕜 := ℂ) (z := x)).pow n)

private theorem lower_meromorphic (p : ℕ → ℂ[X]) {f : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicAt f x) (k : ℕ) : MeromorphicAt (lower p f k) x := by
  induction k with
  | zero => exact MeromorphicAt.const 0 x
  | succ k ih => exact ih.add (((coeff_analytic _ _).meromorphicAt).mul (diff_meromorphic hf k))

private theorem lower_order (p : ℕ → ℂ[X]) {f : ℂ → ℂ} {x : ℂ} {n : ℤ}
    (hf : MeromorphicAt f x) (hn : n < 0) (ho : meromorphicOrderAt f x = n) (k : ℕ) :
    (↑(n-(k : ℤ)) : WithTop ℤ) < meromorphicOrderAt (lower p f k) x := by
  induction k with
  | zero => simp [lower]
  | succ k ih =>
    have hlt : (↑(n-((k+1 : ℕ) : ℤ)) : WithTop ℤ) < ↑(n-(k : ℤ)) := by
      exact_mod_cast (by omega : n-((k+1 : ℕ) : ℤ) < n-(k : ℤ))
    have ha := coeff_analytic (p k) x
    apply lt_of_lt_of_le _ (meromorphicOrderAt_add (lower_meromorphic p hf k)
      (ha.meromorphicAt.mul (diff_meromorphic hf k)))
    refine lt_min (hlt.trans ih) (hlt.trans_le ?_)
    rw [meromorphicOrderAt_mul ha.meromorphicAt (diff_meromorphic hf k), diff_order hn ho]
    exact le_add_of_nonneg_left ha.meromorphicOrderAt_nonneg

/-- Every pole in a preconnected meromorphic domain is a root of the leading
coefficient of any polynomial ODE holding as a punctured germ at one point. -/
theorem pole_forces_leading_root {U : Set ℂ} (hU : IsPreconnected U)
    {f : ℂ → ℂ} (hf : MeromorphicOn f U) {base x : ℂ} (hbase : base ∈ U) (hx : x ∈ U)
    (p : ℕ → ℂ[X]) (d : ℕ)
    (ode : ∀ᶠ z in 𝓝[≠] base, lower p f (d+1) z = 0)
    {n : ℤ} (hn : n < 0) (ho : meromorphicOrderAt f x = n) : (p d).eval x = 0 := by
  by_contra h
  have hm : MeromorphicOn (lower p f (d+1)) U := fun z hz => lower_meromorphic p (hf z hz) _
  have hh := hm.meromorphicOrderAt_eq_top_of_isPreconnected hU hbase hx
    (meromorphicOrderAt_eq_top_iff.mpr ode)
  have hlead : meromorphicOrderAt ((fun z => (p d).eval z) * diff f d) x = ↑(n-(d : ℤ)) :=
    (meromorphicOrderAt_mul_of_ne_zero (coeff_analytic _ _) h).trans (diff_order hn ho d)
  have hlt := lower_order p (hf x hx) hn ho d
  rw [lower, meromorphicOrderAt_add_eq_right_of_lt (lower_meromorphic p (hf x hx) d)
    (hlead ▸ hlt), hlead] at hh
  exact WithTop.coe_ne_top hh

/-- Infinitely many poles exclude every nontrivial polynomial-coefficient ODE
for the germ at base, including equations whose leading coefficient vanishes there. -/
theorem infinite_poles_exclude_ode {U : Set ℂ} (hU : IsPreconnected U)
    {f : ℂ → ℂ} (hf : MeromorphicOn f U) {base : ℂ} (hbase : base ∈ U)
    (poles : {x ∈ U | ∃ n : ℤ, n < 0 ∧ meromorphicOrderAt f x = n}.Infinite)
    (p : ℕ → ℂ[X]) (d : ℕ) (hp : p d ≠ 0) :
    ¬ (∀ᶠ z in 𝓝[≠] base, lower p f (d+1) z = 0) := by
  intro ode
  apply poles
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  rintro x ⟨hx,n,hn,ho⟩
  exact pole_forces_leading_root hU hf hbase hx p d ode hn ho


/-- The parameter change in the continued fraction. -/
noncomputable def param (s : ℂ) : ℂ := s / (1 + s^2)

private theorem param_regular {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ param (s : ℂ) ∧ deriv param (s : ℂ) ≠ 0 := by
  have hd : 1 + (s : ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : 1+s^2 ≠ 0)
  have hpow : HasDerivAt (fun z : ℂ => 1+z^2) (0+2*(s:ℂ)^1) (s:ℂ) :=
    (hasDerivAt_const _ (1 : ℂ)).add (hasDerivAt_pow 2 _)
  have h : HasDerivAt param
      ((1*(1+(s : ℂ)^2)-(s : ℂ)*(0+2*(s : ℂ)^1))/(1+(s : ℂ)^2)^2) (s : ℂ) :=
    (hasDerivAt_id' (s:ℂ)).div hpow hd
  refine ⟨(analyticAt_id (𝕜 := ℂ) (z := (s : ℂ))).div
    (show AnalyticAt ℂ (fun z : ℂ => 1+z^2) (s:ℂ) by fun_prop) hd, ?_⟩
  rw [h.deriv]
  apply div_ne_zero _ (pow_ne_zero _ hd)
  exact_mod_cast (by nlinarith [mul_pos (sub_pos.mpr hs.2) (show 0 < 1+s by linarith [hs.1])]
    : 1*(1+s^2)-s*(0+2*s^1) ≠ 0)

private theorem param_injective : Set.InjOn (fun s : ℝ => param s) (Ioo 0 1) := by
  intro a ha b hb eq
  have h₁ : (1:ℂ)+(a:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 1+a^2 ≠ 0)
  have h₂ : (1:ℂ)+(b:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 1+b^2 ≠ 0)
  have h := (div_eq_div_iff h₁ h₂).mp eq
  have hab : a*(1+b^2) = b*(1+a^2) := by exact_mod_cast h
  have hz : (a-b)*(1-a*b) = 0 := by linarith only [hab]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (sub_ne_zero.mpr (ne_of_gt (by nlinarith [mul_lt_mul_of_pos_right ha.2 hb.1, hb.2] : 1 > a*b))))

/-- At a zero of the denominator, the actual specialized prefactor and
off-diagonal recurrence force a pole in the original x-coordinate. The
identity of meromorphic germs is stated after cross multiplication. -/
theorem pole_of_schur_data {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (N : ℕ) (hN : 0 < N) (D : ℕ → ℂ → ℂ) (a : ℕ → ℂ)
    (h₀ : D 0 s = 0) (last : D N s = 1)
    (rec : ∀ j, j+2 ≤ N → D j s = a j * D (j+1) s -
      (edge s j : ℂ)^2 * D (j+2) s)
    (an₀ : AnalyticAt ℂ (D 0) (s : ℂ)) (an₁ : AnalyticAt ℂ (D 1) (s : ℂ))
    (f : ℂ → ℂ) (hm : MeromorphicAt (f ∘ param) (s : ℂ))
    (ident : (f ∘ param) * D 0 =ᶠ[𝓝[≠] (s : ℂ)] (fun z : ℂ => 1-z^4) * D 1) :
    ∃ n : ℤ, n < 0 ∧ meromorphicOrderAt f (param s) = n := by
  have h₁ := continuant_nonzero a (fun j => (edge s j : ℂ)) (fun j => D j s) N
    last (fun j _ => by exact_mod_cast (show edge s j ≠ 0 by exact mul_ne_zero hs.1.ne' (pow_ne_zero _ (pow_ne_zero _ hs.1.ne')))) rec h₀ hN
  have hfac : (1 : ℂ)-(s : ℂ)^4 ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hs.1.le hs.2 (by decide : 4 ≠ 0))))
  have an : AnalyticAt ℂ ((fun z : ℂ => 1-z^4) * D 1) (s : ℂ) :=
    (show AnalyticAt ℂ (fun z : ℂ => 1-z^4) (s : ℂ) by fun_prop).mul an₁
  have val : (((fun z : ℂ => 1-z^4) * D 1 : ℂ → ℂ) (s : ℂ)) ≠ 0 := mul_ne_zero hfac h₁
  have horder := meromorphicOrderAt_congr ident
  rw [meromorphicOrderAt_mul hm an₀.meromorphicAt, an.meromorphicOrderAt_eq,
    an.analyticOrderAt_eq_zero.mpr val] at horder
  have hpos : 0 < meromorphicOrderAt (D 0) (s : ℂ) := by
    refine lt_of_le_of_ne an₀.meromorphicOrderAt_nonneg ?_
    rw [an₀.meromorphicOrderAt_eq]
    cases h : analyticOrderAt (D 0) (s : ℂ) with
    | top => simp
    | coe k =>
      have hk : k ≠ 0 := by
        intro hk
        simp [hk] at h
        exact an₀.analyticOrderAt_eq_zero.mp h h₀
      simp only [ENat.map_natCast]
      exact_mod_cast hk.symm
  have hneg : meromorphicOrderAt (f ∘ param) (s : ℂ) < 0 := by
    by_contra! hnon
    have hbad := hpos.trans_le (le_add_of_nonneg_left hnon)
    rw [horder] at hbad
    simp at hbad
  obtain ⟨ha,hd⟩ := param_regular hs
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero ha hd] at hneg
  cases ho : meromorphicOrderAt f (param s) with
  | top => simp [ho] at hneg
  | coe n => exact ⟨n, by simpa [ho] using hneg, rfl⟩


/-- Coefficient specialization of a nontrivial polynomial relation. Rows
may be indexed by an infinite set. The conclusion remains nontrivial even
when every coefficient of the original relation vanishes at y. -/
private theorem specialize_relation {ι : Type*} (m : ℕ) (A : ι → Fin m → ℂ[X])
    (y : ℂ) (P : Fin m → ℂ[X]) (j : Fin m) (hne : P j ≠ 0)
    (rel : ∀ n, ∑ i, P i * A n i = 0) :
    ∃ q : Fin m → ℂ, (∃ i, q i ≠ 0) ∧ ∀ n, ∑ i, q i * (A n i).eval y = 0 := by
  classical
  by_cases h : ∃ i, (P i).eval y ≠ 0
  · refine ⟨fun i => (P i).eval y, h, fun n => ?_⟩
    simpa [eval_finsetSum] using congrArg (eval y) (rel n)
  push Not at h
  have hdvd (i : Fin m) : X - C y ∣ P i := dvd_iff_isRoot.mpr (h i)
  choose Q hQ using hdvd
  have hQj : Q j ≠ 0 := by intro hj; simp [hQ j, hj] at hne
  have hb : (X - C y : ℂ[X]) ≠ 0 := X_sub_C_ne_zero y
  have hdeg : (Q j).natDegree < (P j).natDegree := by
    rw [hQ j, natDegree_mul hb hQj, natDegree_X_sub_C]
    omega
  apply specialize_relation m A y Q j hQj
  intro n
  apply (mul_eq_zero.mp (show (X-C y) * (∑ i, Q i * A n i) = 0 by
    simpa [Finset.mul_sum, ← mul_assoc, ← hQ] using rel n)).resolve_left hb
termination_by (P j).natDegree

/-- Coefficient of x^n in x^shift times the k-th formal derivative. -/
def odeColumn {R : Type*} [Semiring R] (a : ℕ → R) (shift k n : ℕ) : R :=
  if shift ≤ n then ((n-shift+k).descFactorial k : R) * a (n-shift+k) else 0

/-- A nonzero linear differential operator in x with coefficients polynomial
in x over R annihilates the series with coefficients a. The injectivity
condition ensures distinct monomials x^shift times the k-th derivative. -/
def HasFormalODE {R : Type*} [Semiring R] (a : ℕ → R) : Prop :=
  ∃ (m : ℕ) (terms : Fin m ↪ ℕ × ℕ) (P : Fin m → R), (∃ j, P j ≠ 0) ∧
    ∀ n, ∑ i, P i * odeColumn a (terms i).1 (terms i).2 n = 0

theorem specialize_formal_ode (a : ℕ → ℂ[X]) (y : ℂ) (h : HasFormalODE a) :
    HasFormalODE (fun n => (a n).eval y) := by
  obtain ⟨m,terms,P,⟨j,hj⟩,rel⟩ := h
  obtain ⟨q,hq,eq⟩ := specialize_relation m
    (fun n i => odeColumn a (terms i).1 (terms i).2 n) y P j hj rel
  refine ⟨m,terms,q,hq,fun n => ?_⟩
  simpa [odeColumn,apply_ite (eval y)] using eq n

/-- The forbidden patterns have their largest entry first and smallest
last. The middle two distinct entries can occur in either order. -/
def admissible {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, π (π i) = i) ∧ ¬ ∃ i j k l, i < j ∧ j < k ∧ k < l ∧
    π l < π j ∧ π l < π k ∧ π j < π i ∧ π k < π i

noncomputable def descentCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n =>
    ∃ j : Fin n, j.val = i.val+1 ∧ π j < π i)).card

noncomputable def admissiblePerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter admissible

noncomputable def descentPolynomial (n : ℕ) : ℂ[X] :=
  ∑ π ∈ admissiblePerms n, X^(descentCount π)

noncomputable def counts (n : ℕ) : ℂ := (admissiblePerms n).card

theorem descentPolynomial_at_one (n : ℕ) : (descentPolynomial n).eval 1 = counts n := by
  simp [descentPolynomial, counts, eval_finsetSum]

/-- The univariate non-D-finiteness assertion implies the absence of even
an x-only ODE for the actual descent-refined bivariate counting series. -/
theorem descent_refinement (h : ¬ HasFormalODE counts) : ¬ HasFormalODE descentPolynomial := by
  intro eq
  have := specialize_formal_ode descentPolynomial 1 eq
  exact h (by simpa only [descentPolynomial_at_one] using this)

#print axioms descent_refinement
#print axioms pole_of_schur_data
#print axioms continuant_nonzero
#print axioms negative_even_diagonals
#print axioms distinct_crossings
#print axioms infinite_poles_exclude_ode

end InvolutionPoles
