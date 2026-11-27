module

public import InvolutionPoles.AnalyticTail
public import InvolutionPoles.Obstructions
public import InvolutionPoles.SturmCrossings

@[expose] public section

open Filter Set
open scoped Topology

namespace InvolutionPoles.CF

noncomputable def c (z : ℂ) := (1-z^2)^2
noncomputable def b (j : ℕ) (z : ℂ) := z*(z^2)^(j+1)
noncomputable def a : ℕ → ℂ → ℂ
  | 0, z => 1-z^2-z
  | j+1,z => c z-z*(1+z^2)*(z^2)^(j+1)

/-- Reciprocal of the finite fraction starting at j, using k entries. -/
noncomputable def raw (j : ℕ) : ℕ → ℂ → ℂ
  | 0 => 0
  | k+1 => fun z => (a j z-(b j z)^2*raw (j+1) k z)⁻¹

/-- The germ of the specialized continued fraction in the s-variable. -/
noncomputable def H (z : ℂ) := (1-z^4)*limUnder atTop (fun k => raw 0 k z)

private theorem raw_normed (k j : ℕ) (z : ℂ) (hc : c z ≠ 0) :
    raw (j+1) k z = Tail.trunc (j+1) k z / c z := by
  induction k generalizing j with
  | zero => simp [raw,Tail.trunc]
  | succ k ih =>
    simp only [raw,Tail.trunc,ih (j+1)]
    have he : a (j+1) z-b (j+1) z^2*(Tail.trunc (j+1+1) k z/c z) =
        c z*(1-Tail.u (j+1) z-Tail.v (j+1) z*Tail.trunc (j+1+1) k z) := by
      unfold a Tail.u Tail.v b
      change c z - _ - _ = c z * (1 - _ / c z - (_ / c z)^2 * _)
      field_simp
    rw [he,mul_inv_rev,div_eq_mul_inv]

private theorem norm_c_ne {r : ℝ} (hr : r < 1) {z : ℂ} (hz : z ∈ Metric.ball 0 r) : c z ≠ 0 := by
  have h : ‖z‖ < 1 := (show ‖z‖ < r by simpa using hz).trans hr
  apply pow_ne_zero 2
  intro he
  have eq := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one,norm_pow] at eq
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+‖z‖ by positivity)]

private theorem raw_real (j k : ℕ) (s : ℝ) : (raw j k s).im = 0 := by
  suffices ∃ t : ℝ, raw j k s = (t : ℂ) by obtain ⟨t,ht⟩ := this; simp [ht]
  induction k generalizing j with
  | zero => exact ⟨0,by simp [raw]⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih (j+1)
    refine ⟨(diag s j-(edge s j)^2*t)⁻¹,?_⟩
    cases j <;> simp [raw,a,b,c,diag,edge,ht]

private theorem a_analytic (j : ℕ) (z : ℂ) : AnalyticAt ℂ (a j) z := by
  cases j <;> unfold a <;> dsimp only [c] <;> fun_prop

/-- Reverse-order trailing continuants of the first N rows, after inserting
the analytic reciprocal tail at N. The zero-th continuant is one. -/
noncomputable def P (N : ℕ) : ℕ → ℂ → ℂ
  | 0 => 1
  | 1 => fun z => a (N-1) z-b (N-1) z^2*(Tail.value N z / c z)
  | k+2 => fun z => a (N-(k+2)) z*P N (k+1) z-b (N-(k+2)) z^2*P N k z

private theorem P_origin (N k : ℕ) : P N k 0 = 1 := by
  have ha (j : ℕ) : a j 0 = 1 := by cases j <;> simp [a,c]
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [P,b,ha]
  | more k ih ih' => simp [P,b,ha,ih']

private theorem P_analytic {r : ℝ} {N : ℕ} (hr : r < 1)
    (diff : DifferentiableOn ℂ (Tail.value N) (Metric.ball 0 r))
    (k : ℕ) {z : ℂ} (hz : z ∈ Metric.ball 0 r) : AnalyticAt ℂ (P N k) z := by
  have ht := diff.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hc := norm_c_ne hr hz
  induction k using Nat.twoStepInduction with
  | zero => exact analyticAt_const
  | one =>
    unfold P
    exact (a_analytic _ _).sub (((show AnalyticAt ℂ (b (N-1)) z by unfold b; fun_prop).pow 2).mul
      (ht.div (show AnalyticAt ℂ c z by unfold c; fun_prop) hc))
  | more k h₁ h₂ =>
    exact ((a_analytic _ _).mul h₂).sub
      (((show AnalyticAt ℂ (b (N-(k+2))) z by unfold b; fun_prop).pow 2).mul h₁)

private theorem tail_limit {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r < 1)
    (uni : TendstoUniformlyOn (Tail.trunc N) (Tail.value N) atTop (Metric.ball 0 r))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    Tendsto (fun k => raw N k z) atTop (𝓝 (Tail.value N z / c z)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simpa only [raw_normed _ _ _ (norm_c_ne hr hz)] using
    (uni.tendsto_at hz).div_const (c z)

private theorem a_real (s : ℝ) (j : ℕ) : a j s = (diag s j : ℂ) := by
  cases j <;> simp [a,diag,c]

private theorem b_real (s : ℝ) (j : ℕ) : b j s = (edge s j : ℂ) := by simp [b,edge]

private theorem P_real {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r < 1)
    (uni : TendstoUniformlyOn (Tail.trunc N) (Tail.value N) atTop (Metric.ball 0 r))
    {s : ℝ} (hs : (s : ℂ) ∈ Metric.ball 0 r) (k : ℕ) :
    ((P N k s).re : ℂ) = P N k s := by
  have hi : (Tail.value N s / c s).im = 0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (tail_limit hN hr uni hs))
    simp [Function.comp_def,raw_real]
  have he := Complex.re_add_im (Tail.value N s / c s)
  rw [hi] at he
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at he
  suffices ∃ t : ℝ, P N k s = (t : ℂ) by
    obtain ⟨t,ht⟩ := this
    simp [ht]
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1,by simp [P]⟩
  | one =>
    refine ⟨diag s (N-1) - edge s (N-1)^2*(Tail.value N s / c s).re,?_⟩
    simp only [P,a_real,b_real,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,he]
  | more k ih₀ ih₁ =>
    obtain ⟨x,hx⟩ := ih₀
    obtain ⟨y,hy⟩ := ih₁
    refine ⟨diag s (N-(k+2))*y-edge s (N-(k+2))^2*x,?_⟩
    simp only [P,a_real,b_real,hx,hy,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]

noncomputable def chart (N : ℕ) (z : ℂ) : ℂ := (1-z^4)*(P N (N-1) z / P N N z)

private theorem chart_germ {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : DifferentiableOn ℂ (Tail.value N) (Metric.ball 0 r))
    (hu : TendstoUniformlyOn (Tail.trunc N) (Tail.value N) atTop (Metric.ball 0 r)) :
    H =ᶠ[𝓝 0] chart N := by
  have mem : (0:ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr.1
  have unit (i : Fin (N+1)) : ∀ᶠ z in 𝓝 0, P N i z ≠ 0 :=
    (P_analytic hr.2 hd i mem).continuousAt.eventually_ne (by rw [P_origin]; exact one_ne_zero)
  filter_upwards [Filter.eventually_all.mpr unit,Metric.isOpen_ball.mem_nhds mem] with z hunit hz
  have hn (k) (hk : k ≤ N) : P N k z ≠ 0 := hunit ⟨k,by omega⟩
  have go (k : ℕ) (hk : k+1 ≤ N) :
      Tendsto (fun L => raw (N-(k+1)) (L+(k+1)) z) atTop (𝓝 (P N k z / P N (k+1) z)) := by
    induction k with
    | zero =>
      have h := ((tendsto_const_nhds (x := a (N-1) z)).sub
        ((tail_limit hN hr.2 hu hz).const_mul ((b (N-1) z)^2))).inv₀ (hn 1 hk)
      simpa only [Nat.zero_add,raw,Nat.sub_add_cancel hN,P,Pi.one_apply,one_div] using h
    | succ k ih =>
      let j := N-(k+2)
      have hden : a j z - b j z^2*(P N k z/P N (k+1) z) = P N (k+2) z/P N (k+1) z := by
        rw [P]
        dsimp [j]
        field_simp [hn (k+1) (by omega)]
      have h := ((tendsto_const_nhds (x := a j z)).sub
        ((ih (by omega)).const_mul ((b j z)^2))).inv₀ (by rw [hden]; exact div_ne_zero (hn _ hk) (hn _ (by omega)))
      have hj : j+1 = N-(k+1) := by dsimp [j]; omega
      change Tendsto (fun L => (a j z - b j z^2 * raw (j+1) (L+(k+1)) z)⁻¹) _ _
      rw [hj]
      simpa only [hden,inv_div] using h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  change N = k+1 at hk
  have ht := go k (by omega)
  rw [← hk,Nat.sub_self] at ht
  have lim := (tendsto_add_atTop_iff_nat (f := fun L => raw 0 L z) N).mp ht
  change (1-z^4)*limUnder atTop (fun L => raw 0 L z) = (1-z^4)*(P N (N-1) z/P N N z)
  rw [lim.limUnder_eq]
  simp [hk]

private theorem numerator_nonzero {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    (hz : P N N s = 0) : P N (N-1) s ≠ 0 := by
  apply continuant_nonzero (fun j => a j s) (fun j => b j s) (fun j => P N (N-j) s) N
  · simp [P]
  · intro j _
    rw [b_real]
    exact_mod_cast (mul_ne_zero hs.ne' (pow_ne_zero _ (pow_ne_zero _ hs.ne')) : edge s j ≠ 0)
  · intro j hj
    have eq : N-j = (N-(j+2))+2 := by omega
    conv_lhs => rw [eq,P]
    have h₁ : N-(N-(j+2)+2) = j := by omega
    have h₂ : N-(j+2)+1 = N-(j+1) := by omega
    simp only [h₁,h₂]
  · simpa using hz
  · exact hN

/-- Arbitrarily many genuine denominator zeros on a single analytic chart
of the infinite continued fraction. The chart agrees with H near zero. -/
theorem many_zeros (m : ℕ) :
    ∃ (N : ℕ) (r : ℝ) (z : Fin m ↪ ℝ), 0 < N ∧ r ∈ Ioo (0:ℝ) 1 ∧
      DifferentiableOn ℂ (Tail.value N) (Metric.ball 0 r) ∧ H =ᶠ[𝓝 0] chart N ∧
      ∀ i, z i ∈ Ioo 0 r ∧ P N N (z i) = 0 ∧ P N (N-1) (z i) ≠ 0 := by
  obtain ⟨t,ht,hneg⟩ := negative_even_diagonals m
  obtain ⟨r,htr,hr⟩ := exists_between ht.2
  have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans htr,hr⟩
  obtain ⟨cut,htail⟩ := Tail.analytic_tail hr'
  let N := cut+2*m+2
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨hd,hu,_⟩ := htail N (by dsimp [N]; omega)
  let T := Icc (0:ℝ) t
  let _ : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have mem (s : T) : ((s.val : ℝ) : ℂ) ∈ Metric.ball 0 r := by
    simpa [Real.norm_eq_abs,abs_of_nonneg s.property.1] using s.property.2.trans_lt htr
  let v := fun k (s : T) => (P N k (s.val : ℂ)).re
  let A := fun k (s : T) => diag s.val (N-(k+2))
  let B := fun k (s : T) => (edge s.val (N-(k+2)))^2
  let start : T := ⟨0,left_mem_Icc.mpr ht.1.le⟩
  let finish : T := ⟨t,right_mem_Icc.mpr ht.1.le⟩
  have hv (k) (s : T) : (v k s : ℂ) = P N k s.val := P_real hN hr hu (mem s) k
  obtain ⟨z,hz⟩ := Sturm.terminal_zeros v A B N m cut (by dsimp [N]; omega) start finish
    (by intro k _; apply continuous_iff_continuousAt.mpr; intro s
        change ContinuousAt (Complex.re ∘ P N k ∘ Complex.ofReal ∘ (Subtype.val : T → ℝ)) s
        have hs : ContinuousAt (Complex.ofReal ∘ (Subtype.val : T → ℝ)) s := by fun_prop
        have hmid : ContinuousAt (fun y : T => P N k (y.val : ℂ)) s :=
          ContinuousAt.comp (g := P N k) (f := fun y : T => (y.val : ℂ)) (P_analytic hr hd k (mem s)).continuousAt hs
        exact ContinuousAt.comp (g := Complex.re) (f := fun y : T => P N k (y.val : ℂ)) Complex.continuous_re.continuousAt hmid)
    (by intro x; simp [v,P])
    (by intro k _; simp [v,start,P_origin])
    (by intro k _ s
        apply Complex.ofReal_injective
        simp only [Complex.ofReal_sub,Complex.ofReal_mul,hv,P,Complex.ofReal_pow,A,B,← a_real,← b_real])
    (by intro k hk s hzero
        have hs : 0 < s.val := lt_of_le_of_ne s.property.1 (by
          intro heq
          simp [v,← heq,P_origin] at hzero)
        exact sq_pos_of_pos (mul_pos hs (pow_pos (sq_pos_of_pos hs) _)))
    (by intro i hi
        have ij : N-(cut+2*i+2) = 2*(m-1-i)+2 := by dsimp [N]; omega
        exact ⟨by simpa [A,finish,ij] using hneg ⟨m-1-i,by omega⟩,
          sq_pos_of_pos (mul_pos ht.1 (pow_pos (sq_pos_of_pos ht.1) _))⟩)
  refine ⟨N,r,z.trans (Function.Embedding.subtype _),hN,hr',hd,chart_germ hN hr' hd hu,?_⟩
  intro i
  have zero : P N N (z i).val = 0 := by rw [← hv,hz]; simp
  have pos := lt_of_le_of_ne (z i).property.1 (by intro h; simp [← h,P_origin] at zero)
  exact ⟨⟨pos,(z i).property.2.trans_lt htr⟩,zero,numerator_nonzero hN pos zero⟩

private theorem param_reg {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ param z ∧ deriv param z ≠ 0 := by
  have hsq : ‖z^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hd : 1+z^2 ≠ 0 := by
    intro h
    have : z^2 = -1 := by linear_combination h
    simp [this] at hsq
  have hp : HasDerivAt (fun w : ℂ => 1+w^2) (0+2*z^1) z :=
    (hasDerivAt_const _ (1:ℂ)).add (hasDerivAt_pow 2 _)
  have h : HasDerivAt param ((1*(1+z^2)-z*(0+2*z^1))/(1+z^2)^2) z :=
    (hasDerivAt_id' z).div hp hd
  refine ⟨(analyticAt_id (𝕜 := ℂ) (z := z)).div
    (show AnalyticAt ℂ (fun w : ℂ => 1+w^2) z by fun_prop) hd,?_⟩
  rw [h.deriv]
  apply div_ne_zero _ (pow_ne_zero _ hd)
  intro e
  have : z^2 = 1 := by linear_combination -e
  simp [this] at hsq

private theorem inj_disk : Set.InjOn param (Metric.ball 0 1) := by
  intro z hz w hw he
  have H (s : ℂ) (hs : s ∈ Metric.ball 0 1) : 1+s^2 ≠ 0 := by
    have hn : ‖s‖ < 1 := by simpa using hs
    intro eq
    have h : s^2 = -1 := by linear_combination eq
    have small := pow_lt_one₀ (norm_nonneg _) hn (by decide : 2 ≠ 0)
    rw [← norm_pow,h] at small
    simp at small
  have heq := (div_eq_div_iff (H z hz) (H w hw)).mp he
  have hprod : (z-w)*(1-z*w) = 0 := by linear_combination heq
  have hsmall : ‖z*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg z) (le_of_lt (by simpa using hw))).trans_lt (by simpa using hz)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by
    intro hh
    rw [← sub_eq_zero.mp hh,norm_one] at hsmall
    exact lt_irrefl _ hsmall))

noncomputable def unparam := Function.invFunOn param (Metric.ball 0 1)
noncomputable def G := H ∘ unparam

private theorem unwind {s : ℂ} (hs : s ∈ Metric.ball 0 1) :
    unparam (param s) = s := inj_disk.leftInvOn_invFunOn hs

private theorem chart_mero {N : ℕ} {r : ℝ} (hr : r < 1)
    (hd : DifferentiableOn ℂ (Tail.value N) (Metric.ball 0 r))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) : MeromorphicAt (chart N) z :=
  (show AnalyticAt ℂ (fun z : ℂ => 1-z^4) z by fun_prop).meromorphicAt.mul
    ((P_analytic hr hd _ hz).meromorphicAt.div (P_analytic hr hd _ hz).meromorphicAt)

private theorem lower_congr {f g : ℂ → ℂ} {x : ℂ} (he : f =ᶠ[𝓝 x] g)
    (p : ℕ → Polynomial ℂ) (k : ℕ) : lower p f k =ᶠ[𝓝 x] lower p g k := by
  have hd (i : ℕ) : diff f i =ᶠ[𝓝 x] diff g i := by
    induction i with
    | zero => exact he
    | succ i ih => exact ih.deriv
  induction k with
  | zero => exact Filter.EventuallyEq.rfl
  | succ k ih => exact ih.add (Filter.EventuallyEq.rfl.mul (hd k))

/-- Every germ represented by the explicit continued fraction after the
original rational change of variable fails every nonzero polynomial ODE. -/
theorem no_ode_of_fraction {f : ℂ → ℂ} (repr : f ∘ param =ᶠ[𝓝 0] H)
    (p : ℕ → Polynomial ℂ) (d : ℕ) (hp : p d ≠ 0) :
    ¬ (∀ᶠ x in 𝓝[≠] 0, lower p f (d+1) x = 0) := by
  classical
  intro ode
  let m := (p d).roots.toFinset.card + 1
  obtain ⟨N,r,z,hN,hr,hd,germ,hz⟩ := many_zeros m
  let B := Metric.ball (0:ℂ) r
  let U := param '' B
  let g := chart N ∘ unparam
  have in1 {s : ℂ} (hs : s ∈ B) : s ∈ Metric.ball 0 1 := Metric.ball_subset_ball hr.2.le hs
  have reg {s : ℂ} (hs : s ∈ B) := param_reg (show ‖s‖ < 1 by simpa using in1 hs)
  have eq (s : ℂ) (hs : s ∈ B) : g ∘ param =ᶠ[𝓝 s] chart N := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (in1 hs)] with w hw
    exact congrArg (chart N) (unwind hw)
  have hmer (s : ℂ) (hs : s ∈ B) : MeromorphicAt (g ∘ param) s :=
    (chart_mero hr.2 hd hs).congr ((eq s hs).symm.filter_mono nhdsWithin_le_nhds)
  have hm : MeromorphicOn g U := by
    rintro _ ⟨s,hs,rfl⟩
    exact (meromorphicAt_comp_iff_of_deriv_ne_zero (reg hs).1 (reg hs).2).mp (hmer s hs)
  have hcon : IsPreconnected U := (convex_ball (0:ℂ) r).isPreconnected.image _ (fun s hs => (reg hs).1.continuousAt.continuousWithinAt)
  have base : (0:ℂ) ∈ B := Metric.mem_ball_self hr.1
  have p0 : param 0 = 0 := by simp [param]
  have x0 : (0:ℂ) ∈ U := ⟨0,base,p0⟩
  have fg : f =ᶠ[𝓝 0] g := by
    rw [← p0, ← (reg base).1.hasStrictDerivAt.map_nhds_eq (reg base).2]
    exact (repr.trans germ).trans (eq 0 base).symm
  have ode' : ∀ᶠ x in 𝓝[≠] 0, lower p g (d+1) x = 0 :=
    ((lower_congr fg p (d+1)).filter_mono nhdsWithin_le_nhds).symm.trans ode
  have root (i : Fin m) : (p d).eval (param (z i)) = 0 := by
    obtain ⟨hi,zero,_⟩ := hz i
    have hs : ((z i : ℝ) : ℂ) ∈ B := by
      simpa [B,Real.norm_eq_abs,abs_of_pos hi.1] using hi.2
    have hden : ∀ᶠ w in 𝓝[≠] (z i : ℂ), P N N w ≠ 0 := by
      have mer : MeromorphicOn (P N N) B := fun s hs => (P_analytic hr.2 hd _ hs).meromorphicAt
      have h0 : meromorphicOrderAt (P N N) 0 ≠ ⊤ := by
        rw [(P_analytic hr.2 hd _ base).meromorphicOrderAt_eq,
          (P_analytic hr.2 hd _ base).analyticOrderAt_eq_zero.mpr (by rw [P_origin];exact one_ne_zero)]
        simp
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (mer _ hs)).mp
        (mer.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (0:ℂ) r).isPreconnected base hs h0)
    obtain ⟨n,hn,ho⟩ := pole_of_schur_data ⟨hi.1,hi.2.trans hr.2⟩ N hN
      (fun j => P N (N-j)) (fun j => a j (z i)) (by simpa using zero) (by simp [P])
      (by intro j hj
          have id : N-j = (N-(j+2))+2 := by omega
          conv_lhs => rw [id,P]
          have h₁ : N-(N-(j+2)+2) = j := by omega
          have h₂ : N-(j+2)+1 = N-(j+1) := by omega
          simp only [h₁,h₂,b_real])
      (P_analytic hr.2 hd _ hs) (P_analytic hr.2 hd _ hs) g (hmer _ hs)
      (by filter_upwards [(eq _ hs).filter_mono nhdsWithin_le_nhds,hden] with w hw hdw
          change (g ∘ param) w * P N (N-0) w = (1-w^4)*P N (N-1) w
          rw [hw,chart,Nat.sub_zero]; field_simp)
    exact pole_forces_leading_root hcon hm x0 ⟨_,hs,rfl⟩ p d ode' hn ho
  let J (i : Fin m) : (p d).roots.toFinset := ⟨param (z i), by
    simpa [Polynomial.mem_roots hp,Polynomial.IsRoot] using root i⟩
  have hinj : Function.Injective J := by
    intro i j eqv
    apply z.injective
    apply Complex.ofReal_injective
    apply inj_disk _ _ (congrArg Subtype.val eqv)
    all_goals simp [Real.norm_eq_abs,abs_of_pos (hz _).1.1]; exact (hz _).1.2.trans hr.2
  have count := Fintype.card_le_of_injective J hinj
  simp [m] at count

/-- Unconditional analytic non-D-finiteness of the explicit continued
fraction, expressed in the x-coordinate. -/
theorem continued_fraction_non_dfinite (p : ℕ → Polynomial ℂ) (d : ℕ) (hp : p d ≠ 0) :
    ¬ (∀ᶠ x in 𝓝[≠] 0, lower p G (d+1) x = 0) := by
  apply no_ode_of_fraction _ p d hp
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with w hw
  exact congrArg H (unwind hw)

theorem analytic_G : AnalyticAt ℂ G 0 := by
  obtain ⟨N,r,_,_,hr,hd,germ,_⟩ := many_zeros 0
  have mem : (0:ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr.1
  have hchart : AnalyticAt ℂ (chart N) 0 :=
    (show AnalyticAt ℂ (fun z : ℂ => 1-z^4) 0 by fun_prop).mul
      ((P_analytic hr.2 hd _ mem).div (P_analytic hr.2 hd _ mem) (by rw [P_origin]; exact one_ne_zero))
  have eq : G ∘ param =ᶠ[𝓝 0] H := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with w hw
    exact congrArg H (unwind hw)
  obtain ⟨ha,hn⟩ := param_reg (z := 0) (by simp)
  simpa [param] using (analyticAt_comp_iff_of_deriv_ne_zero ha hn).mp
    (hchart.congr (eq.trans germ).symm)

#print axioms continued_fraction_non_dfinite

end InvolutionPoles.CF
