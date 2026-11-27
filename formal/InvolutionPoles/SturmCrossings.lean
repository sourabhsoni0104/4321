module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Set Filter
open scoped Topology

namespace InvolutionPoles.Sturm

/-- Twice the variation of sign along an edge, counting a zero endpoint as
half a sign change. Chains below never have adjacent zero entries. -/
noncomputable def weight (a b : ℝ) : ℤ :=
  if a*b < 0 then 2 else if a*b = 0 then 1 else 0

noncomputable def variation {T : Type*} (v : ℕ → T → ℝ) : ℕ → T → ℤ
  | 0, _ => 0
  | k+1, x => variation v k x + weight (v k x) (v (k+1) x)

@[simp] private theorem weight_zero_right_aux (a : ℝ) : weight a 0 = 1 := by simp [weight]

private theorem pair_weight {a c : ℝ} (hac : a*c < 0) (b : ℝ) :
    weight a b + weight b c = 2 := by
  rcases mul_neg_iff.mp hac with ⟨ha,hc⟩ | ⟨ha,hc⟩ <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [weight, mul_neg_iff, *] <;> grind

private theorem w_range (a b : ℝ) : 0 ≤ weight a b ∧ weight a b ≤ 2 := by
  unfold weight
  split <;> simp_all; split <;> decide

private theorem w_lower {a b c A B : ℝ} (ha : A < 0) (hb : 0 < B)
    (rec : c = A*b - B*a) (hn : a ≠ 0 ∨ b ≠ 0) :
    2 ≤ weight a b + weight b c := by
  subst c
  rcases lt_trichotomy b 0 with h | rfl | h
  · by_cases h' : 0 < a
    · have hneg := mul_neg_of_pos_of_neg h' h
      have := (w_range b (A*b-B*a)).1
      simp only [weight, hneg, ite_true] at *
      omega
    · have hc := sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt h')).trans_lt (mul_pos_of_neg_of_neg ha h))
      have hneg := mul_neg_of_neg_of_pos h hc
      have := (w_range a b).1
      simp only [weight, hneg, ite_true] at *
      omega
  · simp [weight]
  · by_cases h' : a < 0
    · have hneg := mul_neg_of_neg_of_pos h' h
      have := (w_range b (A*b-B*a)).1
      simp only [weight, hneg, ite_true] at *
      omega
    · have hc := sub_neg.mpr ((mul_neg_of_neg_of_pos ha h).trans_le (mul_nonneg hb.le (le_of_not_gt h')))
      have hneg := mul_neg_of_pos_of_neg h hc
      have := (w_range a b).1
      simp only [weight, hneg, ite_true] at *
      omega

private def Stable {T : Type*} [TopologicalSpace T] (V : T → ℤ) (x : T) :=
  V x % 2 = 0 ∧ ∀ᶠ y in 𝓝 x, V y = V x

private def Crossing {T : Type*} [TopologicalSpace T] (V : T → ℤ) (x : T) :=
  V x % 2 = 1 ∧ ∀ᶠ y in 𝓝 x, V x - 1 ≤ V y ∧ V y ≤ V x + 1

/-- Interior zeros contribute exactly one sign change, independent of their
own sign nearby. Only a terminal zero can change the total variation. -/
private theorem local_variation {T : Type*} [TopologicalSpace T] (v : ℕ → T → ℝ)
    (N : ℕ) (cont : ∀ k ≤ N, Continuous (v k)) (first : ∀ x, v 0 x ≠ 0)
    (adj : ∀ k < N, ∀ x, v k x ≠ 0 ∨ v (k+1) x ≠ 0)
    (interior : ∀ k, k+2 ≤ N → ∀ x, v (k+1) x = 0 → v k x*v (k+2) x < 0)
    (k : ℕ) (hk : k ≤ N) (x : T) :
    (v k x ≠ 0 → Stable (variation v k) x) ∧
    (v k x = 0 → Crossing (variation v k) x) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact ⟨fun _ => ⟨rfl, Eventually.of_forall (fun _ => rfl)⟩,
        fun hz => False.elim (first x hz)⟩
    | succ k =>
      have prev := ih k (by omega) (by omega)
      constructor
      · intro hlast
        by_cases hm : v k x = 0
        · cases k with
          | zero => exact False.elim (first x hm)
          | succ k =>
            have hneg := interior k (by omega) x hm
            have hn : v k x ≠ 0 := fun hz => by simp [hz] at hneg
            obtain ⟨hp,he⟩ := (ih k (by omega) (by omega)).1 hn
            have he' := ((cont k (by omega)).mul (cont (k+2) hk)).continuousAt.eventually_lt
              continuousAt_const hneg
            have eq (y : T) (hy : v k y*v (k+2) y < 0) :
                variation v (k+2) y = variation v k y+2 := by
              simp only [variation, add_assoc, pair_weight hy]
            refine ⟨by rw [eq x hneg]; omega, ?_⟩
            filter_upwards [he,he'] with y hy hy'
            rw [eq y hy',eq x hneg,hy]
        · obtain ⟨hp,he⟩ := prev.1 hm
          have hc := ((cont k (by omega)).mul (cont (k+1) hk)).continuousAt (x := x)
          rcases lt_or_gt_of_ne (mul_ne_zero hm hlast) with hneg | hpos
          · have he' := hc.eventually_lt continuousAt_const hneg
            refine ⟨by simp only [variation,weight,hneg,ite_true]; omega, ?_⟩
            filter_upwards [he,he'] with y hy hy'
            change v k y * v (k+1) y < 0 at hy'
            simp only [variation,weight,hy,hy',hneg,ite_true]
          · have he' := continuousAt_const.eventually_lt hc hpos
            refine ⟨by simpa [variation,weight,hpos.not_gt,hpos.ne'] using hp, ?_⟩
            filter_upwards [he,he'] with y hy hy'
            change 0 < v k y * v (k+1) y at hy'
            simp [variation,weight,hy,hpos.not_gt,hpos.ne',hy'.not_gt,hy'.ne']
      · intro hz
        obtain ⟨hp,he⟩ := prev.1 ((adj k (by omega) x).resolve_right (not_ne_iff.mpr hz))
        refine ⟨by simp [variation,weight,hz]; omega, ?_⟩
        filter_upwards [he] with y hy
        have bounds := w_range (v k y) (v (k+1) y)
        simp only [variation,hy,hz,weight_zero_right_aux]
        omega

/-- A continuous continuant chain on a connected parameter space has at
least m distinct zeros of its terminal entry if it starts all-positive and
ends with m consecutive disjoint pairs of edges having negative middle
diagonal. Coefficients B are squared off-diagonals. Zero B at the initial
parameter is allowed whenever the middle entry is nonzero. -/
theorem terminal_zeros {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (v A B : ℕ → T → ℝ) (N m offset : ℕ) (size : offset+2*m ≤ N)
    (start finish : T) (cont : ∀ k ≤ N, Continuous (v k))
    (first : ∀ x, v 0 x ≠ 0) (initial : ∀ k ≤ N, 0 < v k start)
    (rec : ∀ k, k+2 ≤ N → ∀ x, v (k+2) x = A k x*v (k+1) x - B k x*v k x)
    (offdiag : ∀ k, k+2 ≤ N → ∀ x, v (k+1) x = 0 → 0 < B k x)
    (blocks : ∀ i < m, A (offset+2*i) finish < 0 ∧ 0 < B (offset+2*i) finish) :
    ∃ z : Fin m ↪ T, ∀ i, v N (z i) = 0 := by
  classical
  have adj (k : ℕ) (hk : k < N) (x : T) : v k x ≠ 0 ∨ v (k+1) x ≠ 0 := by
    induction k with
    | zero => exact Or.inl (first x)
    | succ k ih =>
      by_cases h : v (k+1) x = 0
      · have hn := (ih (by omega)).resolve_right (not_ne_iff.mpr h)
        have hb := (offdiag k (by omega) x h).ne'
        right
        simpa [rec k (by omega) x,h] using mul_ne_zero hb hn
      · exact Or.inl h
  have interior (k) (hk : k+2 ≤ N) (x) (h : v (k+1) x = 0) :
      v k x*v (k+2) x < 0 := by
    have hn := (adj k (by omega) x).resolve_right (not_ne_iff.mpr h)
    rw [rec k hk x,h,mul_zero,zero_sub]
    nlinarith [mul_pos (offdiag k hk x h) (sq_pos_of_ne_zero hn)]
  have mono (x : T) : Monotone (fun k => variation v k x) :=
    monotone_nat_of_le_succ fun k => by
      change variation v k x ≤ variation v k x + _
      exact le_add_of_nonneg_right (w_range _ _).1
  have vzero (k) (hk : k ≤ N) : variation v k start = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hp := mul_pos (initial k (by omega)) (initial (k+1) hk)
      simp [variation,weight,ih (by omega),hp.ne',hp.not_gt]
  have lb (i : ℕ) (hi : i ≤ m) : 2*(i : ℤ) ≤ variation v (offset+2*i) finish := by
    induction i with
    | zero => simpa [variation] using mono finish (show 0 ≤ offset from Nat.zero_le _)
    | succ i ih =>
      let k := offset+2*i
      have hk : k+2 ≤ N := by dsimp [k]; omega
      obtain ⟨ha,hb⟩ := blocks i (by omega)
      have h₁ := w_lower ha hb (rec k hk finish) (adj k (by omega) finish)
      have h₂ := ih (by omega)
      change 2*((i+1 : ℕ) : ℤ) ≤ variation v (k+2) finish
      simp only [variation]
      change 2*(i : ℤ) ≤ variation v k finish at h₂
      change 2 ≤ weight (v k finish) (v (k+1) finish) +
        weight (v (k+1) finish) (v (k+1+1) finish) at h₁
      omega
  let V := variation v N
  have endval : 2*(m : ℤ) ≤ V finish := (lb m le_rfl).trans (mono finish size)
  have jump (x : T) : ∀ᶠ y in 𝓝 x, V x - 1 ≤ V y ∧ V y ≤ V x+1 := by
    have loc := local_variation v N cont first adj interior N le_rfl x
    by_cases hz : v N x = 0
    · exact (loc.2 hz).2
    · filter_upwards [(loc.1 hz).2] with y hy
      change V y = V x at hy
      omega
  have levels (i : Fin m) : ∃ x, V x = 2*(i.val : ℤ)+1 := by
    let q := 2*(i.val : ℤ)+1
    by_contra! hh
    let S := {x | V x < q}
    have cl : IsClopen S := by
      constructor
      · apply isOpen_compl_iff.mp
        apply isOpen_iff_mem_nhds.mpr
        intro x hx
        change ¬ V x < q at hx
        have hx' : V x ≠ q := hh x
        filter_upwards [jump x] with y hy
        change ¬ V y < q
        omega
      · apply isOpen_iff_mem_nhds.mpr
        intro x hx
        change V x < q at hx
        filter_upwards [jump x] with y hy
        have hy' : V y ≠ q := hh y
        change V y < q
        omega
    have hstart : start ∈ S := by
      change variation v N start < 2*(i.val : ℤ)+1
      rw [vzero N le_rfl]
      omega
    have he := cl.eq_univ ⟨start,hstart⟩
    have hfin : finish ∈ S := he ▸ Set.mem_univ _
    change V finish < 2*(i.val : ℤ)+1 at hfin
    have := i.isLt
    omega
  choose z hz using levels
  refine ⟨⟨z,fun i j eq => Fin.ext (by have := (hz i).symm.trans ((congrArg V eq).trans (hz j)); omega)⟩,?_⟩
  intro i
  by_contra h
  have hp := ((local_variation v N cont first adj interior N le_rfl (z i)).1 h).1
  change V (z i) % 2 = 0 at hp
  rw [hz] at hp
  omega

#print axioms terminal_zeros

end InvolutionPoles.Sturm
