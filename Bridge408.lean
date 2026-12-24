module

public import Target408

/-!
Verification of the first two questions in Erdős 408.
The analytic results are due to Plasma AI. The statements and the definition
of relative density used here are generated from the Formal Conjectures sources.
See README.md for the two pinned snapshots and the precise scope.
-/

@[expose] public section

open Filter
open scoped Topology

namespace FC408

theorem height_eq : f = Erdos408.f := rfl

/-- The manuscript starts its iteration count at zero. -/
noncomputable def paperHeight (n : ℕ) : ℕ :=
  sInf {k : ℕ | Nat.totient^[k] n = 1}

theorem paper_at_one : paperHeight 1 = 0 ∧ f 1 = 1 := by
  refine ⟨?_, f_one⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {k : ℕ | Nat.totient^[k] 1 = 1})
    (show (0 : ℕ) ∈ {k : ℕ | Nat.totient^[k] 1 = 1} from rfl))

theorem paper_elsewhere (n : ℕ) (hn : n ≠ 1) : paperHeight n = f n := by
  unfold paperHeight f
  congr 1
  ext k
  constructor
  · intro hk
    refine ⟨?_, hk⟩
    by_contra h
    obtain rfl : k = 0 := by omega
    exact hn hk
  · exact fun h => h.2

/-- Lean's totalized division makes the two normalized functions identical. -/
theorem paper_ratio :
    (fun n : ℕ => (paperHeight n : ℝ) / Real.log n) =
      fun n : ℕ => (f n : ℝ) / Real.log n := by
  funext n
  by_cases hn : n = 1
  · simp [hn]
  · rw [paper_elsewhere n hn]

/-- The factor of the ambient set disappears only for ordinary density. -/
theorem density_iff (S : Set ℕ) (d : ℝ) :
    S.HasDensity d ↔ Erdos408.HasDensity S d := by
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Erdos408.HasDensity]

/-- Count positive integers up to and including N. -/
def PositiveDensity (S : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ => ((S ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 d)

/-- Exchanging 0 and N changes a count by at most one, including when N = 0. -/
theorem endpoints (S : Set ℕ) (N : ℕ) :
    (S ∩ Set.Iio N).ncard ≤ (S ∩ Set.Icc 1 N).ncard + 1 ∧
    (S ∩ Set.Icc 1 N).ncard ≤ (S ∩ Set.Iio N).ncard + 1 := by
  constructor
  · refine le_trans (Set.ncard_le_ncard ?_
      (((Set.finite_Icc 1 N).inter_of_right S).insert 0)) (Set.ncard_insert_le _ _)
    rintro n ⟨hs, hn⟩
    change n < N at hn
    by_cases h : n = 0
    · exact Or.inl h
    · exact Or.inr ⟨hs, Nat.one_le_iff_ne_zero.mpr h, hn.le⟩
  · refine le_trans (Set.ncard_le_ncard ?_
      (((Set.finite_Iio N).inter_of_right S).insert N)) (Set.ncard_insert_le _ _)
    rintro n ⟨hs, _, hn⟩
    exact (eq_or_lt_of_le hn).imp_right fun h => ⟨hs, h⟩

theorem shift_limit (u v : ℕ → ℕ) (d : ℝ)
    (diff : ∀ N, u N ≤ v N + 1 ∧ v N ≤ u N + 1)
    (hu : Tendsto (fun N : ℕ => (u N : ℝ) / N) atTop (𝓝 d)) :
    Tendsto (fun N : ℕ => (v N : ℝ) / N) atTop (𝓝 d) := by
  have h : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have lo := hu.sub h
  have hi := hu.add h
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun N => ?_) (fun N => ?_)
  · rw [sub_le_iff_le_add, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (diff N).1
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (diff N).2

theorem positive_iff (S : Set ℕ) (d : ℝ) : S.HasDensity d ↔ PositiveDensity S d := by
  have size (N : ℕ) : (Set.Iio N).ncard = N := by
    have e : Set.Iio N = (Finset.range N : Set ℕ) := by ext n; simp
    rw [e, Set.ncard_coe_finset, Finset.card_range]
  rw [density_iff]
  simp only [Erdos408.HasDensity, PositiveDensity, size]
  exact ⟨shift_limit _ _ d (endpoints S), shift_limit _ _ d (fun N => (endpoints S N).symm)⟩

theorem transfer_i (h : Erdos408.PartI) :
    ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      ∀ c : ℝ, ContinuousAt F c →
        {n : ℕ | (f n : ℝ) / Real.log n ≤ c}.HasDensity (F c) := by
  simp only [height_eq, density_iff]
  exact h

theorem transfer_ii (h : Erdos408.PartII) :
    ∃ α : ℝ, ∀ ε > (0 : ℝ),
      {n : ℕ | |(f n : ℝ) / Real.log n - α| < ε}.HasDensity 1 := by
  simp only [height_eq, density_iff]
  exact h

theorem positive_i (h : Erdos408.PartI) :
    ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      ∀ c : ℝ, ContinuousAt F c →
        PositiveDensity {n : ℕ | (f n : ℝ) / Real.log n ≤ c} (F c) := by
  simpa only [positive_iff] using transfer_i h

theorem positive_ii (h : Erdos408.PartII) :
    ∃ α : ℝ, ∀ ε > (0 : ℝ),
      PositiveDensity {n : ℕ | |(f n : ℝ) / Real.log n - α| < ε} 1 := by
  simpa only [positive_iff] using transfer_ii h

/-- Pillai's bounds, from the additive companion in Plasma AI's proof. -/
theorem pillai (n : ℕ) (hn : 2 ≤ n) :
    ⌊(Real.log n - Real.log 2) / Real.log 3⌋₊ + 1 ≤ f n ∧
      f n ≤ ⌊Real.log n / Real.log 2⌋₊ + 1 := by
  have hn0 : n ≠ 0 := by omega
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiff := sub_nonneg.mpr (Real.log_le_log (by norm_num) hn2)
  have hlo : ⌊(Real.log n - Real.log 2) / Real.log 3⌋₊ < Erdos408.F n := by
    have strict := lt_of_le_of_lt (Nat.floor_le (div_nonneg hdiff h3.le))
      (div_lt_div_of_pos_right (sub_lt_self (Real.log n) h2) h3)
    exact_mod_cast lt_of_lt_of_le strict (Erdos408.log_div_log_three_le_F hn0)
  have hhi := Nat.le_floor (Erdos408.F_le_log_div_log_two hn0)
  rw [height_eq]
  rcases Nat.even_or_odd n with he | ho
  · rw [Erdos408.f_eq_F_of_even hn he]
    omega
  · rw [Erdos408.f_eq_F_add_one_of_odd hn ho]
    omega

/-- A limit restricted to a set of density one cannot be vacuous. -/
theorem density_one_neBot (S : Set ℕ) (h : PositiveDensity S 1) :
    NeBot (atTop ⊓ principal S) := by
  rw [← frequently_mem_iff_neBot, Nat.frequently_atTop_iff_infinite]
  intro hs
  have hb : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto h
    (tendsto_const_div_atTop_nhds_zero_nat (S.ncard : ℝ))
    (Eventually.of_forall fun N => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_inter_le_ncard_left S (Set.Icc 1 N) hs))
      (Nat.cast_nonneg _))
  exact (not_le_of_gt one_pos) hb

/-- The good set from the quantitative theorem. It does not depend on ε. -/
def Good (α : ℝ) : Set ℕ :=
  {n | ¬ Real.log n / Real.log (Real.log n) < |(f n : ℝ) - α * Real.log n|}

/-- The exceptional count is little-o of N. The denominator here is N itself. -/
theorem good_density (α C : ℝ)
    (bound : ∀ᶠ x : ℝ in atTop,
      (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
        Real.log n / Real.log (Real.log n) < |(f n : ℝ) - α * Real.log n|).card : ℝ) ≤
          C * (x / Real.log (Real.log x) ^ 3 + √x)) :
    PositiveDensity (Good α) 1 := by
  let bad (n : ℕ) := Real.log n / Real.log (Real.log n) < |(f n : ℝ) - α * Real.log n|
  let count (N : ℕ) := ((Finset.Icc 1 N).filter bad).card
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun x : ℝ => C * ((Real.log (Real.log x) ^ 3)⁻¹ + (√x)⁻¹))
      atTop (𝓝 0) := by
    have hl := tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hll)
    have hs := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    simpa only [Function.comp_def, add_zero, mul_zero] using (hl.add hs).const_mul C
  have hsmall : Tendsto (fun N : ℕ => (count N : ℝ) / N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlim.comp tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually bound, eventually_gt_atTop 0]
      with N hN hpos
    have hn : (0 : ℝ) < N := by exact_mod_cast hpos
    rw [Nat.floor_natCast] at hN
    change (count N : ℝ) ≤ _ at hN
    refine le_trans (div_le_div_of_nonneg_right hN hn.le) ?_
    rw [Function.comp_apply, mul_div_assoc, add_div, Real.sqrt_div_self,
        div_right_comm (N : ℝ), div_self hn.ne', one_div]
  have hrest := (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
  rw [sub_zero] at hrest
  refine hrest.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hpos
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  have total : count N + (Good α ∩ Set.Icc 1 N).ncard = N := by
    have e : Good α ∩ Set.Icc 1 N =
        ((Finset.Icc 1 N).filter (fun n => ¬ bad n) : Set ℕ) := by
      ext n
      simp only [Good, bad, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, and_comm]
    rw [e, Set.ncard_coe_finset]
    change ((Finset.Icc 1 N).filter bad).card + _ = N
    rw [Finset.card_filter_add_card_filter_not, Nat.card_Icc, Nat.add_sub_cancel]
  rw [eq_comm, eq_sub_iff_add_eq, add_comm, ← add_div, div_eq_one_iff_eq hn.ne']
  exact_mod_cast total

/-- Ordinary convergence along one fixed set. -/
theorem good_limit (α : ℝ) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n)
      (atTop ⊓ principal (Good α)) (𝓝 α) := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hl)
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hll.mono_left inf_le_left) (Eventually.of_forall fun _ => dist_nonneg) ?_
  rw [eventually_inf_principal]
  filter_upwards [hl.eventually_gt_atTop 0] with n hn
  intro hgood
  change 0 < Real.log n at hn
  change dist ((f n : ℝ) / Real.log n) α ≤ (Real.log (Real.log n))⁻¹
  rw [Real.dist_eq, div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn,
    mul_comm, mul_comm (Real.log (Real.log n))⁻¹, ← div_eq_mul_inv]
  exact le_of_not_gt hgood

/-- Plasma AI's rate yields one fixed set of density one supporting a genuine limit. -/
theorem from_rate (h : Erdos408.Rate) :
    ∃ α : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧
      (Good α).HasDensity 1 ∧ PositiveDensity (Good α) 1 ∧
      NeBot (atTop ⊓ principal (Good α)) ∧
      Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n)
        (atTop ⊓ principal (Good α)) (𝓝 α) := by
  obtain ⟨α, lo, hi, C, hC⟩ := h
  have hd := good_density α C (by
    rw [height_eq]
    exact hC.mono fun _ hx => hx.2)
  exact ⟨α, lo, hi, (positive_iff _ _).mpr hd, hd, density_one_neBot _ hd, good_limit _⟩

/-- Reading "constant" as exact equality would give a different question. -/
def Level (α : ℝ) : Set ℕ := {n : ℕ | (f n : ℝ) / Real.log n = α}

/-- At any fixed level, f is injective on the integers n ≥ 2. -/
theorem level_injective (α : ℝ) : Set.InjOn f (Level α ∩ Set.Ici 2) := by
  rintro n ⟨hn, hn2⟩ m ⟨hm, hm2⟩ he
  change 2 ≤ n at hn2
  change 2 ≤ m at hm2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm2
  have cn := (div_eq_iff (Real.log_pos hn1).ne').mp hn
  have cm := (div_eq_iff (Real.log_pos hm1).ne').mp hm
  have ha : α ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at cn
    have hc : f n = 0 := by exact_mod_cast cn
    have hp := (pillai n hn2).1
    omega
  rw [he, cm] at cn
  have eq := mul_left_cancel₀ ha cn.symm
  exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (zero_lt_one.trans hn1))
    (Set.mem_Ioi.mpr (zero_lt_one.trans hm1)) eq

/-- Pillai's upper bound gives a logarithmic bound for each exact level set. -/
theorem level_count (α : ℝ) (N : ℕ) :
    (Level α ∩ Set.Icc 1 N).ncard ≤ ⌊Real.log N / Real.log 2⌋₊ + 2 := by
  let T := Level α ∩ Set.Icc 2 N
  let K := ⌊Real.log N / Real.log 2⌋₊ + 1
  have hsub : Level α ∩ Set.Icc 1 N ⊆ insert 1 T := by
    rintro n ⟨hn, hlo, hhi⟩
    exact (eq_or_lt_of_le hlo).imp (fun he => he.symm) fun ht => ⟨hn, ht, hhi⟩
  have hT : T.ncard ≤ K := by
    have hK : ((Finset.Icc 1 K : Finset ℕ) : Set ℕ).ncard = K := by
      rw [Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
    have ht : T ⊆ Level α ∩ Set.Ici 2 := by
      intro n hn
      exact ⟨hn.1, hn.2.1⟩
    refine le_trans (Set.ncard_le_ncard_of_injOn f ?_ ((level_injective α).mono ht)
      (Finset.finite_toSet (Finset.Icc 1 K))) hK.le
    rintro n ⟨_, hn, hN⟩
    obtain ⟨lo, hi⟩ := pillai n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog := Real.log_le_log hpos (Nat.cast_le.mpr hN)
    have hden : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact Finset.mem_Icc.mpr ⟨by omega, le_trans hi
      (Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right hlog hden.le)) 1)⟩
  have hfin : T.Finite := (Set.finite_Icc 2 N).inter_of_right _
  exact le_trans (Set.ncard_le_ncard hsub (hfin.insert 1))
    (le_trans (Set.ncard_insert_le _ _) (Nat.add_le_add_right hT 1))

theorem level_density (α : ℝ) : (Level α).HasDensity 0 := by
  rw [positive_iff]
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hu := ((hlog.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)).add
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [zero_div, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hden : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hfloor := Nat.floor_le (div_nonneg (Real.log_nonneg hlo) hden.le)
  rw [Function.comp_apply, div_right_comm (Real.log N), ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcount := (Nat.cast_le (α := ℝ)).mpr (level_count α N)
  push_cast at hcount
  exact hcount.trans (add_le_add_left hfloor _)

theorem no_exact_constant : ¬ ∃ α, (Level α).HasDensity 1 := by
  rintro ⟨α, h⟩
  exact one_ne_zero (tendsto_nhds_unique h (level_density α))

end FC408
