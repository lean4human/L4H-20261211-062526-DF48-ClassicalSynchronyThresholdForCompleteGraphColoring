import Mathlib
import Target


private lemma balanced_squares_le {n m : ℕ} (a : Fin m → ℕ)
    (hsum : ∑ c : Fin m, a c = n) :
    m * (n / m) ^ 2 + (2 * (n / m) + 1) * (n % m) ≤ ∑ c : Fin m, (a c) ^ 2 := by
  set q : ℕ := n / m
  set r : ℕ := n % m
  have hdiv : m * q + r = n := by
    have := Nat.div_add_mod n m
    omega
  have hterm : ∀ c : Fin m,
      (0 : ℤ) ≤ ((a c : ℤ) - (q : ℤ)) * ((a c : ℤ) - ((q : ℤ) + 1)) := by
    intro c
    by_cases h : a c ≤ q
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hsumZ : (0 : ℤ) ≤ ∑ c : Fin m, (((a c : ℤ) - (q : ℤ)) * ((a c : ℤ) - ((q : ℤ) + 1))) :=
    Finset.sum_nonneg fun c _ => hterm c
  have hexp :
      ∑ c : Fin m, (((a c : ℤ) - (q : ℤ)) * ((a c : ℤ) - ((q : ℤ) + 1))) =
        (∑ c : Fin m, ((a c : ℤ) ^ 2)) - (2 * (q : ℤ) + 1) * (n : ℤ) +
          (m : ℤ) * (q : ℤ) * ((q : ℤ) + 1) := by
    have h1 : ∀ c : Fin m,
        ((a c : ℤ) - (q : ℤ)) * ((a c : ℤ) - ((q : ℤ) + 1)) =
          (a c : ℤ) ^ 2 - (2 * (q : ℤ) + 1) * (a c : ℤ) + (q : ℤ) * ((q : ℤ) + 1) := by
      intro c; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumZ' : (∑ c : Fin m, (a c : ℤ)) = (n : ℤ) := by exact_mod_cast hsum
    rw [hsumZ']
    ring
  rw [hexp] at hsumZ
  have hdivZ : (m : ℤ) * (q : ℤ) + (r : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
  have hB : (m : ℤ) * (q : ℤ) ^ 2 + (2 * (q : ℤ) + 1) * (r : ℤ) ≤ ∑ c : Fin m, (a c : ℤ) ^ 2 := by
    nlinarith
  exact_mod_cast hB

private lemma balanced_color_sum_sq {n m : ℕ} (hm : 0 < m) :
    let f : Fin n → Fin m := fun x => ⟨x.val % m, Nat.mod_lt _ hm⟩
    ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => f x = c).card ^ 2 =
      m * (n / m) ^ 2 + (2 * (n / m) + 1) * (n % m) := by
  intro f
  set q : ℕ := n / m
  set r : ℕ := n % m
  have hr : r < m := Nat.mod_lt n hm
  have hdiv : m * q + r = n := by
    have := Nat.div_add_mod n m
    omega
  have hcard : ∀ c : Fin m,
      (Finset.univ.filter fun x : Fin n => f x = c).card =
        if c.val < r then q + 1 else q := by
    intro c
    have hbij :
        (Finset.univ.filter fun x : Fin n => f x = c).card =
          (Finset.range (if c.val < r then q + 1 else q)).card := by
      refine Finset.card_bij (fun x _ => x.val / m) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff] at hx
        rw [Finset.mem_range]
        have hxdiv : m * (x.val / m) + x.val % m = x.val := by
          have := Nat.div_add_mod x.val m; omega
        split_ifs with hc
        · by_contra hge
          have h1 : m * (q + 1) ≤ m * (x.val / m) := Nat.mul_le_mul_left m (by omega)
          have := x.isLt
          nlinarith
        · by_contra hge
          have h1 : m * q ≤ m * (x.val / m) := Nat.mul_le_mul_left m (by omega)
          have := x.isLt
          nlinarith
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff] at hx₁ hx₂
        have h1 := Nat.div_add_mod x₁.val m
        have h2 := Nat.div_add_mod x₂.val m
        ext
        rw [← h1, ← h2, heq, hx₁, hx₂]
      · intro t ht
        rw [Finset.mem_range] at ht
        have hlt : m * t + c.val < n := by
          split_ifs at ht with hc
          · have : m * t ≤ m * q := Nat.mul_le_mul_left m (by omega)
            omega
          · have : m * (t + 1) ≤ m * q := Nat.mul_le_mul_left m (by omega)
            have := c.isLt
            nlinarith
        refine ⟨⟨m * t + c.val, hlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
        · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt c.isLt, add_zero]
    rw [hbij, Finset.card_range]
  simp_rw [hcard]
  have hsplit :
      (∑ c : Fin m, (if c.val < r then q + 1 else q) ^ 2) =
        (∑ c ∈ (Finset.univ.filter fun c : Fin m => c.val < r), (q + 1) ^ 2) +
        (∑ c ∈ (Finset.univ.filter fun c : Fin m => ¬ c.val < r), q ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun c : Fin m => c.val < r)]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => by simp [(Finset.mem_filter.mp hc).2]
    · refine Finset.sum_congr rfl fun c hc => by simp [(Finset.mem_filter.mp hc).2]
  rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hcr : (Finset.univ.filter fun c : Fin m => c.val < r).card = r := by
    have hbij : (Finset.univ.filter fun c : Fin m => c.val < r).card = (Finset.range r).card := by
      refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc; exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
      · intro c₁ _ c₂ _ h; exact Fin.ext h
      · intro t ht
        rw [Finset.mem_range] at ht
        exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcnr : (Finset.univ.filter fun c : Fin m => ¬ c.val < r).card = m - r := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun c : Fin m => c.val < r)
    rw [Finset.card_univ, Fintype.card_fin, hcr] at htot
    omega
  rw [hcr, hcnr]
  have hsub : (m - r) * q ^ 2 + r * q ^ 2 = m * q ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  nlinarith

private lemma discrete_smoothing {n m : ℕ} (B : ℕ) (lam : ℝ)
    (hB_le : ∀ a : Fin m → ℕ, (∑ c : Fin m, a c = n) → B ≤ ∑ c : Fin m, (a c) ^ 2)
    (base : ℝ)
    (hBase_B : (B : ℝ) - (lam + 1) * (n : ℝ) ≥ base)
    (u : Fin m → ℕ) (c₁ c₂ : Fin m) (hc12 : c₁ ≠ c₂)
    (hU_le : ∑ c : Fin m, u c ≤ n)
    (hOther :
      ∑ c ∈ (Finset.univ.erase c₁).erase c₂,
        ((u c : ℝ) ^ 2 - (lam + 1) * (u c : ℝ)) ≥ base) :
    (u c₁ : ℝ) ^ 2 + (u c₂ : ℝ) ^ 2 +
      ((u c₁ : ℝ) + (u c₂ : ℝ)) * ((n : ℝ) - (∑ c : Fin m, (u c : ℝ)) - lam - 1) +
      ∑ c ∈ (Finset.univ.erase c₁).erase c₂,
        ((u c : ℝ) ^ 2 - (lam + 1) * (u c : ℝ)) ≥ base := by
  set S : Finset (Fin m) := (Finset.univ.erase c₁).erase c₂
  set U : ℕ := ∑ c ∈ S, u c
  have hsum_split : ∑ c : Fin m, u c = u c₁ + u c₂ + U := by
    have hc2_in : c₂ ∈ (Finset.univ : Finset (Fin m)).erase c₁ :=
      Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ _⟩
    have h1 : ∑ c : Fin m, u c = u c₁ + ∑ c ∈ Finset.univ.erase c₁, u c :=
      (Finset.add_sum_erase Finset.univ u (Finset.mem_univ c₁)).symm
    have h2 : ∑ c ∈ Finset.univ.erase c₁, u c = u c₂ + ∑ c ∈ S, u c :=
      (Finset.add_sum_erase (Finset.univ.erase c₁) u hc2_in).symm
    omega
  have hmain :
      ∀ (t x y : ℕ), x + y + U + t = n →
        (x : ℝ) ^ 2 + (y : ℝ) ^ 2 +
          ((x : ℝ) + (y : ℝ)) * ((t : ℝ) - lam - 1) +
          ∑ c ∈ S, ((u c : ℝ) ^ 2 - (lam + 1) * (u c : ℝ)) ≥ base := by
    intro t
    induction t with
    | zero =>
      intro x y hxy
      let a : Fin m → ℕ := fun c => if c = c₁ then x else if c = c₂ then y else u c
      have hc2_in : c₂ ∈ (Finset.univ : Finset (Fin m)).erase c₁ :=
        Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ _⟩
      have ha1 : a c₁ = x := by simp [a]
      have ha2 : a c₂ = y := by simp [a, hc12.symm]
      have ha_sum : ∑ c : Fin m, a c = n := by
        have h1 : ∑ c : Fin m, a c = a c₁ + ∑ c ∈ Finset.univ.erase c₁, a c :=
          (Finset.add_sum_erase Finset.univ a (Finset.mem_univ c₁)).symm
        have h2 : ∑ c ∈ Finset.univ.erase c₁, a c = a c₂ + ∑ c ∈ S, a c :=
          (Finset.add_sum_erase (Finset.univ.erase c₁) a hc2_in).symm
        have haS : ∑ c ∈ S, a c = U := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc2 : c ≠ c₂ := (Finset.mem_erase.mp hc).1
          have hc1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [a, hc1, hc2]
        rw [h1, h2, ha1, ha2, haS]; omega
      have ha_sq : ∑ c : Fin m, (a c) ^ 2 = x ^ 2 + y ^ 2 + ∑ c ∈ S, (u c) ^ 2 := by
        have h1 : ∑ c : Fin m, (a c) ^ 2 = (a c₁) ^ 2 + ∑ c ∈ Finset.univ.erase c₁, (a c) ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun c => (a c) ^ 2) (Finset.mem_univ c₁)).symm
        have h2 : ∑ c ∈ Finset.univ.erase c₁, (a c) ^ 2 = (a c₂) ^ 2 + ∑ c ∈ S, (a c) ^ 2 :=
          (Finset.add_sum_erase (Finset.univ.erase c₁) (fun c => (a c) ^ 2) hc2_in).symm
        have haS : ∑ c ∈ S, (a c) ^ 2 = ∑ c ∈ S, (u c) ^ 2 := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc2 : c ≠ c₂ := (Finset.mem_erase.mp hc).1
          have hc1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [a, hc1, hc2]
        rw [h1, h2, ha1, ha2, haS]; ring
      have hB_bound : (B : ℝ) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + ∑ c ∈ S, (u c : ℝ) ^ 2 := by
        have := hB_le a ha_sum
        rw [ha_sq] at this
        exact_mod_cast this
      have hxyR : (x : ℝ) + (y : ℝ) + (∑ c ∈ S, (u c : ℝ)) = (n : ℝ) := by
        have : x + y + U = n := by omega
        have hUR : (U : ℝ) = ∑ c ∈ S, (u c : ℝ) := by simp [U]
        rw [← hUR]
        exact_mod_cast this
      have hS_split :
          ∑ c ∈ S, ((u c : ℝ) ^ 2 - (lam + 1) * (u c : ℝ)) =
            (∑ c ∈ S, (u c : ℝ) ^ 2) - (lam + 1) * (∑ c ∈ S, (u c : ℝ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hS_split]
      have hrew : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + ((x : ℝ) + (y : ℝ)) * (((0 : ℕ) : ℝ) - lam - 1) +
          ((∑ c ∈ S, (u c : ℝ) ^ 2) - (lam + 1) * (∑ c ∈ S, (u c : ℝ))) =
          ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + ∑ c ∈ S, (u c : ℝ) ^ 2) -
            (lam + 1) * ((x : ℝ) + (y : ℝ) + ∑ c ∈ S, (u c : ℝ)) := by push_cast; ring
      rw [hrew, hxyR]
      linarith
    | succ t ih =>
      intro x y hxy
      by_cases htl : lam + 1 ≤ ((t + 1 : ℕ) : ℝ)
      · have h1 : 0 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + ((x : ℝ) + (y : ℝ)) * (((t + 1 : ℕ) : ℝ) - lam - 1) := by
          have hxy0 : 0 ≤ (x : ℝ) + (y : ℝ) := by positivity
          have hd0 : 0 ≤ ((t + 1 : ℕ) : ℝ) - lam - 1 := by linarith
          nlinarith
        linarith
      · push Not at htl
        push_cast at htl
        by_cases hle : x ≤ y
        · have hstep := ih (x + 1) y (by omega)
          have hleR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hle
          have hdiff :
              (((x + 1 : ℕ) : ℝ) ^ 2 + (y : ℝ) ^ 2 + (((x + 1 : ℕ) : ℝ) + (y : ℝ)) * ((t : ℝ) - lam - 1)) ≤
              ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + ((x : ℝ) + (y : ℝ)) * (((t + 1 : ℕ) : ℝ) - lam - 1)) := by
            push_cast
            nlinarith
          linarith
        · have hstep := ih x (y + 1) (by omega)
          have hleR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Nat.le_of_not_le hle)
          have hdiff :
              ((x : ℝ) ^ 2 + ((y + 1 : ℕ) : ℝ) ^ 2 + ((x : ℝ) + ((y + 1 : ℕ) : ℝ)) * ((t : ℝ) - lam - 1)) ≤
              ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + ((x : ℝ) + (y : ℝ)) * (((t + 1 : ℕ) : ℝ) - lam - 1)) := by
            push_cast
            nlinarith
          linarith
  have ht : u c₁ + u c₂ + U + (n - ∑ c : Fin m, u c) = n := by omega
  have hres := hmain (n - ∑ c : Fin m, u c) (u c₁) (u c₂) ht
  have htR : ((n - ∑ c : Fin m, u c : ℕ) : ℝ) = (n : ℝ) - ∑ c : Fin m, (u c : ℝ) := by
    rw [Nat.cast_sub hU_le, Nat.cast_sum]
  rw [htR] at hres
  exact hres

private lemma df48_k_props {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    let q := n / m
    let r := n % m
    let B := m * q ^ 2 + (2 * q + 1) * r
    let d := m - 2
    let a := 2 * n - d
    let disc := a ^ 2 - 4 * d * (B - n)
    let k := if d = 0 then 0 else (a - Nat.sqrt disc + 2 * d - 1) / (2 * d)
    let num := B - n - d * k * (k - 1)
    let den := (n - 1) * (n - d * k) + num
    n < B ∧ d * k < n ∧ 0 < num ∧ 0 < den ∧
      (0 < d → 1 ≤ k ∧
        2 * (k : ℝ) - 2 ≤ (num : ℝ) / ((n - d * k : ℕ) : ℝ) ∧
        (num : ℝ) / ((n - d * k : ℕ) : ℝ) ≤ 2 * (k : ℝ)) := by
  intro q r B d a disc k num den
  have hmPos : 0 < m := by omega
  have hdiv : m * q + r = n := by have := Nat.div_add_mod n m; omega
  have hr : r < m := Nat.mod_lt n hmPos
  have hqPos : 1 ≤ q := Nat.div_pos (by omega) hmPos
  have hB_sub : B = n + (m * q * (q - 1) + 2 * q * r) := by
    have hmq : m * q ^ 2 = m * q * (q - 1) + m * q := by
      cases q with
      | zero => omega
      | succ q' => simp only [Nat.add_sub_cancel]; ring
    have h2qr : (2 * q + 1) * r = 2 * q * r + r := by ring
    dsimp only [B]
    omega
  have hB_gt_n : n < B := by
    by_cases hq2 : 2 ≤ q
    · have : 1 ≤ q - 1 := by omega
      have : 1 ≤ m * q * (q - 1) := by nlinarith
      omega
    · have hq1 : q = 1 := by omega
      have hr1 : 1 ≤ r := by
        rw [hq1, mul_one] at hdiv; omega
      have : 1 ≤ 2 * q * r := by nlinarith
      omega
  have hBnZ : ((B - n : ℕ) : ℤ) = (B : ℤ) - (n : ℤ) := by omega
  have haZ : (a : ℤ) = 2 * (n : ℤ) - (d : ℤ) := by
    have : d ≤ 2 * n := by omega
    omega
  have hdZ : (d : ℤ) = (m : ℤ) - 2 := by omega
  have hnZ : (n : ℤ) = (m : ℤ) * (q : ℤ) + (r : ℤ) := by exact_mod_cast hdiv.symm
  have hBZ : (B : ℤ) = (m : ℤ) * (q : ℤ) ^ 2 + (2 * (q : ℤ) + 1) * (r : ℤ) := by
    push_cast [B]; ring
  have hdisc_eq : (a : ℤ) ^ 2 - 4 * (d : ℤ) * ((B : ℤ) - (n : ℤ)) =
      8 * (m : ℤ) * (q : ℤ) ^ 2 + 16 * (q : ℤ) * (r : ℤ) + (2 * (r : ℤ) - (m : ℤ) + 2) ^ 2 := by
    rw [haZ, hdZ, hBZ, hnZ]; ring
  have hdisc_pos : 4 * d * (B - n) < a ^ 2 := by
    have h1 : (0 : ℤ) < 8 * (m : ℤ) * (q : ℤ) ^ 2 + 16 * (q : ℤ) * (r : ℤ) + (2 * (r : ℤ) - (m : ℤ) + 2) ^ 2 := by
      nlinarith
    have h2 : (4 * d * (B - n) : ℕ) < a ^ 2 := by
      zify [hB_gt_n.le]
      linarith
    exact h2
  have hdiscZ : (disc : ℤ) = (a : ℤ) ^ 2 - 4 * (d : ℤ) * ((B : ℤ) - (n : ℤ)) := by
    dsimp only [disc]
    zify [hdisc_pos.le, hB_gt_n.le]
  generalize hs_def : Nat.sqrt disc = s
  have hs_sq : (s : ℤ) ^ 2 ≤ (disc : ℤ) := by
    have h := hs_def ▸ Nat.sqrt_le disc
    have h2 : (s : ℤ) * (s : ℤ) ≤ (disc : ℤ) := by exact_mod_cast h
    nlinarith
  have hs_lt : (disc : ℤ) < ((s : ℤ) + 1) ^ 2 := by
    have h := hs_def ▸ Nat.lt_succ_sqrt disc
    have h2 : (disc : ℤ) < ((s + 1 : ℕ) : ℤ) * ((s + 1 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h2; nlinarith
  by_cases hd0 : d = 0
  · have hk0 : k = 0 := by simp [k, hd0]
    have hnum_eq : num = B - n := by simp [num, hd0]
    refine ⟨hB_gt_n, by simp [hd0]; omega, by omega, ?_, fun h => absurd h (by omega)⟩
    have : 0 < (n - 1) * (n - d * k) := Nat.mul_pos (by omega) (by simp [hd0]; omega)
    dsimp only [den]; omega
  · have hd_pos : 0 < d := by omega
    have hk_def : k = (a - s + 2 * d - 1) / (2 * d) := by simp [k, hd0, hs_def]
    have hfq : (a : ℤ) ^ 2 - 4 * (d : ℤ) * ((B : ℤ) - (n : ℤ)) =
        (2 * (d : ℤ) * (q : ℤ) - (a : ℤ)) ^ 2 + 8 * (d : ℤ) * (q : ℤ) * ((q : ℤ) + 1) := by
      rw [haZ, hdZ, hBZ, hnZ]; ring
    have h8 : (0 : ℤ) < 8 * (d : ℤ) * (q : ℤ) * ((q : ℤ) + 1) := by
      have hdZpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
      have hqZpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqPos
      positivity
    have hsq_lt : (2 * (d : ℤ) * (q : ℤ) - (a : ℤ)) ^ 2 < ((s : ℤ) + 1) ^ 2 := by linarith only [hfq, hdiscZ, hs_lt, h8]
    have habs_lt : |2 * (d : ℤ) * (q : ℤ) - (a : ℤ)| < (s : ℤ) + 1 :=
      abs_lt_of_sq_lt_sq hsq_lt (by positivity)
    have hq_in1 : (a : ℤ) - (s : ℤ) ≤ 2 * (d : ℤ) * (q : ℤ) := by
      have := (abs_lt.mp habs_lt).1; omega
    have hq_in2 : 2 * (d : ℤ) * (q : ℤ) ≤ (a : ℤ) + (s : ℤ) := by
      have := (abs_lt.mp habs_lt).2; omega
    have hs_lt_a : s < a := by
      have h1 : (disc : ℤ) < (a : ℤ) ^ 2 := by
        have hpos : (0 : ℤ) < 4 * (d : ℤ) * ((B : ℤ) - (n : ℤ)) := by
          have hdZpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
          have hBnpos : (0 : ℤ) < (B : ℤ) - (n : ℤ) := by omega
          nlinarith only [hdZpos, hBnpos]
        linarith only [hdiscZ, hpos]
      have h2 : (s : ℤ) ^ 2 < (a : ℤ) ^ 2 := by linarith only [hs_sq, h1]
      have h3 : (s : ℤ) < (a : ℤ) := by
        have hs0 : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg _
        have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg _
        nlinarith only [h2, hs0, ha0]
      exact_mod_cast h3
    have hk_le_q : k ≤ q := by
      rw [hk_def, Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hnat : a - s ≤ 2 * d * q := by
        have h1' : ((a - s : ℕ) : ℤ) = (a : ℤ) - (s : ℤ) := Nat.cast_sub hs_lt_a.le
        have h2' : ((a - s : ℕ) : ℤ) ≤ ((2 * d * q : ℕ) : ℤ) := by rw [h1']; push_cast; linarith
        exact_mod_cast h2'
      omega
    have hdk_lt_n : d * k < n := by
      have h1 : d * k ≤ d * q := Nat.mul_le_mul_left d hk_le_q
      have h2 : d * q < m * q := Nat.mul_lt_mul_of_pos_right (by omega) hqPos
      omega
    have hnum_pos : 0 < num := by
      have h1 : d * k * (k - 1) ≤ d * q * (q - 1) := by
        have hkk : k * (k - 1) ≤ q * (q - 1) := Nat.mul_le_mul hk_le_q (Nat.sub_le_sub_right hk_le_q 1)
        calc d * k * (k - 1) = d * (k * (k - 1)) := by ring
          _ ≤ d * (q * (q - 1)) := Nat.mul_le_mul_left d hkk
          _ = d * q * (q - 1) := by ring
      have hlt : d * q * (q - 1) < B - n := by
        by_cases hq2 : 2 ≤ q
        · have hqq : 0 < q * (q - 1) := Nat.mul_pos hqPos (by omega)
          have hdm : d * (q * (q - 1)) < m * (q * (q - 1)) := Nat.mul_lt_mul_of_pos_right (by omega) hqq
          have h1' : d * q * (q - 1) = d * (q * (q - 1)) := by ring
          have h2' : m * q * (q - 1) = m * (q * (q - 1)) := by ring
          omega
        · have hq1 : q = 1 := by omega
          have hr1 : 1 ≤ r := by rw [hq1, mul_one] at hdiv; omega
          have h0 : d * q * (q - 1) = 0 := by simp [hq1]
          omega
      dsimp only [num]; omega
    have hden_pos : 0 < den := by
      have : 0 < (n - 1) * (n - d * k) := Nat.mul_pos (by omega) (by omega)
      dsimp only [den]; omega
    have hk_ge1 : 1 ≤ k := by
      rw [hk_def]; exact Nat.div_pos (by omega) (by omega)
    refine ⟨hB_gt_n, hdk_lt_n, hnum_pos, hden_pos, fun _ => ⟨hk_ge1, ?_⟩⟩
    have hmod := Nat.div_add_mod (a - s + 2 * d - 1) (2 * d)
    have hmlt := Nat.mod_lt (a - s + 2 * d - 1) (show 0 < 2 * d by omega)
    have h1 : a - s ≤ 2 * d * k := by rw [hk_def]; omega
    have h2 : 2 * d * (k - 1) < a - s := by
      have hk1 : 2 * d * k = 2 * d * (k - 1) + 2 * d := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_ge1]
        rw [Nat.mul_add, mul_one]
      have h2dk : 2 * d * k ≤ a - s + 2 * d - 1 := by rw [hk_def]; omega
      omega
    have h2dk_le : 2 * (d : ℤ) * (k : ℤ) ≤ (a : ℤ) + (s : ℤ) := by
      have hk_le_qZ : (k : ℤ) ≤ (q : ℤ) := by exact_mod_cast hk_le_q
      have h2d0 : (0 : ℤ) ≤ 2 * (d : ℤ) := by positivity
      have hmul : 2 * (d : ℤ) * (k : ℤ) ≤ 2 * (d : ℤ) * (q : ℤ) := mul_le_mul_of_nonneg_left hk_le_qZ h2d0
      linarith only [hmul, hq_in2]
    have h1Z : (a : ℤ) - (s : ℤ) ≤ 2 * (d : ℤ) * (k : ℤ) := by
      have h1' : ((a - s : ℕ) : ℤ) ≤ ((2 * d * k : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Nat.cast_sub hs_lt_a.le] at h1'
      push_cast at h1'; linarith
    have h2Z : (s : ℤ) + 1 ≤ (a : ℤ) - 2 * (d : ℤ) * ((k : ℤ) - 1) := by
      have h2' : ((2 * d * (k - 1) : ℕ) : ℤ) < ((a - s : ℕ) : ℤ) := by exact_mod_cast h2
      rw [Nat.cast_sub hs_lt_a.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk_ge1] at h2'
      push_cast at h2'; linarith
    have hquad_le : (d : ℤ) * (k : ℤ) ^ 2 - (a : ℤ) * (k : ℤ) + ((B : ℤ) - (n : ℤ)) ≤ 0 := by
      have hsq : (2 * (d : ℤ) * (k : ℤ) - (a : ℤ)) ^ 2 ≤ (s : ℤ) ^ 2 := by nlinarith only [h1Z, h2dk_le]
      have hdZpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
      nlinarith only [hsq, hs_sq, hdiscZ, hdZpos]
    have hquad_ge : 0 ≤ (d : ℤ) * ((k : ℤ) - 1) ^ 2 - (a : ℤ) * ((k : ℤ) - 1) + ((B : ℤ) - (n : ℤ)) := by
      have hs0 : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg _
      have hsq : ((s : ℤ) + 1) ^ 2 ≤ ((a : ℤ) - 2 * (d : ℤ) * ((k : ℤ) - 1)) ^ 2 := by nlinarith only [h2Z, hs0]
      have hdZpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
      nlinarith only [hsq, hs_lt, hdiscZ, hdZpos]
    have hndk_pos : (0 : ℝ) < ((n - d * k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - d * k by omega)
    have hnumR : (num : ℝ) = (B : ℝ) - (n : ℝ) - (d : ℝ) * (k : ℝ) * ((k : ℝ) - 1) := by
      have hsub1 : d * k * (k - 1) ≤ B - n := by dsimp only [num] at hnum_pos; omega
      dsimp only [num]
      rw [Nat.cast_sub hsub1, Nat.cast_sub hB_gt_n.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk_ge1]
      push_cast; ring
    have hndkR : ((n - d * k : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) * (k : ℝ) := by
      rw [Nat.cast_sub hdk_lt_n.le, Nat.cast_mul]
    have haR : (a : ℝ) = 2 * (n : ℝ) - (d : ℝ) := by exact_mod_cast haZ
    constructor
    · rw [le_div_iff₀ hndk_pos, hnumR, hndkR]
      have hgeR : (0 : ℝ) ≤ (d : ℝ) * ((k : ℝ) - 1) ^ 2 - (a : ℝ) * ((k : ℝ) - 1) + ((B : ℝ) - (n : ℝ)) := by
        exact_mod_cast hquad_ge
      rw [haR] at hgeR; nlinarith only [hgeR]
    · rw [div_le_iff₀ hndk_pos, hnumR, hndkR]
      have hleR : (d : ℝ) * (k : ℝ) ^ 2 - (a : ℝ) * (k : ℝ) + ((B : ℝ) - (n : ℝ)) ≤ 0 := by
        exact_mod_cast hquad_le
      rw [haR] at hleR; nlinarith only [hleR]

private lemma df48_mp {n m B d k num den : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hB_def : B = m * (n / m) ^ 2 + (2 * (n / m) + 1) * (n % m))
    (hd_def : d = m - 2)
    (hnum_def : num = B - n - d * k * (k - 1))
    (hden_def : den = (n - 1) * (n - d * k) + num)
    (hB_gt_n : n < B) (hdk_lt_n : d * k < n) (hnum_pos : 0 < num) (hden_pos : 0 < den)
    (hlam_bounds : 0 < d → 1 ≤ k ∧
      2 * (k : ℝ) - 2 ≤ (num : ℝ) / ((n - d * k : ℕ) : ℝ) ∧
      (num : ℝ) / ((n - d * k : ℕ) : ℝ) ≤ 2 * (k : ℝ))
    (hk0_of_d0 : d = 0 → k = 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let Tables := (Fin n → Fin m) × (Fin n → Fin m)
    let detWin (σ : Tables) : ℝ :=
      ∑ xy : Fin n × Fin n,
        if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
          if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
        else 0
    let mixedWin (ρ : Convexity.StdSimplex ℝ Tables) : ℝ :=
      ∑ σ : Tables, ρ.weights σ * detWin σ
    (∃ ρ : Convexity.StdSimplex ℝ Tables,
      (∀ σ : Tables, 0 < ρ.weights σ → ∀ x : Fin n, σ.1 x = σ.2 x) ∧
      ∀ τ : Convexity.StdSimplex ℝ Tables, mixedWin τ ≤ mixedWin ρ) →
    (num : ℝ) / (den : ℝ) ≤ p := by
  have hmPos : 0 < m := by omega
  dsimp only
  set Tables := (Fin n → Fin m) × (Fin n → Fin m)
  let detWin : Tables → ℝ := fun σ =>
    ∑ xy : Fin n × Fin n,
      if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
        if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
      else 0
  let mixedWin : Convexity.StdSimplex ℝ Tables → ℝ := fun ρ =>
    ∑ σ : Tables, ρ.weights σ * detWin σ
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnm1PosR : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hnn1PosR : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hnPosR hnm1PosR
  have hdetWin_eq : ∀ σ : Tables,
      let eqN : ℕ := (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card
      let colN : ℕ := (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card
      detWin σ = p * (eqN : ℝ) / (n : ℝ) +
        (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - (colN : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro σ eqN colN
    dsimp only [detWin]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun xy : Fin n × Fin n => xy.1 = xy.2)]
    have hdiag :
        (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 = xy.2),
          if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
            if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
          else 0) = p * (eqN : ℝ) / (n : ℝ) := by
      have h1 :
          (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 = xy.2),
            if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
              if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
            else 0) =
          (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 = xy.2 ∧ σ.1 xy.1 = σ.2 xy.2),
            (p / (n : ℝ))) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ ?_
        · ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · intro xy hxy
          have h := (Finset.mem_filter.mp hxy).2
          simp [h.1]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card = eqN := by
        refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · intro xy hxy
          have h := (Finset.mem_filter.mp hxy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 ▸ h.2⟩
        · intro xy₁ h₁ xy₂ h₂ heq
          have h1' := (Finset.mem_filter.mp h₁).2.1
          have h2' := (Finset.mem_filter.mp h₂).2.1
          exact Prod.ext heq (h1'.symm.trans (heq.trans h2'))
        · intro x hx
          exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      rw [hcard]; ring
    have hoff :
        (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => ¬ xy.1 = xy.2),
          if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
            if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
          else 0) =
        (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - (colN : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have h1 :
          (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => ¬ xy.1 = xy.2),
            if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
              if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
            else 0) =
          (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2),
            ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1)))) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ ?_
        · ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · intro xy hxy
          have h := (Finset.mem_filter.mp hxy).2
          simp [h.1]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      have htot_off : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2).card = n * (n - 1) := by
        have hdiag_card : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2).card = n := by
          have hbij : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2).card = (Finset.univ : Finset (Fin n)).card := by
            refine Finset.card_bij (fun xy _ => xy.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro xy₁ h₁ xy₂ h₂ heq
              exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.symm.trans (heq.trans (Finset.mem_filter.mp h₂).2))
            · intro x _; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun xy : Fin n × Fin n => xy.1 = xy.2)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag_card] at hsum
        have hnn : n * n = n + n * (n - 1) := by
          cases n with | zero => omega | succ n' => simp only [Nat.add_sub_cancel]; ring
        have hneg : (Finset.univ.filter fun xy : Fin n × Fin n => ¬ xy.1 = xy.2) =
            (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2) := rfl
        rw [hneg] at hsum
        omega
      have hsplit_off :
          (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2).card + colN = n * (n - 1) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2)
          (p := fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2)
        rw [htot_off] at h
        have hc1 : ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2).filter
            fun xy => σ.1 xy.1 = σ.2 xy.2) =
            Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2 := by
          ext xy; simp
        have hc2 : ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2).filter
            fun xy => ¬ σ.1 xy.1 = σ.2 xy.2) =
            Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2 := by
          ext xy; simp
        rw [hc1, hc2] at h
        omega
      have hcast : ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2).card : ℝ) =
          ((n * (n - 1) : ℕ) : ℝ) - (colN : ℝ) := by
        have : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2).card = n * (n - 1) - colN := by omega
        rw [this, Nat.cast_sub (by omega)]
      rw [hcast]; ring
    rw [hdiag, hoff]
  have hcol_eq : ∀ σ : Tables,
      (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card +
        (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card =
      ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => σ.1 x = c).card *
        (Finset.univ.filter fun y : Fin n => σ.2 y = c).card := by
    intro σ
    have h1 :
        (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card +
        (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card =
        (Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2)
        (p := fun xy : Fin n × Fin n => xy.1 = xy.2)
      have hc1 : ((Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).filter
          fun xy => xy.1 = xy.2).card = (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card := by
        refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · intro xy hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
          exact hxy.2 ▸ hxy.1
        · intro xy₁ h₁ xy₂ h₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext heq (h₁.2.symm.trans (heq.trans h₂.2))
        · intro x hx
          exact ⟨(x, x), by simp [(Finset.mem_filter.mp hx).2], rfl⟩
      have hc2 : ((Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).filter
          fun xy => ¬ xy.1 = xy.2) =
          Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2 := by
        ext xy; simp [and_comm]
      rw [hc1, hc2] at h
      omega
    rw [h1]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2)
      (t := (Finset.univ : Finset (Fin m)))
      (f := fun xy : Fin n × Fin n => σ.1 xy.1)
      (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hprod :
        ((Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).filter
          fun xy => σ.1 xy.1 = c) =
        (Finset.univ.filter fun x : Fin n => σ.1 x = c) ×ˢ
          (Finset.univ.filter fun y : Fin n => σ.2 y = c) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨hxy, hx⟩; exact ⟨hx, hxy.symm.trans hx⟩
      · rintro ⟨hx, hy⟩; exact ⟨hx.trans hy.symm, hx⟩
    rw [hprod, Finset.card_product]
  let syncMax : ℝ := p + (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((B - n : ℕ) : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))
  have hsync_le : ∀ σ : Tables, (∀ x : Fin n, σ.1 x = σ.2 x) → detWin σ ≤ syncMax := by
    intro σ hsync
    rw [hdetWin_eq σ]
    have heq : (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card = n := by
      have : (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x) = Finset.univ := by
        ext x; simp [hsync x]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hsum_a : ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => σ.1 x = c).card = n := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin m))) (f := σ.1) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h.symm
    have hcol_ge : B - n ≤ (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card := by
      have hc := hcol_eq σ
      rw [heq] at hc
      have hsq : ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => σ.1 x = c).card *
          (Finset.univ.filter fun y : Fin n => σ.2 y = c).card =
          ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => σ.1 x = c).card ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have : (Finset.univ.filter fun y : Fin n => σ.2 y = c) =
            (Finset.univ.filter fun x : Fin n => σ.1 x = c) := by
          ext x; simp [hsync x]
        rw [this, sq]
      rw [hsq] at hc
      have hBle := balanced_squares_le (fun c => (Finset.univ.filter fun x : Fin n => σ.1 x = c).card) hsum_a
      rw [← hB_def] at hBle
      omega
    rw [heq, mul_div_cancel_right₀ p (ne_of_gt hnPosR)]
    have hcolR : ((B - n : ℕ) : ℝ) ≤ ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card : ℝ) := by
      exact_mod_cast hcol_ge
    have h1p : 0 ≤ 1 - p := by linarith
    have hsub : (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card : ℝ)) ≤
        (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((B - n : ℕ) : ℝ)) := by
      nlinarith
    have hdiv_le := div_le_div_of_nonneg_right hsub (le_of_lt hnn1PosR)
    linarith
  have hsync_exists : ∃ σ₀ : Tables, (∀ x : Fin n, σ₀.1 x = σ₀.2 x) ∧ detWin σ₀ = syncMax := by
    let f₀ : Fin n → Fin m := fun x => ⟨x.val % m, Nat.mod_lt _ hmPos⟩
    refine ⟨(f₀, f₀), fun _ => rfl, ?_⟩
    rw [hdetWin_eq (f₀, f₀)]
    have heq : (Finset.univ.filter fun x : Fin n => f₀ x = f₀ x).card = n := by
      simp [Fintype.card_fin]
    have hcol : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ f₀ xy.1 = f₀ xy.2).card = B - n := by
      have hc := hcol_eq (f₀, f₀)
      rw [heq] at hc
      have hsq : ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => f₀ x = c).card *
          (Finset.univ.filter fun y : Fin n => f₀ y = c).card =
          ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => f₀ x = c).card ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => by rw [sq]
      rw [hsq, balanced_color_sum_sq hmPos, ← hB_def] at hc
      exact Nat.eq_sub_of_add_eq hc
    rw [heq, hcol, mul_div_cancel_right₀ p (ne_of_gt hnPosR)]
  rintro ⟨ρ, hsupp, hopt⟩
  have hρ_le : mixedWin ρ ≤ syncMax := by
    dsimp only [mixedWin]
    have h1 : ∑ σ : Tables, ρ.weights σ * detWin σ ≤ ∑ σ : Tables, ρ.weights σ * syncMax := by
      refine Finset.sum_le_sum fun σ _ => ?_
      by_cases hpos : 0 < ρ.weights σ
      · exact mul_le_mul_of_nonneg_left (hsync_le σ (hsupp σ hpos)) (le_of_lt hpos)
      · have h0 : ρ.weights σ = 0 := le_antisymm (not_lt.mp hpos) (ρ.nonneg σ)
        simp [h0]
    rw [← Finset.sum_mul] at h1
    have htot : ∑ σ : Tables, ρ.weights σ = 1 := by
      have := ρ.total
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      exact this
    rw [htot, one_mul] at h1
    exact h1
  let fStar : Fin n → Fin m := fun x =>
    if h : x.val < d * k then ⟨2 + x.val / k, by
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hk0 => by simp [hk0] at h)
      have hlt : x.val / k < d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega⟩
    else ⟨0, hmPos⟩
  let gStar : Fin n → Fin m := fun x =>
    if h : x.val < d * k then ⟨2 + x.val / k, by
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hk0 => by simp [hk0] at h)
      have hlt : x.val / k < d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega⟩
    else ⟨1, by omega⟩
  let σStar : Tables := (fStar, gStar)
  let τ : Convexity.StdSimplex ℝ Tables :=
    ⟨Finsupp.single σStar 1, Finsupp.single_nonneg.mpr (by norm_num), by simp⟩
  have hτ_val : mixedWin τ = detWin σStar := by
    dsimp only [mixedWin, τ]
    rw [Finset.sum_eq_single σStar]
    · simp
    · intro σ _ hne; simp [Finsupp.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ σStar) h
  have hstar_le : detWin σStar ≤ syncMax := hτ_val ▸ (hopt τ).trans hρ_le
  have heq_star : (Finset.univ.filter fun x : Fin n => fStar x = gStar x).card = d * k := by
    have hfilt : (Finset.univ.filter fun x : Fin n => fStar x = gStar x) =
        Finset.univ.filter fun x : Fin n => x.val < d * k := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fStar, gStar]
      split_ifs with h <;> simp [Fin.ext_iff, h]
    rw [hfilt]
    have hbij : (Finset.univ.filter fun x : Fin n => x.val < d * k).card = (Finset.range (d * k)).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro t ht
        rw [Finset.mem_range] at ht
        exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcol_star : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ fStar xy.1 = gStar xy.2).card =
      d * k * (k - 1) := by
    have hc := hcol_eq σStar
    rw [heq_star] at hc
    have hsum_fg :
        ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => fStar x = c).card *
          (Finset.univ.filter fun y : Fin n => gStar y = c).card = d * k * k := by
      have hterm : ∀ c : Fin m,
          (Finset.univ.filter fun x : Fin n => fStar x = c).card *
            (Finset.univ.filter fun y : Fin n => gStar y = c).card =
          if 2 ≤ c.val then k * k else 0 := by
        intro c
        by_cases hc2 : 2 ≤ c.val
        · have hfc : (Finset.univ.filter fun x : Fin n => fStar x = c).card = k := by
            by_cases hk0 : k = 0
            · subst hk0
              have : (Finset.univ.filter fun x : Fin n => fStar x = c) = ∅ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, fStar]
                simp [Fin.ext_iff]; omega
              rw [this, Finset.card_empty]
            · have hkpos : 0 < k := by omega
              have hbij : (Finset.univ.filter fun x : Fin n => fStar x = c).card = (Finset.range k).card := by
                refine Finset.card_bij (fun x _ => x.val % k) ?_ ?_ ?_
                · intro x _; exact Finset.mem_range.mpr (Nat.mod_lt _ hkpos)
                · intro x₁ hx₁ x₂ hx₂ hmod
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fStar] at hx₁ hx₂
                  have h1lt : x₁.val < d * k := by
                    by_contra hge; simp [hge, Fin.ext_iff] at hx₁; omega
                  have h2lt : x₂.val < d * k := by
                    by_contra hge; simp [hge, Fin.ext_iff] at hx₂; omega
                  simp only [h1lt, dite_true, Fin.ext_iff] at hx₁
                  simp only [h2lt, dite_true, Fin.ext_iff] at hx₂
                  have hdiv1 := Nat.div_add_mod x₁.val k
                  have hdiv2 := Nat.div_add_mod x₂.val k
                  have hqeq : x₁.val / k = x₂.val / k := by omega
                  ext; rw [← hdiv1, ← hdiv2, hqeq, hmod]
                · intro t ht
                  rw [Finset.mem_range] at ht
                  have hidx : (c.val - 2) * k + t < d * k := by
                    have : (c.val - 2 + 1) * k ≤ d * k := Nat.mul_le_mul_right k (by omega)
                    nlinarith
                  refine ⟨⟨(c.val - 2) * k + t, by omega⟩, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, fStar, hidx, dite_true, Fin.ext_iff]
                    have hdiv : ((c.val - 2) * k + t) / k = c.val - 2 := by
                      rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt ht, add_zero]
                    rw [hdiv]; omega
                  · dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
              rw [hbij, Finset.card_range]
          have hgc : (Finset.univ.filter fun y : Fin n => gStar y = c).card = k := by
            have hsame : (Finset.univ.filter fun y : Fin n => gStar y = c) =
                (Finset.univ.filter fun x : Fin n => fStar x = c) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, fStar, gStar]
              split_ifs with h <;> simp [Fin.ext_iff] <;> omega
            rw [hsame, hfc]
          rw [hfc, hgc, if_pos hc2]
        · rw [if_neg hc2]
          by_cases hc0 : c.val = 0
          · have : (Finset.univ.filter fun y : Fin n => gStar y = c) = ∅ := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, gStar]
              by_cases hy : y.val < d * k
              · simp only [hy, dite_true]; intro heq; have hval : 2 + y.val / k = c.val := congrArg Fin.val heq; exact hc2 (hval ▸ Nat.le_add_right 2 _)
              · simp only [hy, dite_false]; intro heq; have hval : 1 = c.val := congrArg Fin.val heq; omega
            rw [this, Finset.card_empty, mul_zero]
          · have : (Finset.univ.filter fun x : Fin n => fStar x = c) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, fStar]
              by_cases hx : x.val < d * k
              · simp only [hx, dite_true]; intro heq; have hval : 2 + x.val / k = c.val := congrArg Fin.val heq; exact hc2 (hval ▸ Nat.le_add_right 2 _)
              · simp only [hx, dite_false]; intro heq; have hval : 0 = c.val := congrArg Fin.val heq; omega
            rw [this, Finset.card_empty, zero_mul]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcd : (Finset.univ.filter fun c : Fin m => 2 ≤ c.val).card = d := by
        have hbij : (Finset.univ.filter fun c : Fin m => 2 ≤ c.val).card = (Finset.range d).card := by
          refine Finset.card_bij (fun c _ => c.val - 2) ?_ ?_ ?_
          · intro c hc; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hc).2; have := c.isLt; omega
          · intro c₁ h₁ c₂ h₂ h
            have := (Finset.mem_filter.mp h₁).2
            have := (Finset.mem_filter.mp h₂).2
            ext; omega
          · intro t ht; rw [Finset.mem_range] at ht
            exact ⟨⟨t + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
        rw [hbij, Finset.card_range]
      rw [hcd]; ring
    dsimp only [σStar] at hc
    rw [hsum_fg] at hc
    have : d * k * k = d * k * (k - 1) + d * k := by
      cases k with | zero => simp | succ k' => simp only [Nat.add_sub_cancel]; ring
    omega
  rw [hdetWin_eq σStar, heq_star, hcol_star] at hstar_le
  dsimp only [syncMax] at hstar_le
  have hmul := mul_le_mul_of_nonneg_right hstar_le (le_of_lt hnn1PosR)
  have hsimp1 : (p * ((d * k : ℕ) : ℝ) / (n : ℝ) +
      (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((d * k * (k - 1) : ℕ) : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) *
      ((n : ℝ) * ((n : ℝ) - 1)) =
      p * ((d * k : ℕ) : ℝ) * ((n : ℝ) - 1) +
      (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((d * k * (k - 1) : ℕ) : ℝ)) := by
    field_simp
  have hsimp2 : (p + (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((B - n : ℕ) : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) *
      ((n : ℝ) * ((n : ℝ) - 1)) =
      p * (n : ℝ) * ((n : ℝ) - 1) +
      (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((B - n : ℕ) : ℝ)) := by
    field_simp
  rw [hsimp1, hsimp2] at hmul
  have hnum_cast : ((B - n : ℕ) : ℝ) - ((d * k * (k - 1) : ℕ) : ℝ) = (num : ℝ) := by
    have : d * k * (k - 1) ≤ B - n := by omega
    rw [hnum_def, Nat.cast_sub this]
  have hden_cast : (den : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - ((d * k : ℕ) : ℝ)) + (num : ℝ) := by
    have h1 : (den : ℝ) = (((n - 1) * (n - d * k) : ℕ) : ℝ) + (num : ℝ) := by
      exact_mod_cast hden_def
    rw [h1, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (le_of_lt hdk_lt_n)]
    push_cast; ring
  have hden_posR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  rw [div_le_iff₀ hden_posR]
  nlinarith


private lemma df48_core_ineq {n m B d k num : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hB_def : B = m * (n / m) ^ 2 + (2 * (n / m) + 1) * (n % m))
    (hd_def : d = m - 2)
    (hnum_def : num = B - n - d * k * (k - 1))
    (hB_gt_n : n < B) (hdk_lt_n : d * k < n) (hnum_pos : 0 < num)
    (hlam_bounds : 0 < d → 1 ≤ k ∧
      2 * (k : ℝ) - 2 ≤ (num : ℝ) / ((n - d * k : ℕ) : ℝ) ∧
      (num : ℝ) / ((n - d * k : ℕ) : ℝ) ≤ 2 * (k : ℝ))
    (aC bC : Fin m → ℕ)
    (ha_sum : ∑ c : Fin m, aC c = n) (hb_sum : ∑ c : Fin m, bC c = n) :
    let lam : ℝ := (num : ℝ) / ((n - d * k : ℕ) : ℝ)
    let vC : Fin m → ℕ := fun c => min (aC c) (bC c)
    (B : ℝ) - (lam + 1) * (n : ℝ) ≤
      ∑ c : Fin m, ((aC c : ℝ) * (bC c : ℝ) - (lam + 1) * (vC c : ℝ)) := by
  intro lam vC
  have hmPos : 0 < m := by omega
  have hndk_posR : (0 : ℝ) < ((n - d * k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - d * k by omega)
  have hv_le_a : ∀ c, vC c ≤ aC c := fun c => min_le_left _ _
  have hv_le_b : ∀ c, vC c ≤ bC c := fun c => min_le_right _ _
  have hv_sum_le : ∑ c : Fin m, vC c ≤ n := by
    calc ∑ c : Fin m, vC c ≤ ∑ c : Fin m, aC c := Finset.sum_le_sum fun c _ => hv_le_a c
      _ = n := ha_sum
  set base : ℝ := (B : ℝ) - (lam + 1) * (n : ℝ)
  have hbase_eq : base = (d : ℝ) * (k : ℝ) * ((k : ℝ) - 1 - lam) := by
    dsimp only [base, lam]
    have hnumR : (num : ℝ) = (B : ℝ) - (n : ℝ) - (d : ℝ) * (k : ℝ) * ((k : ℝ) - 1) := by
      by_cases hd0 : d = 0
      · rw [hnum_def, hd0]; simp; exact_mod_cast Nat.cast_sub (le_of_lt hB_gt_n)
      · have hk1 : 1 ≤ k := (hlam_bounds (by omega)).1
        have hsub1 : d * k * (k - 1) ≤ B - n := by omega
        rw [hnum_def, Nat.cast_sub hsub1,
          Nat.cast_sub (le_of_lt hB_gt_n), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1]
        push_cast; ring
    have hndkR : ((n - d * k : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) * (k : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hdk_lt_n), Nat.cast_mul]
    rw [hnumR, hndkR]
    have hne : (n : ℝ) - (d : ℝ) * (k : ℝ) ≠ 0 := by rw [← hndkR]; exact ne_of_gt hndk_posR
    field_simp [hne]
    ring
  have hmin2 : ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ (∀ c : Fin m, vC c₁ ≤ vC c) ∧
      (∀ c : Fin m, c ≠ c₁ → vC c₂ ≤ vC c) := by
    have hne1 : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hmPos⟩⟩
    rcases Finset.exists_min_image Finset.univ vC hne1 with ⟨c₁, _, hc1_min⟩
    have hne2 : ((Finset.univ : Finset (Fin m)).erase c₁).Nonempty := by
      have hcard : ((Finset.univ : Finset (Fin m)).erase c₁).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    rcases Finset.exists_min_image (Finset.univ.erase c₁) vC hne2 with ⟨c₂, hc2_mem, hc2_min⟩
    have hc12 : c₁ ≠ c₂ := (Finset.mem_erase.mp hc2_mem).1.symm
    exact ⟨c₁, c₂, hc12, fun c => hc1_min c (Finset.mem_univ _),
      fun c hc1 => hc2_min c (Finset.mem_erase.mpr ⟨hc1, Finset.mem_univ _⟩)⟩
  rcases hmin2 with ⟨c₁, c₂, hc12, hge1, hge2⟩
  have hab_decomp : ∀ c : Fin m,
      (aC c : ℝ) * (bC c : ℝ) =
        (vC c : ℝ) ^ 2 + (vC c : ℝ) * (((aC c - vC c : ℕ) : ℝ) + ((bC c - vC c : ℕ) : ℝ)) := by
    intro c
    have h1 : (aC c : ℝ) = (vC c : ℝ) + ((aC c - vC c : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hv_le_a c)]; ring
    have h2 : (bC c : ℝ) = (vC c : ℝ) + ((bC c - vC c : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hv_le_b c)]; ring
    have hzero : ((aC c - vC c : ℕ) : ℝ) * ((bC c - vC c : ℕ) : ℝ) = 0 := by
      by_cases h : aC c ≤ bC c
      · have : vC c = aC c := min_eq_left h
        simp [this]
      · have : vC c = bC c := min_eq_right (le_of_not_ge h)
        simp [this]
    rw [h1, h2]
    nlinarith
  have hcross_ge :
      ((vC c₁ : ℝ) + (vC c₂ : ℝ)) * ((n : ℝ) - ∑ c : Fin m, (vC c : ℝ)) ≤
        ∑ c : Fin m, (vC c : ℝ) * (((aC c - vC c : ℕ) : ℝ) + ((bC c - vC c : ℕ) : ℝ)) := by
    have hα_sum : ∑ c : Fin m, ((aC c - vC c : ℕ) : ℝ) = (n : ℝ) - ∑ c : Fin m, (vC c : ℝ) := by
      have h1 : ∑ c : Fin m, (aC c - vC c) + ∑ c : Fin m, vC c = n := by
        rw [← Finset.sum_add_distrib]
        convert ha_sum using 2 with c _
        exact Nat.sub_add_cancel (hv_le_a c)
      have h2 : (∑ c : Fin m, ((aC c - vC c : ℕ) : ℝ)) + ∑ c : Fin m, (vC c : ℝ) = (n : ℝ) := by
        exact_mod_cast h1
      linarith
    have hβ_sum : ∑ c : Fin m, ((bC c - vC c : ℕ) : ℝ) = (n : ℝ) - ∑ c : Fin m, (vC c : ℝ) := by
      have h1 : ∑ c : Fin m, (bC c - vC c) + ∑ c : Fin m, vC c = n := by
        rw [← Finset.sum_add_distrib]
        convert hb_sum using 2 with c _
        exact Nat.sub_add_cancel (hv_le_b c)
      have h2 : (∑ c : Fin m, ((bC c - vC c : ℕ) : ℝ)) + ∑ c : Fin m, (vC c : ℝ) = (n : ℝ) := by
        exact_mod_cast h1
      linarith
    by_cases hα1 : aC c₁ - vC c₁ = 0
    · have hα_ge : (vC c₂ : ℝ) * ((n : ℝ) - ∑ c : Fin m, (vC c : ℝ)) ≤
          ∑ c : Fin m, (vC c : ℝ) * ((aC c - vC c : ℕ) : ℝ) := by
        rw [← hα_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hc1 : c = c₁
        · subst hc1; simp [hα1]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge2 c hc1) (Nat.cast_nonneg _)
      have hβ_ge : (vC c₁ : ℝ) * ((n : ℝ) - ∑ c : Fin m, (vC c : ℝ)) ≤
          ∑ c : Fin m, (vC c : ℝ) * ((bC c - vC c : ℕ) : ℝ) := by
        rw [← hβ_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hge1 c) (Nat.cast_nonneg _)
      have hsplit : ∑ c : Fin m, (vC c : ℝ) * (((aC c - vC c : ℕ) : ℝ) + ((bC c - vC c : ℕ) : ℝ)) =
          (∑ c : Fin m, (vC c : ℝ) * ((aC c - vC c : ℕ) : ℝ)) +
          (∑ c : Fin m, (vC c : ℝ) * ((bC c - vC c : ℕ) : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsplit]; linarith
    · have hβ1 : bC c₁ - vC c₁ = 0 := by
        have : vC c₁ = bC c₁ := by
          by_cases h : aC c₁ ≤ bC c₁
          · exfalso; have : vC c₁ = aC c₁ := min_eq_left h; omega
          · exact min_eq_right (le_of_not_ge h)
        omega
      have hα_ge : (vC c₁ : ℝ) * ((n : ℝ) - ∑ c : Fin m, (vC c : ℝ)) ≤
          ∑ c : Fin m, (vC c : ℝ) * ((aC c - vC c : ℕ) : ℝ) := by
        rw [← hα_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hge1 c) (Nat.cast_nonneg _)
      have hβ_ge : (vC c₂ : ℝ) * ((n : ℝ) - ∑ c : Fin m, (vC c : ℝ)) ≤
          ∑ c : Fin m, (vC c : ℝ) * ((bC c - vC c : ℕ) : ℝ) := by
        rw [← hβ_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hc1 : c = c₁
        · subst hc1; simp [hβ1]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge2 c hc1) (Nat.cast_nonneg _)
      have hsplit : ∑ c : Fin m, (vC c : ℝ) * (((aC c - vC c : ℕ) : ℝ) + ((bC c - vC c : ℕ) : ℝ)) =
          (∑ c : Fin m, (vC c : ℝ) * ((aC c - vC c : ℕ) : ℝ)) +
          (∑ c : Fin m, (vC c : ℝ) * ((bC c - vC c : ℕ) : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsplit]; linarith
  have hOther :
      ∑ c ∈ (Finset.univ.erase c₁).erase c₂,
        ((vC c : ℝ) ^ 2 - (lam + 1) * (vC c : ℝ)) ≥ base := by
    rw [hbase_eq]
    by_cases hd0 : d = 0
    · have hS_empty : ((Finset.univ : Finset (Fin m)).erase c₁).erase c₂ = ∅ := by
        rw [← Finset.card_eq_zero]
        have hc2_in : c₂ ∈ (Finset.univ : Finset (Fin m)).erase c₁ :=
          Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hc2_in, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [hS_empty, Finset.sum_empty, hd0]; norm_num
    · have hd_pos : 0 < d := by omega
      rcases hlam_bounds hd_pos with ⟨_, hlam_lo, hlam_hi⟩
      have hcardS : (((Finset.univ : Finset (Fin m)).erase c₁).erase c₂).card = d := by
        have hc2_in : c₂ ∈ (Finset.univ : Finset (Fin m)).erase c₁ :=
          Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hc2_in, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hterm_ge : ∀ c ∈ ((Finset.univ : Finset (Fin m)).erase c₁).erase c₂,
          (k : ℝ) * ((k : ℝ) - 1 - lam) ≤ (vC c : ℝ) ^ 2 - (lam + 1) * (vC c : ℝ) := by
        intro c _
        by_cases hle : vC c ≤ k
        · by_cases heq : vC c = k
          · rw [heq]; ring_nf; exact le_rfl
          · have hlt : (vC c : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show vC c + 1 ≤ k by omega)
            nlinarith
        · have hgt : (k : ℝ) + 1 ≤ (vC c : ℝ) := by exact_mod_cast (show k + 1 ≤ vC c by omega)
          nlinarith
      have hsum_ge := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, hcardS, nsmul_eq_mul] at hsum_ge
      linarith
  have hsmooth := discrete_smoothing B lam
    (fun a ha => hB_def ▸ balanced_squares_le a ha) base (le_refl base) vC c₁ c₂ hc12 hv_sum_le hOther
  have hsum_split :
      ∑ c : Fin m, ((vC c : ℝ) ^ 2 - (lam + 1) * (vC c : ℝ)) =
        ((vC c₁ : ℝ) ^ 2 - (lam + 1) * (vC c₁ : ℝ)) +
        ((vC c₂ : ℝ) ^ 2 - (lam + 1) * (vC c₂ : ℝ)) +
        ∑ c ∈ (Finset.univ.erase c₁).erase c₂, ((vC c : ℝ) ^ 2 - (lam + 1) * (vC c : ℝ)) := by
    have hc2_in : c₂ ∈ (Finset.univ : Finset (Fin m)).erase c₁ :=
      Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁),
      ← Finset.add_sum_erase (Finset.univ.erase c₁) _ hc2_in]
    ring
  have htot_eq :
      ∑ c : Fin m, ((aC c : ℝ) * (bC c : ℝ) - (lam + 1) * (vC c : ℝ)) =
        (∑ c : Fin m, ((vC c : ℝ) ^ 2 - (lam + 1) * (vC c : ℝ))) +
        (∑ c : Fin m, (vC c : ℝ) * (((aC c - vC c : ℕ) : ℝ) + ((bC c - vC c : ℕ) : ℝ))) := by
    simp_rw [hab_decomp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [htot_eq, hsum_split]
  linarith

private lemma df48_mpr {n m B d k num den : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hB_def : B = m * (n / m) ^ 2 + (2 * (n / m) + 1) * (n % m))
    (hd_def : d = m - 2)
    (hnum_def : num = B - n - d * k * (k - 1))
    (hden_def : den = (n - 1) * (n - d * k) + num)
    (hB_gt_n : n < B) (hdk_lt_n : d * k < n) (hnum_pos : 0 < num) (hden_pos : 0 < den)
    (hlam_bounds : 0 < d → 1 ≤ k ∧
      2 * (k : ℝ) - 2 ≤ (num : ℝ) / ((n - d * k : ℕ) : ℝ) ∧
      (num : ℝ) / ((n - d * k : ℕ) : ℝ) ≤ 2 * (k : ℝ))
    (hk0_of_d0 : d = 0 → k = 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let Tables := (Fin n → Fin m) × (Fin n → Fin m)
    let detWin (σ : Tables) : ℝ :=
      ∑ xy : Fin n × Fin n,
        if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
          if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
        else 0
    let mixedWin (ρ : Convexity.StdSimplex ℝ Tables) : ℝ :=
      ∑ σ : Tables, ρ.weights σ * detWin σ
    (num : ℝ) / (den : ℝ) ≤ p →
    ∃ ρ : Convexity.StdSimplex ℝ Tables,
      (∀ σ : Tables, 0 < ρ.weights σ → ∀ x : Fin n, σ.1 x = σ.2 x) ∧
      ∀ τ : Convexity.StdSimplex ℝ Tables, mixedWin τ ≤ mixedWin ρ := by
  have hmPos : 0 < m := by omega
  dsimp only
  set Tables := (Fin n → Fin m) × (Fin n → Fin m)
  let detWin : Tables → ℝ := fun σ =>
    ∑ xy : Fin n × Fin n,
      if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
        if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
      else 0
  let mixedWin : Convexity.StdSimplex ℝ Tables → ℝ := fun ρ =>
    ∑ σ : Tables, ρ.weights σ * detWin σ
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnm1PosR : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hnn1PosR : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hnPosR hnm1PosR
  have hdetWin_eq : ∀ σ : Tables,
      let eqN : ℕ := (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card
      let colN : ℕ := (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card
      detWin σ = p * (eqN : ℝ) / (n : ℝ) +
        (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - (colN : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro σ eqN colN
    dsimp only [detWin]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun xy : Fin n × Fin n => xy.1 = xy.2)]
    have hdiag :
        (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 = xy.2),
          if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
            if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
          else 0) = p * (eqN : ℝ) / (n : ℝ) := by
      have h1 :
          (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 = xy.2),
            if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
              if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
            else 0) =
          (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 = xy.2 ∧ σ.1 xy.1 = σ.2 xy.2),
            (p / (n : ℝ))) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ ?_
        · ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · intro xy hxy
          have h := (Finset.mem_filter.mp hxy).2
          simp [h.1]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card = eqN := by
        refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · intro xy hxy
          have h := (Finset.mem_filter.mp hxy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 ▸ h.2⟩
        · intro xy₁ h₁ xy₂ h₂ heq
          have h1' := (Finset.mem_filter.mp h₁).2.1
          have h2' := (Finset.mem_filter.mp h₂).2.1
          exact Prod.ext heq (h1'.symm.trans (heq.trans h2'))
        · intro x hx
          exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      rw [hcard]; ring
    have hoff :
        (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => ¬ xy.1 = xy.2),
          if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
            if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
          else 0) =
        (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - (colN : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have h1 :
          (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => ¬ xy.1 = xy.2),
            if (xy.1 = xy.2 ↔ σ.1 xy.1 = σ.2 xy.2) then
              if xy.1 = xy.2 then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
            else 0) =
          (∑ xy ∈ Finset.univ.filter (fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2),
            ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1)))) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ ?_
        · ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · intro xy hxy
          have h := (Finset.mem_filter.mp hxy).2
          simp [h.1]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      have htot_off : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2).card = n * (n - 1) := by
        have hdiag_card : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2).card = n := by
          have hbij : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 = xy.2).card = (Finset.univ : Finset (Fin n)).card := by
            refine Finset.card_bij (fun xy _ => xy.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro xy₁ h₁ xy₂ h₂ heq
              exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.symm.trans (heq.trans (Finset.mem_filter.mp h₂).2))
            · intro x _; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun xy : Fin n × Fin n => xy.1 = xy.2)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag_card] at hsum
        have hnn : n * n = n + n * (n - 1) := by
          cases n with | zero => omega | succ n' => simp only [Nat.add_sub_cancel]; ring
        have hneg : (Finset.univ.filter fun xy : Fin n × Fin n => ¬ xy.1 = xy.2) =
            (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2) := rfl
        rw [hneg] at hsum
        omega
      have hsplit_off :
          (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2).card + colN = n * (n - 1) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2)
          (p := fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2)
        rw [htot_off] at h
        have hc1 : ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2).filter
            fun xy => σ.1 xy.1 = σ.2 xy.2) =
            Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2 := by
          ext xy; simp
        have hc2 : ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2).filter
            fun xy => ¬ σ.1 xy.1 = σ.2 xy.2) =
            Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2 := by
          ext xy; simp
        rw [hc1, hc2] at h
        omega
      have hcast : ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2).card : ℝ) =
          ((n * (n - 1) : ℕ) : ℝ) - (colN : ℝ) := by
        have : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 ≠ σ.2 xy.2).card = n * (n - 1) - colN := by omega
        rw [this, Nat.cast_sub (by omega)]
      rw [hcast]; ring
    rw [hdiag, hoff]
  have hcol_eq : ∀ σ : Tables,
      (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card +
        (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card =
      ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => σ.1 x = c).card *
        (Finset.univ.filter fun y : Fin n => σ.2 y = c).card := by
    intro σ
    have h1 :
        (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card +
        (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card =
        (Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2)
        (p := fun xy : Fin n × Fin n => xy.1 = xy.2)
      have hc1 : ((Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).filter
          fun xy => xy.1 = xy.2).card = (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card := by
        refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · intro xy hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
          exact hxy.2 ▸ hxy.1
        · intro xy₁ h₁ xy₂ h₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext heq (h₁.2.symm.trans (heq.trans h₂.2))
        · intro x hx
          exact ⟨(x, x), by simp [(Finset.mem_filter.mp hx).2], rfl⟩
      have hc2 : ((Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).filter
          fun xy => ¬ xy.1 = xy.2) =
          Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2 := by
        ext xy; simp [and_comm]
      rw [hc1, hc2] at h
      omega
    rw [h1]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2)
      (t := (Finset.univ : Finset (Fin m)))
      (f := fun xy : Fin n × Fin n => σ.1 xy.1)
      (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hprod :
        ((Finset.univ.filter fun xy : Fin n × Fin n => σ.1 xy.1 = σ.2 xy.2).filter
          fun xy => σ.1 xy.1 = c) =
        (Finset.univ.filter fun x : Fin n => σ.1 x = c) ×ˢ
          (Finset.univ.filter fun y : Fin n => σ.2 y = c) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨hxy, hx⟩; exact ⟨hx, hxy.symm.trans hx⟩
      · rintro ⟨hx, hy⟩; exact ⟨hx.trans hy.symm, hx⟩
    rw [hprod, Finset.card_product]
  let syncMax : ℝ := p + (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((B - n : ℕ) : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))
  have hsync_le : ∀ σ : Tables, (∀ x : Fin n, σ.1 x = σ.2 x) → detWin σ ≤ syncMax := by
    intro σ hsync
    rw [hdetWin_eq σ]
    have heq : (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card = n := by
      have : (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x) = Finset.univ := by
        ext x; simp [hsync x]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hsum_a : ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => σ.1 x = c).card = n := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin m))) (f := σ.1) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h.symm
    have hcol_ge : B - n ≤ (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card := by
      have hc := hcol_eq σ
      rw [heq] at hc
      have hsq : ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => σ.1 x = c).card *
          (Finset.univ.filter fun y : Fin n => σ.2 y = c).card =
          ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => σ.1 x = c).card ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have : (Finset.univ.filter fun y : Fin n => σ.2 y = c) =
            (Finset.univ.filter fun x : Fin n => σ.1 x = c) := by
          ext x; simp [hsync x]
        rw [this, sq]
      rw [hsq] at hc
      have hBle := balanced_squares_le (fun c => (Finset.univ.filter fun x : Fin n => σ.1 x = c).card) hsum_a
      rw [← hB_def] at hBle
      omega
    rw [heq, mul_div_cancel_right₀ p (ne_of_gt hnPosR)]
    have hcolR : ((B - n : ℕ) : ℝ) ≤ ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card : ℝ) := by
      exact_mod_cast hcol_ge
    have h1p : 0 ≤ 1 - p := by linarith
    have hsub : (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card : ℝ)) ≤
        (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((B - n : ℕ) : ℝ)) := by
      nlinarith
    have hdiv_le := div_le_div_of_nonneg_right hsub (le_of_lt hnn1PosR)
    linarith
  have hsync_exists : ∃ σ₀ : Tables, (∀ x : Fin n, σ₀.1 x = σ₀.2 x) ∧ detWin σ₀ = syncMax := by
    let f₀ : Fin n → Fin m := fun x => ⟨x.val % m, Nat.mod_lt _ hmPos⟩
    refine ⟨(f₀, f₀), fun _ => rfl, ?_⟩
    rw [hdetWin_eq (f₀, f₀)]
    have heq : (Finset.univ.filter fun x : Fin n => f₀ x = f₀ x).card = n := by
      simp [Fintype.card_fin]
    have hcol : (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ f₀ xy.1 = f₀ xy.2).card = B - n := by
      have hc := hcol_eq (f₀, f₀)
      rw [heq] at hc
      have hsq : ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => f₀ x = c).card *
          (Finset.univ.filter fun y : Fin n => f₀ y = c).card =
          ∑ c : Fin m, (Finset.univ.filter fun x : Fin n => f₀ x = c).card ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => by rw [sq]
      rw [hsq, balanced_color_sum_sq hmPos, ← hB_def] at hc
      exact Nat.eq_sub_of_add_eq hc
    rw [heq, hcol, mul_div_cancel_right₀ p (ne_of_gt hnPosR)]
  intro hthresh
  rcases hsync_exists with ⟨σ₀, hσ₀_sync, hσ₀_val⟩
  let ρ : Convexity.StdSimplex ℝ Tables :=
    ⟨Finsupp.single σ₀ 1, Finsupp.single_nonneg.mpr (by norm_num), by simp⟩
  refine ⟨ρ, ?_, ?_⟩
  · intro σ hpos
    have hne : σ = σ₀ := by
      by_contra h
      simp [ρ, Finsupp.single_eq_of_ne h] at hpos
    subst hne
    exact hσ₀_sync
  · intro τ
    have hρ_val : mixedWin ρ = syncMax := by
      dsimp only [mixedWin, ρ]
      rw [Finset.sum_eq_single σ₀]
      · simp [hσ₀_val]
      · intro σ _ hne; simp [Finsupp.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ σ₀) h
    change mixedWin τ ≤ mixedWin ρ
    rw [hρ_val]
    have hdet_le : ∀ σ : Tables, detWin σ ≤ syncMax := by
      intro σ
      rw [hdetWin_eq σ]
      dsimp only [syncMax]
      set eqN : ℕ := (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card
      set colN : ℕ := (Finset.univ.filter fun xy : Fin n × Fin n => xy.1 ≠ xy.2 ∧ σ.1 xy.1 = σ.2 xy.2).card
      have heq_le_n : eqN ≤ n := by
        calc eqN ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      suffices hkey : (1 - p) * (((B - n : ℕ) : ℝ) - (colN : ℝ)) ≤
          p * ((n : ℝ) - 1) * ((n : ℝ) - (eqN : ℝ)) by
        rw [← mul_le_mul_iff_left₀ hnn1PosR]
        have h1 : (p * (eqN : ℝ) / (n : ℝ) +
            (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - (colN : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((n : ℝ) * ((n : ℝ) - 1)) =
            p * (eqN : ℝ) * ((n : ℝ) - 1) +
            (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - (colN : ℝ)) := by field_simp
        have h2 : (p + (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((B - n : ℕ) : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((n : ℝ) * ((n : ℝ) - 1)) =
            p * (n : ℝ) * ((n : ℝ) - 1) +
            (1 - p) * (((n * (n - 1) : ℕ) : ℝ) - ((B - n : ℕ) : ℝ)) := by field_simp
        linarith
      have hndk_posR : (0 : ℝ) < ((n - d * k : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - d * k by omega)
      set lam : ℝ := (num : ℝ) / ((n - d * k : ℕ) : ℝ)
      have hlam_pos : 0 < lam := div_pos (by exact_mod_cast hnum_pos) hndk_posR
      have hmain_lam : ((B - n : ℕ) : ℝ) - (colN : ℝ) ≤ lam * ((n : ℝ) - (eqN : ℝ)) := by
        let aC : Fin m → ℕ := fun c => (Finset.univ.filter fun x : Fin n => σ.1 x = c).card
        let bC : Fin m → ℕ := fun c => (Finset.univ.filter fun y : Fin n => σ.2 y = c).card
        let uC : Fin m → ℕ := fun c => (Finset.univ.filter fun x : Fin n => σ.1 x = c ∧ σ.2 x = c).card
        have hu_sum : ∑ c : Fin m, uC c = eqN := by
          have h := Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x)
            (t := (Finset.univ : Finset (Fin m)))
            (f := σ.1) (fun _ _ => Finset.mem_univ _)
          change ∑ c : Fin m, uC c = (Finset.univ.filter fun x : Fin n => σ.1 x = σ.2 x).card
          rw [h]
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [uC]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩
        have ha_sum : ∑ c : Fin m, aC c = n := by
          have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (Fin m))) (f := σ.1) (fun _ _ => Finset.mem_univ _)
          rw [Finset.card_univ, Fintype.card_fin] at h; exact h.symm
        have hb_sum : ∑ c : Fin m, bC c = n := by
          have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (Fin m))) (f := σ.2) (fun _ _ => Finset.mem_univ _)
          rw [Finset.card_univ, Fintype.card_fin] at h; exact h.symm
        have hu_le_a : ∀ c, uC c ≤ aC c := fun c => Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1)
        have hu_le_b : ∀ c, uC c ≤ bC c := fun c => Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2)
        have hcol_sum : colN + eqN = ∑ c : Fin m, aC c * bC c := hcol_eq σ
        let vC : Fin m → ℕ := fun c => min (aC c) (bC c)
        have hu_le_v : ∀ c, uC c ≤ vC c := fun c => le_min (hu_le_a c) (hu_le_b c)
        have hv_le_a : ∀ c, vC c ≤ aC c := fun c => min_le_left _ _
        have hv_le_b : ∀ c, vC c ≤ bC c := fun c => min_le_right _ _
        have hv_sum_le : ∑ c : Fin m, vC c ≤ n := by
          calc ∑ c : Fin m, vC c ≤ ∑ c : Fin m, aC c := Finset.sum_le_sum fun c _ => hv_le_a c
            _ = n := ha_sum
        have heq_le_v : eqN ≤ ∑ c : Fin m, vC c := by
          rw [← hu_sum]; exact Finset.sum_le_sum fun c _ => hu_le_v c
        set base : ℝ := (B : ℝ) - (lam + 1) * (n : ℝ)
        suffices hv_ineq : base ≤ ∑ c : Fin m, ((aC c : ℝ) * (bC c : ℝ) - (lam + 1) * (vC c : ℝ)) by
          have hcolR : (colN : ℝ) + (eqN : ℝ) = ∑ c : Fin m, (aC c : ℝ) * (bC c : ℝ) := by
            exact_mod_cast hcol_sum
          have hvR : (eqN : ℝ) ≤ ∑ c : Fin m, (vC c : ℝ) := by exact_mod_cast heq_le_v
          have hBnR : ((B - n : ℕ) : ℝ) = (B : ℝ) - (n : ℝ) := by
            exact_mod_cast Nat.cast_sub (le_of_lt hB_gt_n)
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hv_ineq
          nlinarith
        exact df48_core_ineq hm hmn hB_def hd_def hnum_def hB_gt_n hdk_lt_n hnum_pos hlam_bounds aC bC ha_sum hb_sum
      have hden_cast : (den : ℝ) = ((n : ℝ) - 1) * ((n - d * k : ℕ) : ℝ) + (num : ℝ) := by
        have h1 : (den : ℝ) = (((n - 1) * (n - d * k) : ℕ) : ℝ) + (num : ℝ) := by
          exact_mod_cast hden_def
        rw [h1, Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast; ring
      have hden_posR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
      rw [div_le_iff₀ hden_posR] at hthresh
      have h1p : 0 ≤ 1 - p := by linarith
      have hlam_p : (1 - p) * lam ≤ p * ((n : ℝ) - 1) := by
        dsimp only [lam]
        rw [← mul_div_assoc, div_le_iff₀ hndk_posR]
        nlinarith
      have hneq0 : 0 ≤ (n : ℝ) - (eqN : ℝ) := by
        have : (eqN : ℝ) ≤ (n : ℝ) := by exact_mod_cast heq_le_n
        linarith
      calc (1 - p) * (((B - n : ℕ) : ℝ) - (colN : ℝ))
          ≤ (1 - p) * (lam * ((n : ℝ) - (eqN : ℝ))) := mul_le_mul_of_nonneg_left hmain_lam h1p
        _ = ((1 - p) * lam) * ((n : ℝ) - (eqN : ℝ)) := by ring
        _ ≤ (p * ((n : ℝ) - 1)) * ((n : ℝ) - (eqN : ℝ)) := mul_le_mul_of_nonneg_right hlam_p hneq0
        _ = p * ((n : ℝ) - 1) * ((n : ℝ) - (eqN : ℝ)) := by ring
    dsimp only [mixedWin]
    have h1 : ∑ σ : Tables, τ.weights σ * detWin σ ≤ ∑ σ : Tables, τ.weights σ * syncMax :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hdet_le σ) (τ.nonneg σ)
    rw [← Finset.sum_mul] at h1
    have htot : ∑ σ : Tables, τ.weights σ = 1 := by
      have := τ.total
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      exact this
    rw [htot, one_mul] at h1
    exact h1


theorem wishpool_solution : wishpool_target_prop := by
  intro n m hm hmn q r B d a disc k num den thresh p hp0 hp1
  rcases df48_k_props hm hmn with ⟨hB_gt_n, hdk_lt_n, hnum_pos, hden_pos, hlam_bounds⟩
  exact ⟨df48_mp hm hmn rfl rfl rfl rfl hB_gt_n hdk_lt_n hnum_pos hden_pos hlam_bounds
      (fun hd0 => by simp [hd0]) p hp0 hp1,
    df48_mpr hm hmn rfl rfl rfl rfl hB_gt_n hdk_lt_n hnum_pos hden_pos hlam_bounds
      (fun hd0 => by simp [hd0]) p hp0 hp1⟩
