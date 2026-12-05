namespace QuantumDilatonVol6.TwoLoopRunningAndCornell

def b0Num (nf : Int) : Int := 33 - 2 * nf
def b1Num (nf : Int) : Int := 153 - 19 * nf

theorem cf_su3_exact : (3 * 3 - 1 : Int) * 3 = 4 * (2 * 3) := by
  decide

theorem beta0_beta1_exact_su3 (nf : Int) :
    11 * 3 - 2 * nf = b0Num nf ∧ 17 * 3 * 3 - 5 * 3 * nf - 4 * nf = b1Num nf := by
  unfold b0Num b1Num; constructor <;> omega

theorem beta0_pos_up_to_16 (nf : Int) (h : nf ≤ 16) : 0 < b0Num nf := by
  unfold b0Num; omega

theorem beta0_nonpos_from_17 (nf : Int) (h : 17 ≤ nf) : b0Num nf < 0 := by
  unfold b0Num; omega

theorem beta1_pos_up_to_8 (nf : Int) (h : nf ≤ 8) : 0 < b1Num nf := by
  unfold b1Num; omega

theorem beta1_sign_flip_nf_ge_9 (nf : Int) (h9 : 9 ≤ nf) : b1Num nf < 0 := by
  unfold b1Num; omega

theorem beta0_beta1_pos_active_flavors (nf : Int) (hlo : 3 ≤ nf) (hhi : nf ≤ 6) :
    0 < b0Num nf ∧ 0 < b1Num nf := by
  unfold b0Num b1Num; omega

theorem beta0_beta1_strictly_decreasing_nf (nf1 nf2 : Int) (h : nf1 < nf2) :
    b0Num nf2 < b0Num nf1 ∧ b1Num nf2 < b1Num nf1 := by
  unfold b0Num b1Num; omega

/-- Lemma 2.1 (Forward derivative): Exact expansion of d(alpha_tilde)/d(ln Q^2). -/
theorem two_loop_scheme_lhs_exact (a c1 c2 b0 b1 : Int) :
    (1 + 2 * c1 * a + 3 * c2 * (a * a)) * (-b0 * (a * a) - b1 * (a * a * a)) =
    -b0 * (a * a) - (b1 + 2 * c1 * b0) * (a * a * a) -
    (a * a * a * a) * (2 * c1 * b1 + 3 * c2 * b0 + 3 * c2 * b1 * a) := by
  grind

/-- Lemma 2.1 (Inverse series): a_tilde - c_1 a_tilde^2 + (2 c_1^2 - c_2) a_tilde^3 = a + O(a^4). -/
theorem two_loop_scheme_inverse_series_order_a4 (a c1 c2 : Int) :
    let u := c1 + c2 * a
    let tA := a + (a * a) * u
    let aInv := tA - c1 * (tA * tA) + (2 * c1 * c1 - c2) * (tA * tA * tA)
    let r2 := 2 * c2 + u * u
    let r3 := 3 * u + 3 * a * (u * u) + (a * a) * (u * u * u)
    aInv - a = (a * a * a * a) * ((2 * c1 * c1 - c2) * r3 - c1 * r2) := by
  intro u tA aInv r2 r3
  dsimp only [aInv, tA, u, r2, r3]
  grind

/-- Lemma 2.1 (Combined invariance): LHS - RHS cancels O(a^2) and O(a^3) identically, leaving O(a^4). -/
theorem two_loop_scheme_invariance_order_a4 (a c1 c2 b0 b1 : Int) :
    let u := c1 + c2 * a
    let tA := a + (a * a) * u
    let r2 := 2 * c2 + u * u
    let r3 := 3 * u + 3 * a * (u * u) + (a * a) * (u * u * u)
    (1 + 2 * c1 * a + 3 * c2 * (a * a)) * (-b0 * (a * a) - b1 * (a * a * a)) -
    (-b0 * (tA * tA) - b1 * (tA * tA * tA)) =
    (a * a * a * a) * (b0 * r2 + b1 * r3 - 2 * c1 * b1 - 3 * c2 * b0 - 3 * c2 * b1 * a) := by
  intro u tA r2 r3
  dsimp only [tA, u, r2, r3]
  grind

theorem two_loop_monotonicity_ratio_bound :
    (∀ nf : Nat, 3 ≤ nf → nf ≤ 6 →
      6 * (153 - 19 * nf) * 81 ≤ 64 * (33 - 2 * nf) * (33 - 2 * nf)) ∧
    64 * 4463 < 81 * 10000 := by
  refine ⟨?_, by decide⟩
  intro nf hlo hhi
  have hCases : nf = 3 ∨ nf = 4 ∨ nf = 5 ∨ nf = 6 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> decide

private def expHornerLoop (p q : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, num, den => (num, den)
  | k + 1, num, den =>
    expHornerLoop p q k (q * (k + 1) * den + p * num) (q * (k + 1) * den)

private def expTaylorLower (p q n : Nat) : Nat × Nat :=
  expHornerLoop p q n 1 1

private def oddProd : Nat → Nat
  | 0 => 1
  | n + 1 => oddProd n * (2 * n + 3)

private def oddProdSkipAux (k : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => (if j + 1 = k then 1 else 2 * (j + 1) + 1) * oddProdSkipAux k j

private def atanSplitAux (q n : Nat) (wantEven : Bool) : Nat → Nat
  | 0 => if wantEven then q ^ (2 * n) * oddProdSkipAux 0 n else 0
  | k + 1 =>
    let rest := atanSplitAux q n wantEven k
    if ((k + 1) % 2 == 0) == wantEven then
      rest + q ^ (2 * (n - (k + 1))) * oddProdSkipAux (k + 1) n
    else
      rest

private def atanhSumAux (p q n : Nat) : Nat → Nat
  | 0 => p * q ^ (2 * n) * oddProdSkipAux 0 n
  | k + 1 =>
    atanhSumAux p q n k + p ^ (2 * (k + 1) + 1) * q ^ (2 * (n - (k + 1))) * oddProdSkipAux (k + 1) n

theorem e_transcendental_taylor_bounds :
    let e3 := expTaylorLower 3 1 11
    let e1 := expTaylorLower 1 1 8
    (163 * 37 > 60 * 100) ∧
    (20000 ^ 2 * e3.2 < e3.1 * 4463 ^ 2) ∧
    ((e1.1 * 81 + 10) * 10000 < 27183 * (81 * e1.2)) := by
  decide

theorem two_loop_coupling_monotone_and_pos (b0sq b1 mNum mDen : Int)
    (hb0 : 0 < b0sq) (hb1 : 0 ≤ b1) (hmd : 0 < mDen)
    (hratio : 81 * b1 ≤ 64 * b0sq)
    (hmbound : 10000 * mNum ≤ 4463 * mDen) :
    b1 * mNum < b0sq * mDen := by
  have hmul : 81 * 10000 * (b1 * mNum) ≤ 64 * 4463 * (b0sq * mDen) := by
    have h1 : 0 ≤ 81 * b1 := by omega
    have h2 : 0 ≤ 4463 * mDen := by omega
    have ha : (81 * b1) * (10000 * mNum) ≤ (64 * b0sq) * (4463 * mDen) := by
      cases Int.le_total (10000 * mNum) 0 with
      | inl hle =>
        have hnp : 0 ≤ (81 * b1) * (-(10000 * mNum)) := Int.mul_nonneg h1 (by omega)
        have heqn : (81 * b1) * (-(10000 * mNum)) = -((81 * b1) * (10000 * mNum)) := by grind
        have hrhs : 0 ≤ (64 * b0sq) * (4463 * mDen) := Int.mul_nonneg (by omega) h2
        omega
      | inr _ =>
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hmbound h1)
          (Int.mul_le_mul_of_nonneg_right hratio h2)
    have heq1 : 81 * 10000 * (b1 * mNum) = (81 * b1) * (10000 * mNum) := by grind
    have heq2 : 64 * 4463 * (b0sq * mDen) = (64 * b0sq) * (4463 * mDen) := by grind
    omega
  have hpos : 0 < b0sq * mDen := Int.mul_pos hb0 hmd
  have hgap : 64 * 4463 * (b0sq * mDen) < 81 * 10000 * (b0sq * mDen) := by
    have hltc : (64 * 4463 : Int) < 81 * 10000 := by decide
    exact Int.mul_lt_mul_of_pos_right hltc hpos
  have hlt : 81 * 10000 * (b1 * mNum) < 81 * 10000 * (b0sq * mDen) := by omega
  omega

theorem pi_machin_taylor_bound :
    let p5Even := atanSplitAux 5 5 true 5
    let p5Odd := atanSplitAux 5 5 false 5
    let p5Den := 5 ^ 11 * oddProd 5
    let p4Even := atanSplitAux 5 4 true 4
    let p4Odd := atanSplitAux 5 4 false 4
    let p4Den := 5 ^ 9 * oddProd 4
    let q1Num := 3 * 239 ^ 2 - 1
    let q1Den := 3 * 239 ^ 3
    (p5Odd < p5Even) ∧ (p4Odd < p4Even) ∧
    (3141592 * (p5Den * 239) + 4 * p5Den * 10 ^ 6 < 16 * (p5Even - p5Odd) * 239 * 10 ^ 6) ∧
    (16 * (p4Even - p4Odd) * q1Den * 10 ^ 6 < 3141593 * (p4Den * q1Den) + 4 * q1Num * p4Den * 10 ^ 6) := by
  decide

theorem ln2_taylor_bound :
    let sNum := atanhSumAux 1 3 5 5
    let sDen := 3 ^ 11 * oddProd 5
    (693147 * sDen < 2 * sNum * 10 ^ 6) ∧
    ((2 * sNum * (52 * 3 ^ 11) + sDen) * 10 ^ 6 < 693148 * (sDen * (52 * 3 ^ 11))) := by
  decide

theorem alpha_s_mz_machin_ln_certified :
    let yNum := 455938 ^ 2
    let yDen := 1065 ^ 2 * 2 ^ 17
    let lnYLo := 2 * atanhSumAux 16607 100000 3 3
    let lnYDen := 100000 ^ 7 * oddProd 3
    let lnYHi := 2 * atanhSumAux 16609 100000 3 3
    let lnLLo := 2 * atanhSumAux 20471 100000 3 3
    let lnLHi := 2 * atanhSumAux 20473 100000 3 3
    (1398306 * yDen < yNum * 10 ^ 6 ∧ yNum * 10 ^ 6 < 1398307 * yDen) ∧
    (16607 * 2398306 < 398306 * 10 ^ 5 ∧ 398307 * 10 ^ 5 < 16609 * 2398307) ∧
    (33524 * lnYDen < lnYLo * 10 ^ 5) ∧
    ((lnYHi * (4 * 9 * 100000 ^ 9) + 9 * 16609 ^ 9 * lnYDen) * 10 ^ 5 < 33529 * (lnYDen * (4 * 9 * 100000 ^ 9))) ∧
    (17 * 693147 + 335240 > 12118700 ∧ 17 * 693148 + 335290 < 12118900) ∧
    (20471 * 201187 < 41187 * 10 ^ 5 ∧ 41189 * 10 ^ 5 < 20473 * 201189) ∧
    (41527 * lnYDen < lnLLo * 10 ^ 5) ∧
    ((lnLHi * (4 * 9 * 100000 ^ 9) + 9 * 20473 ^ 9 * lnYDen) * 10 ^ 5 < 41534 * (lnYDen * (4 * 9 * 100000 ^ 9))) ∧
    (3 * 693147 + 415270 > 2494700 ∧ 3 * 693148 + 415340 < 2494800) ∧
    (11685 * (23 * 121189 * 529 * 121187) < 12 * 3141592 * (529 * 121187 - 348 * 24948) * 1000) ∧
    (12 * 3141593 * (529 * 121189 - 348 * 24947) * 1000 < 11695 * (23 * 121187 * 529 * 121189)) ∧
    ((11800 - 11685) * 100 < 11800) := by
  decide

theorem cornell_cleared_eq (r eTh sigma cfAlpha : Int) :
    sigma * (r * r) - eTh * r - cfAlpha = 0 ↔ r * (sigma * r - eTh) = cfAlpha := by
  have h : sigma * (r * r) - eTh * r - cfAlpha = r * (sigma * r - eTh) - cfAlpha := by grind
  rw [h]; omega

theorem cornell_completing_square (r eTh sigma cfAlpha : Int) :
    4 * sigma * (sigma * (r * r) - eTh * r - cfAlpha) =
    (2 * sigma * r - eTh) * (2 * sigma * r - eTh) - (eTh * eTh + 4 * sigma * cfAlpha) := by
  grind

theorem cornell_discriminant_strictly_pos (eTh sigma cfAlpha : Int)
    (hs : 0 < sigma) (hc : 0 < cfAlpha) :
    eTh * eTh < eTh * eTh + 4 * sigma * cfAlpha := by
  have h2 : 0 < 4 * sigma * cfAlpha := Int.mul_pos (by omega) hc
  omega

theorem cornell_positive_root_unique (r1 r2 eTh sigma cfAlpha : Int)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hs : 0 < sigma) (hc : 0 < cfAlpha)
    (h1 : sigma * (r1 * r1) - eTh * r1 - cfAlpha = 0)
    (h2 : sigma * (r2 * r2) - eTh * r2 - cfAlpha = 0) :
    r1 = r2 := by
  have hmul1 : r1 * (sigma * r1 - eTh) = cfAlpha := (cornell_cleared_eq r1 eTh sigma cfAlpha).mp h1
  have hpos1 : 0 < sigma * r1 - eTh := by
    by_cases hle : sigma * r1 - eTh ≤ 0
    ·
      have hnp : 0 ≤ r1 * (-(sigma * r1 - eTh)) := Int.mul_nonneg (by omega) (by omega)
      have heq : r1 * (-(sigma * r1 - eTh)) = -(r1 * (sigma * r1 - eTh)) := by grind
      omega
    · omega
  have hpos2 : 0 < sigma * r2 := Int.mul_pos hs hr2
  have hsum : 0 < sigma * r1 - eTh + sigma * r2 := by omega
  have hfac :
      (r1 - r2) * (sigma * r1 - eTh + sigma * r2) =
      (sigma * (r1 * r1) - eTh * r1 - cfAlpha) - (sigma * (r2 * r2) - eTh * r2 - cfAlpha) := by
    grind
  have hzero : (r1 - r2) * (sigma * r1 - eTh + sigma * r2) = 0 := by rw [hfac, h1, h2]; omega
  cases Int.lt_trichotomy (r1 - r2) 0 with
  | inl hlt =>
    have hpos := Int.mul_pos (by omega : 0 < -(r1 - r2)) hsum
    have heq : (-(r1 - r2)) * (sigma * r1 - eTh + sigma * r2) =
               -((r1 - r2) * (sigma * r1 - eTh + sigma * r2)) := by grind
    omega
  | inr hge =>
    cases hge with
    | inl _ => omega
    | inr hgt =>
      have hpos := Int.mul_pos hgt hsum
      omega

theorem cornell_avoided_crossing_char_poly (V Eth Delta D Vmix : Int)
    (hD : D * D = (V - Eth) * (V - Eth) + 4 * Delta * Delta)
    (hV : 2 * Vmix = V + Eth - D) :
    (2 * Vmix - 2 * V) * (2 * Vmix - 2 * Eth) = 4 * Delta * Delta := by
  have he : 2 * Vmix - (V + Eth) = -D := by omega
  have hsq : (2 * Vmix - (V + Eth)) * (2 * Vmix - (V + Eth)) = D * D := by rw [he]; grind
  grind

theorem cornell_avoided_crossing_below_levels (V Eth Delta D Vmix : Int)
    (hDel : 0 < Delta) (hDpos : 0 ≤ D)
    (hD : D * D = (V - Eth) * (V - Eth) + 4 * Delta * Delta)
    (hV : 2 * Vmix = V + Eth - D) :
    Vmix < V ∧ Vmix < Eth := by
  have hd2 : 0 < 4 * Delta * Delta := Int.mul_pos (by omega) hDel
  have hlt1 : V - Eth < D := by
    by_cases hle : D ≤ V - Eth
    · have hmul : D * D ≤ (V - Eth) * (V - Eth) := Int.mul_le_mul hle hle hDpos (by omega)
      omega
    · omega
  have hlt2 : Eth - V < D := by
    by_cases hle : D ≤ Eth - V
    · have hmul : D * D ≤ (Eth - V) * (Eth - V) := Int.mul_le_mul hle hle hDpos (by omega)
      have hsq : (Eth - V) * (Eth - V) = (V - Eth) * (V - Eth) := by grind
      omega
    · omega
  omega

theorem sommer_natural_physical_unit_bridge (r0 rNat hbarc sigma cfAlpha : Int)
    (hr : r0 = hbarc * rNat) :
    cfAlpha * (hbarc * hbarc) + sigma * (r0 * r0) =
    (hbarc * hbarc) * (cfAlpha + sigma * (rNat * rNat)) := by
  rw [hr]; grind

theorem ivv_qd6_01_02_running_and_cornell_bounds :
    (8563 < 21300 ∧ 21300 < 30639 ∧ 30639 < 35200) ∧
    (16525 * 21300 < 35200 * 10000 ∧ 35200 * 10000 < 16526 * 21300) ∧
    (14384 * 21300 < 30639 * 10000 ∧ 30639 * 10000 < 14385 * 21300) ∧
    (4020 * 21300 < 8563 * 10000 ∧ 8563 * 10000 < 4021 * 21300) ∧
    (1000 < 1169 ∧ 1169 < 1350 ∧ 1169 < 1180) ∧
    (879 < 10676 / 10 ∧ 10676 / 10 < 1169 ∧ 1169 < 2210 ∧ 2210 < 3156 ∧ 3156 < 3862 ∧ 3862 < 12466) ∧
    (600 ^ 2 * 10000 > 352 ^ 2 * 27183) ∧
    (4 * 39 = 156 ∧ 1936 = 44 * 44) ∧
    (4767 ^ 2 * 1936 * 10 ^ 10 < 1973269804 ^ 2 * 113 ∧
     1973269804 ^ 2 * 113 < 4768 ^ 2 * 1936 * 10 ^ 10) ∧
    ((2 * 1936 * 12554 * 10000 - 115 * 1973269804) ^ 2 * 10 ^ 6 < 1725188 * (100 * 1973269804) ^ 2 ∧
     1725188 * (100 * 1973269804) ^ 2 < (2 * 1936 * 12555 * 10000 - 115 * 1973269804) ^ 2 * 10 ^ 6) := by
  decide

end QuantumDilatonVol6.TwoLoopRunningAndCornell
