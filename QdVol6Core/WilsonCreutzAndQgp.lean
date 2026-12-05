namespace QuantumDilatonVol6.WilsonCreutzAndQgp

private theorem sq_nn_v6 (a : Int) : 0 ≤ a * a := by
  cases Int.lt_trichotomy a 0 with
  | inl hlt =>
    have hpos := Int.mul_pos (by omega : 0 < -a) (by omega : 0 < -a)
    have heq : (-a) * (-a) = a * a := by grind
    omega
  | inr hge =>
    rcases hge with rfl | hgt
    · decide
    · exact Int.le_of_lt (Int.mul_pos hgt hgt)

theorem su3_trace_lower_identity (ca sa cb sb S2 : Int)
    (h1 : ca * ca + sa * sa = S2) (h2 : cb * cb + sb * sb = S2) :
    let tr := (ca * cb - sa * sb) + (ca * cb + sa * sb) + (ca * ca - sa * sa)
    2 * tr + 3 * S2 = (2 * ca + cb) * (2 * ca + cb) + sb * sb := by
  intro tr; dsimp only [tr]; grind

theorem su3_trace_lower_bound (ca sa cb sb S2 : Int)
    (h1 : ca * ca + sa * sa = S2) (h2 : cb * cb + sb * sb = S2) :
    -3 * S2 ≤ 2 * ((ca * cb - sa * sb) + (ca * cb + sa * sb) + (ca * ca - sa * sa)) := by
  have hid := su3_trace_lower_identity ca sa cb sb S2 h1 h2
  have hs1 := sq_nn_v6 (2 * ca + cb)
  have hs2 := sq_nn_v6 sb
  omega

theorem su3_trace_upper_identity (ca sa cb sb S2 : Int)
    (h1 : ca * ca + sa * sa = S2) (h2 : cb * cb + sb * sb = S2) :
    let tr := (ca * cb - sa * sb) + (ca * cb + sa * sb) + (ca * ca - sa * sa)
    2 * (3 * S2 - tr) =
    2 * ((ca - cb) * (ca - cb)) + (sa + sb) * (sa + sb) + (sa - sb) * (sa - sb) + 4 * (sa * sa) := by
  intro tr; dsimp only [tr]; grind

theorem su3_plaquette_action_bounds (ca sa cb sb S2 : Int)
    (h1 : ca * ca + sa * sa = S2) (h2 : cb * cb + sb * sb = S2) :
    let tr := (ca * cb - sa * sb) + (ca * cb + sa * sb) + (ca * ca - sa * sa);
    -3 * S2 ≤ 2 * tr ∧ tr ≤ 3 * S2 ∧ 0 ≤ 2 * (3 * S2 - tr) ∧ 2 * (3 * S2 - tr) ≤ 9 * S2 := by
  intro tr
  have hlo := su3_trace_lower_bound ca sa cb sb S2 h1 h2
  have hup := su3_trace_upper_identity ca sa cb sb S2 h1 h2
  have hs1 := sq_nn_v6 (ca - cb)
  have hs2 := sq_nn_v6 (sa + sb)
  have hs3 := sq_nn_v6 (sa - sb)
  have hs4 := sq_nn_v6 sa
  omega

theorem su3_trace_saturation_witnesses :
    (let S := 2; let S2 := S * S
     let trId := (S * S - 0) + (S * S + 0) + (S * S - 0)
     let trZ3 := ((-1) * S - 0) + ((-1) * S + 0) + ((-1) * (-1) - 3)
     trId = 3 * S2 ∧ 2 * trZ3 = -3 * S2) := by
  decide

def negLogW (sigma2 mu2 C R T : Int) : Int :=
  sigma2 * (R * T) + mu2 * (R + T) + C

def creutzRatio (w : Int → Int → Int) (R T : Int) : Int :=
  w R T + w (R - 1) (T - 1) - w R (T - 1) - w (R - 1) T

theorem creutz_ratio_cancels_perimeter_and_corner_any_dim (sigma2 mu2 C R T : Int) :
    creutzRatio (negLogW sigma2 mu2 C) R T = sigma2 := by
  unfold creutzRatio negLogW; grind

theorem creutz_ratio_cancels_arbitrary_separable_perimeter
    (sigma2 C : Int) (f g : Int → Int) (R T : Int) :
    creutzRatio (fun r t => sigma2 * (r * t) + f r + g t + C) R T = sigma2 := by
  unfold creutzRatio; grind

theorem wilson_neg_log_strictly_increasing_square (sigma2 mu2 C R : Int)
    (hs : 0 < sigma2) (hm : 0 ≤ mu2) (hR : 1 ≤ R) :
    negLogW sigma2 mu2 C R R < negLogW sigma2 mu2 C (R + 1) (R + 1) := by
  unfold negLogW
  have h1 : 0 < sigma2 * (2 * R + 1) := Int.mul_pos hs (by omega)
  have hdiff :
      sigma2 * ((R + 1) * (R + 1)) + mu2 * ((R + 1) + (R + 1)) + C -
      (sigma2 * (R * R) + mu2 * (R + R) + C) = sigma2 * (2 * R + 1) + 2 * mu2 := by
    grind
  omega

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

private def atanhSumAux (p q n : Nat) : Nat → Nat
  | 0 => p * q ^ (2 * n) * oddProdSkipAux 0 n
  | k + 1 =>
    atanhSumAux p q n k + p ^ (2 * (k + 1) + 1) * q ^ (2 * (n - (k + 1))) * oddProdSkipAux (k + 1) n

theorem lattice_beta57_coupling_and_asymptotic_plaquettes :
    (10259 ^ 2 * 19 < 20 * 10000 ^ 2 ∧ 20 * 10000 ^ 2 < 10261 ^ 2 * 19) ∧
    (57 * 1000 = 18 * 3167 - 6) ∧
    (3166 * 60 < 19 * 10000 ∧ 19 * 10000 < 3167 * 60) ∧
    (6491 * 57 < 37 * 10000 ∧ 37 * 10000 < 6492 * 57) := by
  decide

theorem lattice_beta57_model_plaquette_and_creutz_certified :
    let e132 := expTaylorLower 33 25 10
    let e132HiNum := e132.1 * 2937 + 33 ^ 11 * 12
    let e132HiDen := e132.2 * 2937
    let ln2Lo := 2 * atanhSumAux 1 3 6 6
    let ln2Den := 3 ^ 13 * oddProd 6
    let a4Lo := 2 * atanhSumAux 11 49 4 4
    let a4Den := 49 ^ 9 * oddProd 4
    let e1073 := expTaylorLower 1073 1000 10
    let e1073HiNum := e1073.1 * 120197 + 1073 ^ 11 * 12
    let e1073HiDen := e1073.2 * 120197
    (789180 * (e132.1 + e132.2) < e132.1 * 10 ^ 6) ∧
    (e132HiNum * 10 ^ 6 < 789186 * (e132HiNum + e132HiDen)) ∧
    (57895 * 1140 * 10 ^ 6 < (19 * 19 * 10 ^ 6 + 789180 * 379) * 10 ^ 5 ∧
     (19 * 19 * 10 ^ 6 + 789186 * 379) * 10 ^ 5 < 57905 * 1140 * 10 ^ 6) ∧
    (6931471 * ln2Den < ln2Lo * 10 ^ 7) ∧
    ((ln2Lo * (4 * 15 * 3 ^ 15) + 9 * ln2Den) * 10 ^ 7 < 6931472 * (ln2Den * (4 * 15 * 3 ^ 15))) ∧
    (4567580 * a4Den < a4Lo * 10 ^ 7) ∧
    ((a4Lo * (4 * 11 * 49 ^ 11) + 9 * 11 ^ 11 * a4Den) * 10 ^ 7 < 4567587 * (a4Den * (4 * 11 * 49 ^ 11))) ∧
    (6931471 + 4567580 > 11499050 ∧ 6931472 + 4567587 < 11499070) ∧
    (855058 * e1073.2 ^ 2 < e1073.1 ^ 2 * 10 ^ 5) ∧
    (e1073HiNum ^ 2 * 10 ^ 5 < 855061 * e1073HiDen ^ 2) ∧
    (280681 * 855061 < 240000 * 10 ^ 6 ∧ 240000 * 10 ^ 6 < 280683 * 855058) ∧
    (463925 * 10 ^ 6 < (10 ^ 6 - 789186) * 1149905 + 789186 * 280681 ∧
     (10 ^ 6 - 789180) * 1149907 + 789180 * 280683 < 463935 * 10 ^ 6) := by
  decide

def tcScaledNum (mu : Int) : Int :=
  1565 * 1565 * 1565 * 1565 * 100 - 153 * 1565 * 1565 * (mu * mu) - 320 * (mu * mu * mu * mu)

def tcScaledDen : Int :=
  1000 * 1565 * 1565 * 1565

theorem tc_poly_strictly_decreasing (mu1 mu2 : Int) (h0 : 0 ≤ mu1) (h12 : mu1 < mu2) :
    tcScaledNum mu2 < tcScaledNum mu1 := by
  unfold tcScaledNum
  have hdiff2 : mu2 * mu2 - mu1 * mu1 = (mu2 - mu1) * (mu2 + mu1) := by grind
  have hpos2 : 0 < (mu2 - mu1) * (mu2 + mu1) := Int.mul_pos (by omega) (by omega)
  have hm2 : mu1 * mu1 < mu2 * mu2 := by omega
  have hsq1 : 0 ≤ mu1 * mu1 := sq_nn_v6 mu1
  have hdiff4 : mu2 * mu2 * mu2 * mu2 - mu1 * mu1 * mu1 * mu1 =
      (mu2 * mu2 - mu1 * mu1) * (mu2 * mu2 + mu1 * mu1) := by grind
  have hpos4 : 0 < (mu2 * mu2 - mu1 * mu1) * (mu2 * mu2 + mu1 * mu1) :=
    Int.mul_pos (by omega) (by omega)
  have hm4 : mu1 * mu1 * mu1 * mu1 < mu2 * mu2 * mu2 * mu2 := by omega
  have hterm1 : 153 * 1565 * 1565 * (mu1 * mu1) < 153 * 1565 * 1565 * (mu2 * mu2) :=
    Int.mul_lt_mul_of_pos_left hm2 (by decide)
  have hterm2 : 320 * (mu1 * mu1 * mu1 * mu1) < 320 * (mu2 * mu2 * mu2 * mu2) :=
    Int.mul_lt_mul_of_pos_left hm4 (by decide)
  omega

theorem logistic_range_and_chiral_complement (E D : Int) (hE : 0 < E) (hD : 0 < D) :
    0 < E ∧ E < D + E := by
  omega

theorem logistic_strictly_increasing (E1 D1 E2 D2 : Int) (hcross : E1 * D2 < E2 * D1) :
    E1 * (D2 + E2) < E2 * (D1 + E1) := by
  have hdiff : E2 * (D1 + E1) - E1 * (D2 + E2) = E2 * D1 - E1 * D2 := by grind
  omega

theorem qgp_tc_probe_values_exact :
    (tcScaledNum 0 = 1565 * tcScaledDen / 10) ∧
    (155505 * tcScaledDen < tcScaledNum 100 * 1000 ∧ tcScaledNum 100 * 1000 < 155515 * tcScaledDen) ∧
    (138715 * tcScaledDen < tcScaledNum 400 * 1000 ∧ tcScaledNum 400 * 1000 < 138725 * tcScaledDen) ∧
    (103505 * tcScaledDen < tcScaledNum 635 * 1000 ∧ tcScaledNum 635 * 1000 < 103506 * tcScaledDen) := by
  decide

theorem ivv_qd6_03_lattice_and_qgp_probe_certified :
    let eQ := expTaylorLower 11515 10000 9
    let eQHi := expTaylorLower 11516 10000 9
    let eQHiNum := eQHi.1 * 10 * 98484 + 11516 ^ 10 * 11
    let eQHiDen := eQHi.2 * 10 * 98484
    (11515 * 56 * tcScaledDen < (220 * tcScaledDen - tcScaledNum 100) * 10000 ∧
     (220 * tcScaledDen - tcScaledNum 100) * 10000 < 11516 * 56 * tcScaledDen) ∧
    (31629 * eQ.2 < eQ.1 * 10 ^ 4) ∧
    (eQHiNum * 10 ^ 4 < 31633 * eQHiDen) ∧
    (1000 * 10 ^ 16 < 31629 ^ 4 * 10 ∧ 31633 ^ 4 * 10 < 1003 * 10 ^ 16) ∧
    (99005 * 1010 < 1000 * 10 ^ 5 ∧ 1003 * 10 ^ 5 < 99015 * 1013) ∧
    (985 * 1013 < 10 * 10 ^ 5 ∧ 10 * 10 ^ 5 < 995 * 1010) := by
  decide

end QuantumDilatonVol6.WilsonCreutzAndQgp
