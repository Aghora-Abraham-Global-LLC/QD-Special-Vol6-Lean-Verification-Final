namespace QuantumDilatonVol6.SoftWallAdsqcdRegge

theorem softwall_liouville_normal_form (z k p p1 p2 : Int) :
    let dV2z := (1 + 2 * (k * k) * (z * z)) * p + 2 * z * p1
    let ddV4z2 := (4 * (k * k * k * k) * (z * z * z * z) + 8 * (k * k) * (z * z) - 1) * p +
                  4 * z * (1 + 2 * (k * k) * (z * z)) * p1 + 4 * (z * z) * p2
    let wRatio2z := -2 - 4 * (k * k) * (z * z);
    -(ddV4z2 + wRatio2z * dV2z) =
    -(4 * (z * z)) * p2 + (4 * (k * k * k * k) * (z * z * z * z) + 3) * p := by
  intro dV2z ddV4z2 wRatio2z
  dsimp only [dV2z, ddV4z2, wRatio2z]
  grind

theorem softwall_centrifugal_l1 : (4 * (1 : Int) * 1 - 1 = 3) := by
  decide

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) :=
  rfl

theorem choose_eq_zero_of_lt : ∀ {n m : Nat}, n < m → choose n m = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, m + 1, h => by
    have h1 : n < m := by omega
    have h2 : n < m + 1 := by omega
    rw [choose_succ_succ, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

theorem choose_absorption : ∀ (n k : Nat), (k + 1) * choose n (k + 1) = (n - k) * choose n k
  | 0, k => by
    have hz : 0 - k = 0 := by omega
    rw [hz]
    change (k + 1) * 0 = 0 * choose 0 k
    grind
  | n + 1, 0 => by
    have ih0 := choose_absorption n 0
    have hcz : choose n 0 = 1 := choose_zero n
    have hsub : n - 0 = n := by omega
    have hc1 : choose n 1 = n := by rw [hcz, hsub] at ih0; grind
    have hsub1 : n + 1 - 0 = n + 1 := by omega
    rw [choose_zero (n + 1), choose_succ_succ, hcz, hc1, hsub1]
    grind
  | n + 1, k + 1 => by
    rw [choose_succ_succ n (k + 1), choose_succ_succ n k]
    have ih1 := choose_absorption n k
    have ih2 := choose_absorption n (k + 1)
    by_cases hkn : k + 1 ≤ n
    · have hnk1 : n - k = (n - (k + 1)) + 1 := by omega
      have hnk2 : n + 1 - (k + 1) = n - k := by omega
      rw [hnk2]
      calc
        (k + 2) * (choose n (k + 1) + choose n (k + 2))
            = choose n (k + 1) + (k + 1) * choose n (k + 1) + (k + 2) * choose n (k + 2) := by grind
        _ = choose n (k + 1) + (n - k) * choose n k + (n - (k + 1)) * choose n (k + 1) := by
          rw [ih1, ih2]
        _ = (n - (k + 1) + 1) * choose n (k + 1) + (n - k) * choose n k := by grind
        _ = (n - k) * (choose n k + choose n (k + 1)) := by rw [← hnk1]; grind
    · have hz1 : choose n (k + 1) = 0 := choose_eq_zero_of_lt (by omega)
      have hz2 : choose n (k + 2) = 0 := choose_eq_zero_of_lt (by omega)
      have hsub : n + 1 - (k + 1) = 0 := by omega
      rw [hz1, hz2, hsub]
      grind

def lagAbs (n l k : Nat) : Nat :=
  choose (n + l) (l + k) * choose n k * fact (n - k)

theorem lagAbs_recurrence (n l k : Nat) (hk : k < n) :
    (k + 1) * (l + k + 1) * lagAbs n l (k + 1) = (n - k) * lagAbs n l k := by
  have hpos : 0 < n - k := by omega
  have hfact : (n - k) * fact (n - (k + 1)) = fact (n - k) := by
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    rw [hnk]; rfl
  have h1 := choose_absorption (n + l) (l + k)
  have h2 := choose_absorption n k
  have hnl : n + l - (l + k) = n - k := by omega
  rw [hnl] at h1
  have hassoc : l + (k + 1) = l + k + 1 := by omega
  have hscaled :
      (n - k) * ((k + 1) * (l + k + 1) * lagAbs n l (k + 1)) =
      (n - k) * ((n - k) * lagAbs n l k) := by
    unfold lagAbs
    rw [hassoc]
    have hreg :
        (n - k) * ((k + 1) * (l + k + 1) * (choose (n + l) (l + k + 1) * choose n (k + 1) * fact (n - (k + 1)))) =
        ((l + k + 1) * choose (n + l) (l + k + 1)) * ((k + 1) * choose n (k + 1)) * ((n - k) * fact (n - (k + 1))) := by
      grind
    rw [hreg, h1, h2, hfact]
    grind
  exact Nat.eq_of_mul_eq_mul_left hpos hscaled

def lagCoeff (n l k : Nat) : Int :=
  if k ≤ n then
    if k % 2 = 0 then (lagAbs n l k : Int) else -(lagAbs n l k : Int)
  else 0

theorem lagCoeff_of_le_even {n l k : Nat} (hle : k ≤ n) (heven : k % 2 = 0) :
    lagCoeff n l k = (lagAbs n l k : Int) := by
  unfold lagCoeff; simp [hle, heven]

theorem lagCoeff_of_le_odd {n l k : Nat} (hle : k ≤ n) (hodd : k % 2 ≠ 0) :
    lagCoeff n l k = -(lagAbs n l k : Int) := by
  unfold lagCoeff; simp [hle, hodd]

theorem lagCoeff_of_gt {n l k : Nat} (hgt : ¬ (k ≤ n)) :
    lagCoeff n l k = 0 := by
  unfold lagCoeff; simp [hgt]

theorem lagCoeff_ode_recurrence (n l k : Nat) :
    ((k : Int) + 1) * ((k : Int) + (l : Int) + 1) * lagCoeff n l (k + 1) +
    ((n : Int) - (k : Int)) * lagCoeff n l k = 0 := by
  by_cases hk1 : k + 1 ≤ n
  · have hk0 : k ≤ n := by omega
    have hnat := lagAbs_recurrence n l k (by omega)
    have hint : (((k + 1) * (l + k + 1) * lagAbs n l (k + 1) : Nat) : Int) =
                (((n - k) * lagAbs n l k : Nat) : Int) := congrArg Int.ofNat hnat
    have hsub : (((n - k : Nat) : Int)) = (n : Int) - (k : Int) := by omega
    have hrec : ((k : Int) + 1) * ((l : Int) + (k : Int) + 1) * (lagAbs n l (k + 1) : Int) =
                ((n : Int) - (k : Int)) * (lagAbs n l k : Int) := by
      have hmul : (((k + 1) * (l + k + 1) * lagAbs n l (k + 1) : Nat) : Int) =
                  ((k : Int) + 1) * ((l : Int) + (k : Int) + 1) * (lagAbs n l (k + 1) : Int) := by grind
      have hmul2 : (((n - k) * lagAbs n l k : Nat) : Int) = ((n - k : Nat) : Int) * (lagAbs n l k : Int) := by grind
      rw [hmul, hmul2, hsub] at hint
      exact hint
    by_cases hpar : k % 2 = 0
    · have hpar1 : (k + 1) % 2 ≠ 0 := by omega
      rw [lagCoeff_of_le_odd hk1 hpar1, lagCoeff_of_le_even hk0 hpar]
      grind
    · have hpar1 : (k + 1) % 2 = 0 := by omega
      rw [lagCoeff_of_le_even hk1 hpar1, lagCoeff_of_le_odd hk0 hpar]
      grind
  · rw [lagCoeff_of_gt hk1]
    by_cases hkn : k = n
    · subst hkn; grind
    · rw [lagCoeff_of_gt (by omega : ¬ (k ≤ n))]
      grind

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * ipow x k

theorem ipow_succ (x : Int) (k : Nat) : ipow x (k + 1) = x * ipow x k := rfl

def evalPoly (c : Nat → Int) : Nat → Int → Int
  | 0, x => c 0 * ipow x 0
  | m + 1, x => evalPoly c m x + c (m + 1) * ipow x (m + 1)

def evalDeriv1 (c : Nat → Int) : Nat → Int → Int
  | 0, _ => 0
  | m + 1, x => evalDeriv1 c m x + ((m : Int) + 1) * c (m + 1) * ipow x m

def evalDeriv2 (c : Nat → Int) : Nat → Int → Int
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, x => evalDeriv2 c (m + 1) x + ((m : Int) + 2) * ((m : Int) + 1) * c (m + 2) * ipow x m

theorem evalPoly_succ (c : Nat → Int) (m : Nat) (x : Int) :
    evalPoly c (m + 1) x = evalPoly c m x + c (m + 1) * ipow x (m + 1) := rfl

theorem evalDeriv1_succ (c : Nat → Int) (m : Nat) (x : Int) :
    evalDeriv1 c (m + 1) x = evalDeriv1 c m x + ((m : Int) + 1) * c (m + 1) * ipow x m := rfl

theorem evalDeriv2_succ2 (c : Nat → Int) (m : Nat) (x : Int) :
    evalDeriv2 c (m + 2) x = evalDeriv2 c (m + 1) x + ((m : Int) + 2) * ((m : Int) + 1) * c (m + 2) * ipow x m := rfl

theorem laguerre_partial_invariant (n l : Nat) (x : Int) : ∀ m : Nat,
    x * evalDeriv2 (lagCoeff n l) m x +
    ((l : Int) + 1 - x) * evalDeriv1 (lagCoeff n l) m x +
    (n : Int) * evalPoly (lagCoeff n l) m x =
    ((n : Int) - (m : Int)) * lagCoeff n l m * ipow x m
  | 0 => by
    change x * 0 + ((l : Int) + 1 - x) * 0 + (n : Int) * (lagCoeff n l 0 * 1) =
           ((n : Int) - (0 : Int)) * lagCoeff n l 0 * 1
    grind
  | 1 => by
    have h0 := lagCoeff_ode_recurrence n l 0
    change x * 0 + ((l : Int) + 1 - x) * (0 + ((0 : Int) + 1) * lagCoeff n l 1 * 1) +
           (n : Int) * (lagCoeff n l 0 * 1 + lagCoeff n l 1 * (x * 1)) =
           ((n : Int) - ((1 : Nat) : Int)) * lagCoeff n l 1 * (x * 1)
    grind
  | m + 2 => by
    have ih := laguerre_partial_invariant n l x (m + 1)
    have hm := lagCoeff_ode_recurrence n l (m + 1)
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast] at ih hm
    rw [evalDeriv2_succ2, evalDeriv1_succ, evalPoly_succ]
    have hip2 : ipow x (m + 1 + 1) = x * ipow x (m + 1) := rfl
    have hcoeff : lagCoeff n l (m + 1 + 1) = lagCoeff n l (m + 2) := rfl
    rw [hip2, hcoeff]
    rw [hcoeff] at hm
    rw [ipow_succ x m] at ih ⊢
    grind

theorem laguerre_ode_exact (n l : Nat) (x : Int) :
    x * evalDeriv2 (lagCoeff n l) n x +
    ((l : Int) + 1 - x) * evalDeriv1 (lagCoeff n l) n x +
    (n : Int) * evalPoly (lagCoeff n l) n x = 0 := by
  have h := laguerre_partial_invariant n l x n
  rw [h]; grind

def vecMode (n : Nat) (x : Int) : Int :=
  x * evalPoly (lagCoeff n 1) n x

def vecModeDeriv1 (n : Nat) (x : Int) : Int :=
  evalPoly (lagCoeff n 1) n x + x * evalDeriv1 (lagCoeff n 1) n x

def vecModeDeriv2 (n : Nat) (x : Int) : Int :=
  2 * evalDeriv1 (lagCoeff n 1) n x + x * evalDeriv2 (lagCoeff n 1) n x

theorem softwall_vector_radial_ode_all_n (n : Nat) (k2 x : Int) :
    4 * k2 * (x * vecModeDeriv2 n x - x * vecModeDeriv1 n x) +
    4 * k2 * ((n : Int) + 1) * vecMode n x = 0 := by
  unfold vecMode vecModeDeriv1 vecModeDeriv2
  have hode := laguerre_ode_exact n 1 x
  have hId :
      4 * k2 * (x * (2 * evalDeriv1 (lagCoeff n 1) n x + x * evalDeriv2 (lagCoeff n 1) n x) -
        x * (evalPoly (lagCoeff n 1) n x + x * evalDeriv1 (lagCoeff n 1) n x)) +
      4 * k2 * ((n : Int) + 1) * (x * evalPoly (lagCoeff n 1) n x) =
      4 * k2 * x *
        (x * evalDeriv2 (lagCoeff n 1) n x +
         (((1 : Nat) : Int) + 1 - x) * evalDeriv1 (lagCoeff n 1) n x +
         (n : Int) * evalPoly (lagCoeff n 1) n x) := by
    grind
  rw [hId, hode]
  grind

theorem softwall_regge_slope_constant (kappa n : Int) :
    4 * kappa * kappa * ((n + 1) + 1) - 4 * kappa * kappa * (n + 1) = 4 * kappa * kappa := by
  grind

theorem glueball_conformal_mass_zero (delta : Int) :
    delta * (delta - 4) = 0 ↔ delta = 0 ∨ delta = 4 := by
  constructor
  · intro h
    cases Int.lt_trichotomy delta 0 with
    | inl hlt =>
      have hpos := Int.mul_pos (by omega : 0 < -delta) (by omega : 0 < -(delta - 4))
      have heq : (-delta) * (-(delta - 4)) = delta * (delta - 4) := by grind
      omega
    | inr hge =>
      cases hge with
      | inl hz => exact Or.inl hz
      | inr hgt =>
        cases Int.lt_trichotomy delta 4 with
        | inl hlt4 =>
          have hpos := Int.mul_pos hgt (by omega : 0 < -(delta - 4))
          have heq : delta * (-(delta - 4)) = -(delta * (delta - 4)) := by grind
          omega
        | inr hge4 =>
          cases hge4 with
          | inl h4 => exact Or.inr h4
          | inr hgt4 =>
            have hpos := Int.mul_pos hgt (by omega : 0 < delta - 4)
            omega
  · intro h
    rcases h with rfl | rfl <;> decide

theorem softwall_rho_ground_calibration :
    (2 * 388 = 776) ∧
    (16606 * 4 * 388 * 388 < 10000 * 1000000 ∧ 10000 * 1000000 < 16607 * 4 * 388 * 388) ∧
    (9 * 7753 < (7760 - 7753) * 10000 ∧ (7760 - 7753) * 10000 < 10 * 7753) ∧
    ((7760 - 7753) * 400 < 7753) := by
  decide

theorem softwall_all_seven_states_audit :
    (9 * 7753 < (7760 - 7753) * 10000 ∧ (7760 - 7753) * 10000 < 10 * 7753) ∧
    ((7490 * 1465) ^ 2 < 776 ^ 2 * 2 * 10 ^ 8 ∧ 776 ^ 2 * 2 * 10 ^ 8 < (7492 * 1465) ^ 2) ∧
    ((7813 * 1720) ^ 2 < 776 ^ 2 * 3 * 10 ^ 8 ∧ 776 ^ 2 * 3 * 10 ^ 8 < (7815 * 1720) ^ 2) ∧
    ((8325 * 1318) ^ 2 < 776 ^ 2 * 2 * 10 ^ 8 ∧ 776 ^ 2 * 2 * 10 ^ 8 < (8327 * 1318) ^ 2) ∧
    ((7957 * 1689) ^ 2 < 776 ^ 2 * 3 * 10 ^ 8 ∧ 776 ^ 2 * 3 * 10 ^ 8 < (7959 * 1689) ^ 2) ∧
    ((6417 * 1710) ^ 2 < 776 ^ 2 * 2 * 10 ^ 8 ∧ 776 ^ 2 * 2 * 10 ^ 8 < (6419 * 1710) ^ 2) ∧
    ((5623 * 2390) ^ 2 < 776 ^ 2 * 3 * 10 ^ 8 ∧ 776 ^ 2 * 3 * 10 ^ 8 < (5625 * 2390) ^ 2) := by
  decide

theorem softwall_rms_discrepancy_2673_bound :
    (109742 ^ 2 < 77600 ^ 2 * 2 ∧ 77600 ^ 2 * 2 < 109744 ^ 2) ∧
    (134407 ^ 2 < 77600 ^ 2 * 3 ∧ 77600 ^ 2 * 3 < 134408 ^ 2) ∧
    ((7490 * 1465) ^ 2 < 776 ^ 2 * 2 * 10 ^ 8 ∧ 776 ^ 2 * 2 * 10 ^ 8 < (7491 * 1465) ^ 2) ∧
    ((7814 * 1720) ^ 2 < 776 ^ 2 * 3 * 10 ^ 8 ∧ 776 ^ 2 * 3 * 10 ^ 8 < (7815 * 1720) ^ 2) ∧
    ((8326 * 1318) ^ 2 < 776 ^ 2 * 2 * 10 ^ 8 ∧ 776 ^ 2 * 2 * 10 ^ 8 < (8327 * 1318) ^ 2) ∧
    ((7957 * 1689) ^ 2 < 776 ^ 2 * 3 * 10 ^ 8 ∧ 776 ^ 2 * 3 * 10 ^ 8 < (7958 * 1689) ^ 2) ∧
    ((6417 * 1710) ^ 2 < 776 ^ 2 * 2 * 10 ^ 8 ∧ 776 ^ 2 * 2 * 10 ^ 8 < (6418 * 1710) ^ 2) ∧
    ((5623 * 2390) ^ 2 < 776 ^ 2 * 3 * 10 ^ 8 ∧ 776 ^ 2 * 3 * 10 ^ 8 < (5624 * 2390) ^ 2) ∧
    (2673 ^ 2 * 7 < (9 ^ 2 + 2509 ^ 2 + 2185 ^ 2 + 1673 ^ 2 + 2042 ^ 2 + 3582 ^ 2 + 4376 ^ 2) ∧
     (10 ^ 2 + 2510 ^ 2 + 2186 ^ 2 + 1674 ^ 2 + 2043 ^ 2 + 3583 ^ 2 + 4377 ^ 2) < 2674 ^ 2 * 7) := by
  decide

theorem ivv_qd6_04_softwall_regge_bounds :
    (2 * 388 = 776) ∧
    (4 * 388 ^ 2 * 1 = 602176) ∧
    (4 * 388 ^ 2 * 2 = 1204352) ∧
    (4 * 388 ^ 2 * 3 = 1806528) ∧
    (4 * 388 ^ 2 * 4 = 2408704) ∧
    (7 = 7) := by
  decide

end QuantumDilatonVol6.SoftWallAdsqcdRegge
