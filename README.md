# Quantum Dilaton Special Series Vol. VI - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0.0 (QdVol6Core + QdVol6Audit) 100% standalone formal verification archive for Quantum Dilaton Special Series - Volume VI (Two-Loop Asymptotic Freedom, Wilson-Loop Diagnostics, and Soft-Wall AdS/QCD Spectroscopy of the SU(3) Deconfinement Crossover, v1.2-Dilaton-Audited):

- Preprint DOI: 10.5281/zenodo.24852272
- Companion Software DOI: 10.5281/zenodo.24857356
- Archive Role: 100% standalone Lean 4.36.0 verification repository (zero cross-volume dependencies).
- Kernel Audit: 64 / 64 audited QuantumDilatonVol6 theorems (KERNEL_ONLY, 0 sorry, 0 SAT_LRAT_CERT, 0 native_decide).

## Modules

- QdVol6Core.TwoLoopRunningAndCornell (IVV-QD6-01, IVV-QD6-02): cf_su3_exact (C_F = 4/3), beta0_beta1_exact_su3, flavor-threshold boundaries (n_f <= 16, n_f >= 9, active n_f in {3..6}), full Lemma 2.1 two-loop scheme invariance with c_1 and c_2 up to O(alpha_s^4), beta_1/beta_0^2 <= 64/81, Taylor bounds on e and 2*e^(-3/2) < 0.4463, abstract monotonicity/positivity on L > 1, Machin pi and ln 2 bounds, first-principles Taylor/atanh certification alpha_s^(5)(M_Z) in (0.11685, 0.11695), Proposition 2.2 Cornell quadratic factorization & uniqueness, avoided crossing gap, Sommer unit bridge, and ivv_qd6_01_02_running_and_cornell_bounds (r_0 = 0.4767 fm, r_break = 1.2554 fm).
- QdVol6Core.WilsonCreutzAndQgp (IVV-QD6-02, IVV-QD6-03): Sharp SU(3) trace bounds [-1/2, 1] and Wilson action density bounds [0, 3/2] with I_3 and Z_3 saturation witnesses, Corollary 3.1 Creutz perimeter/corner cancellation (constants and arbitrary separable f(R)+g(T)), strict area-law growth, lattice beta = 5.7 coupling and Taylor-certified <P>_model in (0.57895, 0.57905) and chi_model in (0.463925, 0.463935), monotonic T_c(mu_B), logistic proxy properties, exact T_c probes (156.5, 155.51, 138.72, 103.505 MeV), and Taylor-certified ivv_qd6_03_lattice_and_qgp_probe_certified (f_deconf = 0.9901).
- QdVol6Core.SoftWallAdsqcdRegge (IVV-QD6-04): Theorem 4.1 Liouville normal-form friction cancellation, l = 1 centrifugal barrier, Mathlib-free Pascal absorption & Laguerre recurrence, full inductive proof of the generalized Laguerre ODE for all n, l in Nat, soft-wall bulk vector radial ODE m_{n,1}^2 = 4*kappa^2*(n+1) for all n in Nat, constant Regge spacing, glueball conformal mass Delta*(Delta-4)=0, rho(770) calibration (m_rho = 776.0 MeV, +0.09% vs PDG, alpha' = 1.6606 GeV^-2), full 7-state audit, certified RMS discrepancy in (26.72%, 26.74%) -> 26.73%, and ivv_qd6_04_softwall_regge_bounds.
- QdVol6Audit (qd_vol6_audit): Lake executable classifying all QuantumDilatonVol6 theorems dynamically via Lean.collectAxioms into generated/proof-manifest.json.

## Formal Scope (Strict Scope Boundary)

- Proven in Mathlib-Free Lean 4.36.0 (KERNEL_ONLY): Two-loop beta-function scheme invariance (c_1, c_2), active-flavor bounds, Machin/Taylor certification of alpha_s(M_Z) = 0.1169, Cornell root uniqueness & avoided crossing gap, Sommer unit bridge (r_0 = 0.4767 fm, r_break = 1.2554 fm), sharp SU(3) trace range [-1/2, 1], Creutz perimeter/corner cancellation, Taylor-certified beta = 5.7 model observables (<P> = 0.5790, chi = 0.46393), monotonic T_c(mu_B) and logistic probe f_deconf = 0.9901, generalized Laguerre ODE & vector trajectory m_{n,1}^2 = 4*kappa^2*(n+1) for all n in Nat, and the 7-state minimal soft-wall PDG/lattice RMS audit (26.73%).
- Outside Lean Scope (Verified Classically & Numerically): Continuous RG ODE integration, 64-step IEEE-754 threshold bisection across (m_c, m_b, m_t), continuous L^2(R_+) Sturm-Liouville completeness and higher-spin/glueball bulk derivations, non-perturbative 4D SU(3) Monte Carlo sampling, and phenomenological CEP curves beyond the small-mu_B Taylor regime (verify_vol6.py and Dilaton Studio TypeScript core, 4/4 IVV-QD6 gates PASS).
- OPSEC / IP Governance: Public CC-BY-4.0 formal verification artifacts only; proprietary production applets and internal scripts remain excluded.

## Build & Verify

    lake build && lake exe qd_vol6_audit
# QD-Special-Vol6-Lean-Verification-Final
