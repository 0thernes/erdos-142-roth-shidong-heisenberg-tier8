/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Machine-Checked Axiom Audit for the Erdős #142 Seven-Pillar Sovereign Frontier Suite.
Every exported headline theorem across all 7 Pillars and `Solution` must depend strictly
on a subset of `[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms).
-/

import Solution

-- Pillar 1: Zero-Mathlib Roth (1953) over ℤ & All-p Kelley–Meka Sifting
#print axioms RothFrontier.RothIntegers1953.roth_1953_large_fourier_mode
#print axioms RothFrontier.RothIntegers1953.roth_1953_density_increment
#print axioms RothFrontier.RothIntegers1953.roth_1953_integers_effective
#print axioms RothFrontier.RothIntegers1953.kelley_meka_spectral_positivity_all_p
#print axioms RothFrontier.RothIntegers1953.kelley_meka_conv_le_autocorr_all_p
#print axioms RothFrontier.RothIntegers1953.kelley_meka_sifting_dense_fiber

-- Pillar 2: Shi–Dong (2026) Quartic ABBA Coloring & Erdős #160 Cyclic Records
#print axioms RothFrontier.ShiDongErdos160.shi_dong_2026_fp4_abba_p_colors
#print axioms RothFrontier.ShiDongErdos160.shi_dong_2026_int_p4_abba_125p_colors
#print axioms RothFrontier.ShiDongErdos160.behrend_3bucket_5pattern_free
#print axioms RothFrontier.ShiDongErdos160.aabb_abab_base13_sphere_obstruction
#print axioms RothFrontier.ShiDongErdos160.erdos160_cyclic_29_8_all_t
#print axioms RothFrontier.ShiDongErdos160.erdos160_cyclic_31_8_all_t

-- Pillar 3: Zero-Log Pure-Nat Shannon Entropy & GGMT Marton PFR Core on 𝔽₂ⁿ
#print axioms RothFrontier.MartonPFREntropicF2.nat_gibbs_kl_nonneg
#print axioms RothFrontier.MartonPFREntropicF2.shannon_subadditivity
#print axioms RothFrontier.MartonPFREntropicF2.shannon_strong_submodularity
#print axioms RothFrontier.MartonPFREntropicF2.shannon_data_processing
#print axioms RothFrontier.MartonPFREntropicF2.ruzsa_entropy_dist_nonneg_f2
#print axioms RothFrontier.MartonPFREntropicF2.ruzsa_entropy_triangle_f2
#print axioms RothFrontier.MartonPFREntropicF2.ggmt_marton_4var_submodularity_f2
#print axioms RothFrontier.MartonPFREntropicF2.marton_comb_to_entropic_bridge
#print axioms RothFrontier.MartonPFREntropicF2.marton_f2_zero_doubling_coset
#print axioms RothFrontier.MartonPFREntropicF2.marton_f2_freiman_three_halves_subgroup

-- Pillar 4: Universal Non-Abelian Heisenberg Pencil, Exact Heis₃(𝔽₅) = 25, Phase Inversion, 𝔽₇² = 10, Heis₃(𝔽₇) ∈ [49, 66]
#print axioms RothFrontier.Heisenberg.heis_prog_pencil_upper_all_odd_prime
#print axioms RothFrontier.Heisenberg.heis_prog_lower_p_sq_all_odd_prime
#print axioms RothFrontier.Heisenberg.heis3_f5_prog_exact_25
#print axioms RothFrontier.Heisenberg.heis3_f5_eq_le_24_phase_inversion
#print axioms RothFrontier.Heisenberg.plane7_r3_exact_10
#print axioms RothFrontier.Heisenberg.heis3_f7_prog_bracket_49_to_66

-- Pillar 5: Sharpened All-Tier Rankin Dominance, Tier-9 & Tier-10 Sweeps (1,022 lengths), D=128/256 Half-Spaces
#print axioms RothFrontier.Tier9Rankin.prod5Sharp_certified_dominance
#print axioms RothFrontier.Tier9Rankin.tier9_all_256_lengths_beat_rankin_and_obryant
#print axioms RothFrontier.Tier9Rankin.tier10_all_512_lengths_beat_rankin_and_obryant
#print axioms RothFrontier.Tier9Rankin.rankin_all_tiers_ge_6_sharpened_infinite_dominance
#print axioms RothFrontier.Tier9Rankin.tier9_d128_and_tier10_d256_separating_halfspaces

-- Pillar 6: Fifteen Exact Saturation Closures & Strict Phase Jumps s₃(17)=5<6=s₃(18), s₄(16)=7<8=s₄(17)
#print axioms RothFrontier.ExactSaturation.sat_k3_n17_exact
#print axioms RothFrontier.ExactSaturation.sat_k3_n18_exact
#print axioms RothFrontier.ExactSaturation.sat_k3_n19_exact
#print axioms RothFrontier.ExactSaturation.sat_k3_n20_exact
#print axioms RothFrontier.ExactSaturation.sat_k3_n21_exact
#print axioms RothFrontier.ExactSaturation.sat_k3_n22_exact
#print axioms RothFrontier.ExactSaturation.sat_k3_n23_exact
#print axioms RothFrontier.ExactSaturation.sat_k3_n24_exact
#print axioms RothFrontier.ExactSaturation.sat_k4_n15_exact
#print axioms RothFrontier.ExactSaturation.sat_k4_n16_exact
#print axioms RothFrontier.ExactSaturation.sat_k4_n17_exact
#print axioms RothFrontier.ExactSaturation.sat_k4_n18_exact
#print axioms RothFrontier.ExactSaturation.sat_k4_n19_exact
#print axioms RothFrontier.ExactSaturation.sat_k4_n20_exact
#print axioms RothFrontier.ExactSaturation.sat_k4_n21_exact
#print axioms RothFrontier.ExactSaturation.exact_saturation_phase_jumps_master

-- Pillar 7: Thirteen Exact Paley–Sárközy Closures (557..701, ω(P₆₁₃)=12) & Nine D=8 Shannon Records (C₈₅..C₁₀₁)
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_557_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_569_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_577_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_593_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_601_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_613_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_617_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_641_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_653_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_661_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_673_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_677_exact
#print axioms RothFrontier.Paley701Shannon.paley_sarkozy_701_exact
#print axioms RothFrontier.Paley701Shannon.c85_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.c87_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.c89_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.c91_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.c93_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.c95_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.c97_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.c99_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.c101_shannon_d8_record
#print axioms RothFrontier.Paley701Shannon.pillar7_paley701_and_shannon_c101_master

-- Master Palomar Solution Conjunction
#print axioms Solution.solve_all_seven_pillars
