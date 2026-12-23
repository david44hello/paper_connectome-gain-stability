# Kernel axiom audit

Lean reported dependencies for 39 distinct declarations in 39 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ConnectomeGain.cor1_pencil_certificate` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.exists_solution` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.sec3_unsigned_upper_bound` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_1_dale_invariance` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_1_example` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_1_sandwich` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_2_scale` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_3_equiv` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_3_ges` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_4a_linear_incremental` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_4b_nonlinear_incremental` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_cholesky_exact` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_clarke_full` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_clarke_subgradient` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_float_certificate` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_ritz` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_6_floor` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_6_no_gas` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_6_witness` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_1_chi` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_cycles` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_dale_chi` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_dale_cycle` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_reducible` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_wielandt` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_3a_heterogeneous_example` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_3a_static` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_3b_classes` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_1_alpha_differentiable` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_1_alpha_frechet` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_1_sensitivity` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_2_sparse` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_3a_destabilization` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_3a_radius` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_3b_rank_k` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm4_1_modular` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm4_2a_steady` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm4_2b_dynamic` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGainTarget.connectome_gain_stability_theorems` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
