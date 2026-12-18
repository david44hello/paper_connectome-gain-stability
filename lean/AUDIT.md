# Kernel axiom audit

Lean reported dependencies for 37 distinct declarations in 37 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ConnectomeGain.cor1_pencil_certificate` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.sec3_unsigned_upper_bound` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_1_dale_invariance` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_1_example` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_1_sandwich` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_2_scale` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_3_equiv` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_3_ges` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_4a_linear_incremental` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_4b_nonlinear_incremental` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_cholesky_exact` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_clarke_full` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_clarke_subgradient` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_float_certificate` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_5_ritz` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_6_floor` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_6_no_gas` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm1_6_witness` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_1_chi` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_cycles` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_dale_chi` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_dale_cycle` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_reducible` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_2_wielandt` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_3a_heterogeneous_example` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_3a_static` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm2_3b_classes` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_1_alpha_differentiable` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_1_alpha_frechet` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_1_sensitivity` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_2_sparse` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_3a_destabilization` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_3a_radius` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm3_3b_rank_k` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm4_1_modular` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm4_2a_steady` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConnectomeGain.thm4_2b_dynamic` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
