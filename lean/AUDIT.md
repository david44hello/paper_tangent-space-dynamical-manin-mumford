# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 19.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `TangentDMM.eq7_rigidity` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.lemma_5_1` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.lemma_5_1_invariant` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.lemma_5_1_quotient` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.lemma_5_1_separation` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec1_local_model_low` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec1_local_model_order_e` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec1_local_model_rotation` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_b_permutes` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_coprime` | 11 | `Quot.sound`, `propext` |
| `TangentDMM.sec2_diagonal_wanders` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_eq3_graph` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_fixed_order` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_kernel_card` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_norm_seven` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_not_root_of_unity` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_slopes_distinct` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_torsion_unramified` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec2_zeta_pins` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec3_1_one_coordinate` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec4_2_homogeneous_eq` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec4_2_root_of_unity` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec4_2_stabilizer_le_six` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec4_dense_persistent_minor` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec4_persistent_minor` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec5_3_dim_eq` | 42 | `Quot.sound`, `propext` |
| `TangentDMM.sec6_conductor` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec6_cusp_orders` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec6_eq8_preserves` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.sec6_invertible` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.thmA_jets` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `TangentDMM.thmB_order_six_rigidity` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
