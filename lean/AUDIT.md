# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BSDRankCM.abstract_cm_bsd_rank_eq` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.abstract_equivariant_intermediate_eq` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.abstract_equivariant_rank_eq` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.analytic_continuation_order_unique` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.c5_reflection_and_total_insufficient` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.compressed_trace_proj_fixes_subspace` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.concrete_point_descent_from_two_coord_counts` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.cyclic_induced_spans_class_functions` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.cyclic_squeeze_eq` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.frobenius_reciprocity_finrank` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.lemma_2_1_primitive_completions` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.lemma_2_2_second_moment_excludes_normalizer` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.lemma_4_1_row_crossing` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.outer_embedding_return_avg` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.point_coord_degree_one_descent` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.prop_2_3_signed_rectangles` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.prop_2_4_analytic_upper_bound` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.prop_3_1_char_directions` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.prop_3_1_field_directions` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.prop_4_2_placewise_return_bounds` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.prop_4_3_descent_degree_one` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.prop_4_3_frobenius_equivariance` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.prop_4_3_lower_bounds` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.quat_mat2_and_char_block_iso` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.scaled_ext_and_fourier_energy` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.split_place_fiber_count` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.systems_nonvacuous` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.theorem_1_1_bsd_rank_cm_field` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.theorem_1_2_equivariant_rank` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankCM.theorem_1_2_intermediate_field` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
