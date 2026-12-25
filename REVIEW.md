# 原稿與 Lean 的語義對照

這份對照審查的是交接包 C1～C8 的共用解析理論。主稿以[修訂 TeX](manuscript/C1-C8-revised.tex) 行號及式號定位，教學稿只採第 1 至 17 頁。各列的 Lean 名稱可在[定理表](C1_C8_THEOREM_MAP.md)查到來源檔、匯入與公理結果。[coverage.json](coverage.json) 保存同一組可執行的核對清單。

## 讀法

- `reviewed` 表示已對照該段的數學陳述、量詞及下述等價證法。驗收器核對每組引用的定理是否存在、是否列入逐項公理檢查，並遍歷所有本地定理。自然語言原稿的解讀由本文件說明，Lean 的信任範圍止於已寫下的型別。
- 原稿的 R 在一般模型是二倍面積。三個力源依 CA、AB、BC 排列，與按對頂點編號的版本只差排列。角度循環起算點可以改變。所有曲線的保證都針對同一固定手性。
- 參考稿《Atlas》第 3 節令底邊為 1，另把路線除以高。一般三角形稿以底邊 d、高 h 換算。原尺度的二倍面積為 dh，法向除以 d，路線除以 h，三支撐和因此除以 dh，門檻為 1。相似換算用 `similar_R`、`similar_normals`、`similar_m`、`scale_score`。沒有引用兩份參考稿的路形分類或候選表。

## 分章索引

共 18 組、298 個相異定理。開啟檔案後可依短名搜尋，完整名稱見 [coverage.json](coverage.json)。另見[逐項處置與獨立複審](REVISION.md)。

### C1　(3.1)–(3.5)

TeX 39–79，教學稿第 1–2 頁。

- [`orient`](Bellman/Triangle/Basic.lean)、[`sides`](Bellman/Triangle/Basic.lean)、[`balance`](Bellman/Triangle/Basic.lean)、[`normal_span`](Bellman/Triangle/Sharp.lean)、[`sum_normals`](Bellman/Triangle/Diameter.lean)、[`inside`](Bellman/Triangle/Basic.lean)
- [`closed`](Bellman/Triangle/Basic.lean)、[`matrix_poses`](Bellman/Triangle/Diameter.lean)、[`moving`](Bellman/Triangle/Escape.lean)、[`support_attained`](Bellman/SO2/Model.lean)、[`support_cont`](Bellman/Triangle/Escape.lean)、[`hull`](Bellman/Triangle/Escape.lean)
- [`solve`](Bellman/Triangle/Basic.lean)、[`eliminate`](Bellman/Triangle/Basic.lean)、[`criterion`](Bellman/Triangle/Escape.lean)、[`escape_curve`](Bellman/Triangle/Escape.lean)、[`similar_E`](Bellman/Triangle/ForestSimilarity.lean)、[`compact_plane_hull`](Bellman/Analysis/CompactHull.lean)
- [`balanced_span_iff`](Bellman/Analysis/CompactHull.lean)、[`placement_interior`](Bellman/Analysis/StrictPartitions.lean)

### C2　(3.6)–(3.7)

TeX 80–130，教學稿第 3–4 頁。

- [`continuous_initial`](Bellman/Analysis/Variation.lean)、[`initial_variation_add`](Bellman/Analysis/Reparam.lean)、[`lsc_length`](Bellman/Analysis/Variation.lean)、[`arc_parameter`](Bellman/Analysis/ArcParameter.lean)、[`compact_normalized`](Bellman/Analysis/Compact.lean)、[`maximum`](Bellman/Triangle/Maximum.lean)
- [`existence`](Bellman/Triangle/Existence.lean)、[`continuous_D`](Bellman/Triangle/Maximum.lean)、[`continuous_E`](Bellman/Triangle/Existence.lean)、[`optimal_subsequence`](Bellman/Triangle/OptimalLimit.lean)、[`glue`](Bellman/Triangle/Existence.lean)、[`strip`](Bellman/Specialization/Width.lean)
- [`angle_cost_bound`](Bellman/Specialization/UniformCost.lean)、[`angleScore_lipschitz`](Bellman/Specialization/ClosedAngle.lean)、[`strip_limit`](Bellman/Specialization/Limit.lean)、[`limit`](Bellman/Specialization/Limit.lean)、[`asymptotic`](Bellman/Specialization/Limit.lean)、[`circle_lower_bound`](Bellman/Analysis/CircleBound.lean)
- [`circle_score`](Bellman/Analysis/CircleBound.lean)、[`unitCircumference_length`](Bellman/Analysis/CircleBound.lean)、[`unitCircumference_support`](Bellman/Analysis/CircleBound.lean)、[`matched_phi`](Bellman/Analysis/MatchedNormals.lean)、[`matched_score`](Bellman/Analysis/MatchedNormals.lean)、[`matched_stability`](Bellman/Analysis/MatchedNormals.lean)
- [`any_maximizer_limit`](Bellman/Analysis/OrderedOptimal.lean)、[`continuous_discrepancy`](Bellman/Analysis/OrderedOptimal.lean)、[`glue_endpoint`](Bellman/Analysis/OrderedOptimal.lean)、[`ordered_normalization`](Bellman/Analysis/OrderedOptimal.lean)、[`ordered_optimal_subsequence`](Bellman/Analysis/OrderedOptimal.lean)、[`orient_continuous_family`](Bellman/Analysis/OrderedOptimal.lean)
- [`rescale_maximizer`](Bellman/Analysis/OrderedOptimal.lean)、[`tendsto_E_of_discrepancy`](Bellman/Analysis/OrderedOptimal.lean)、[`length_strict_partitions`](Bellman/Analysis/StrictPartitions.lean)、[`reverse_curve`](Bellman/Analysis/StrictPartitions.lean)、[`matrix_placements`](Bellman/Analysis/StrictPartitions.lean)、[`scale_to_threshold_one`](Bellman/Analysis/StrictPartitions.lean)
- [`angle_cost_chord`](Bellman/Specialization/AngleChord.lean)、[`angle_cost_sine`](Bellman/Specialization/AngleChord.lean)、[`angle_parameters`](Bellman/Specialization/AngleChord.lean)、[`chord_identity`](Bellman/Specialization/AngleChord.lean)、[`angleScore_sine`](Bellman/Specialization/ThinConstants.lean)、[`angle_circle_bound`](Bellman/Specialization/ThinConstants.lean)
- [`arcsin_sqrt_asymptotic`](Bellman/Specialization/ThinConstants.lean)、[`arcsin_sqrt_bound`](Bellman/Specialization/ThinConstants.lean)、[`closed_angle_maximum`](Bellman/Specialization/ThinConstants.lean)、[`closed_angle_minimum`](Bellman/Specialization/ThinConstants.lean)、[`closed_score_sine`](Bellman/Specialization/ThinConstants.lean)、[`closed_strip_limit`](Bellman/Specialization/ThinConstants.lean)
- [`oldScore_zero`](Bellman/Specialization/ThinConstants.lean)、[`reciprocal_bound`](Bellman/Specialization/ThinConstants.lean)、[`threshold_asymptotic`](Bellman/Specialization/ThinConstants.lean)、[`threshold_error`](Bellman/Specialization/ThinConstants.lean)、[`value_continuousOn`](Bellman/Specialization/ThinConstants.lean)、[`width_circle_bound`](Bellman/Specialization/ThinConstants.lean)

### C3　有限凸包與兩端刪除

TeX 131–150，教學稿第 5 頁。

- [`shortest_boundary_route`](Bellman/Geometry/Traversal.lean)、[`shortest_extreme_remainder_one_side`](Bellman/SO2/ExtremeChords.lean)、[`exists_cyclic_shortest_extreme_traversal`](Bellman/SO2/FiniteBoundary.lean)、[`cyclic_endRemoval_of_shortest`](Bellman/SO2/GeometricBoundaryOrder.lean)、[`distinctEndOrders_length`](Bellman/Geometry/Counting.lean)、[`distinctEndOrders_nodup`](Bellman/Geometry/Counting.lean)
- [`distinctEndOrders_sound`](Bellman/Geometry/Counting.lean)、[`distinctEndOrders_complete`](Bellman/Geometry/Counting.lean)、[`disjoint_nonadjacent`](Bellman/Geometry/Bridges.lean)、[`alternating_interior_crossing`](Bellman/Geometry/FirstArrival.lean)、[`extreme_chord_hit`](Bellman/Geometry/FirstArrival.lean)、[`firstVisits_order`](Bellman/Geometry/FirstArrival.lean)
- [`firstVisits_sublist`](Bellman/Geometry/FirstArrival.lean)、[`first_extreme_traversal`](Bellman/Geometry/FirstArrival.lean)、[`mem_firstVisits`](Bellman/Geometry/FirstArrival.lean)

### C4　平行支撐與鏈序

TeX 151–168，教學稿第 6 頁。

- [`width_of_det`](Bellman/Geometry/Traversal.lean)、[`interleaved_of_width`](Bellman/Geometry/Traversal.lean)、[`chainLength_reverse`](Bellman/SO2/Crossing.lean)、[`chain_time_of_sublist`](Bellman/Geometry/ChainTimes.lean)、[`chain_time_left_of_sublist`](Bellman/Geometry/ChainTimes.lean)、[`witness_arc`](Bellman/Triangle/ClosedMarks.lean)
- [`supporting_face_segment`](Bellman/Geometry/Bridges.lean)、[`horizontal_chains`](Bellman/Geometry/HorizontalChains.lean)、[`top_successor`](Bellman/Geometry/HorizontalChains.lean)、[`adjacent_normal_cone`](Bellman/Geometry/NormalCone.lean)、[`lift_normal`](Bellman/Geometry/NormalCone.lean)、[`forward_face_arc`](Bellman/Geometry/OrderedTransition.lean)
- [`ordered_transition`](Bellman/Geometry/OrderedTransition.lean)、[`same_angle_transition`](Bellman/Geometry/OrderedTransition.lean)、[`rotated_length`](Bellman/Geometry/SupportFrame.lean)、[`support_frame`](Bellman/Geometry/SupportFrame.lean)、[`support_gap`](Bellman/Geometry/SupportFrame.lean)

### C4.1　標記塊與插入

TeX 180–212，教學稿第 7 頁。

- [`compact_face_force_split`](Bellman/Geometry/FaceSplit.lean)、[`coherent_closed_marks`](Bellman/Triangle/ClosedMarks.lean)、[`interleave`](Bellman/Geometry/Interleave.lean)、[`monotone_endpoint_choice`](Bellman/Triangle/MarkProjection.lean)、[`endpoint_choice_compatible`](Bellman/Triangle/MarkProjection.lean)、[`cyclic_whole_block_prefix`](Bellman/Triangle/MarkProjection.lean)
- [`expanded_time_sorted`](Bellman/Triangle/MarkProjection.lean)、[`weak_window_order`](Bellman/Triangle/AngularSplit.lean)、[`angular_split`](Bellman/Triangle/AngularSplit.lean)、[`adjacent_face`](Bellman/Triangle/AdjacentFace.lean)、[`open_cone`](Bellman/Triangle/AdjacentFace.lean)、[`same_vertex_slot`](Bellman/Triangle/ClosedMarks.lean)
- [`cut_at_vertex`](Bellman/Geometry/Bridges.lean)、[`insertion_barrier`](Bellman/Geometry/Bridges.lean)、[`two_table_scan`](Bellman/Geometry/Bridges.lean)、[`initial_scan`](Bellman/Geometry/InitialScan.lean)

### C4.2　退化凸包

TeX 169–179，教學稿第 6、17 頁。

- [`longest`](Bellman/Triangle/Diameter.lean)、[`dist_le`](Bellman/Triangle/Diameter.lean)、[`strict_dist`](Bellman/Triangle/Diameter.lean)、[`segment_score`](Bellman/Triangle/Diameter.lean)、[`point`](Bellman/Triangle/Diameter.lean)、[`degenerate_curve`](Bellman/Geometry/DegenerateCurve.lean)
- [`degenerate_hull`](Bellman/Geometry/DegenerateCurve.lean)

### C5　(3.8)

TeX 213–241，教學稿第 8–9 頁。

- [`balanced_work_le`](Bellman/SO2/Polygonal.lean)、[`edgeWork_eq`](Bellman/SO2/Polygonal.lean)、[`true_step_work`](Bellman/Analysis/ExactLength.lean)、[`finite_direction_bound`](Bellman/Calibration/Forces.lean)、[`atomic_integral`](Bellman/Calibration/AtomicIntegral.lean)、[`assigned_measure_bound`](Bellman/Calibration/Assignment.lean)
- [`certified_bound`](Bellman/Triangle/Certified.lean)、[`atomic_lower`](Bellman/Triangle/Atomic.lean)、[`split_atom`](Bellman/Calibration/SplitAtom.lean)、[`extend_circle`](Bellman/Triangle/CircleAllocation.lean)、[`circle_measures`](Bellman/Triangle/CircleAllocation.lean)、[`measurable_retract`](Bellman/Triangle/CircleAllocation.lean)
- [`assigned_tail_work`](Bellman/Triangle/DiscreteWork.lean)、[`finite_tail_work`](Bellman/Triangle/DiscreteWork.lean)、[`sharp_strict_step`](Bellman/Triangle/DiscreteWork.lean)、[`virtual_discrete_sharp`](Bellman/Triangle/DiscreteWork.lean)、[`profile_identity`](Bellman/Triangle/ProfileWork.lean)

### C5.1　共同權重

TeX 242–260，教學稿第 10 頁。

- [`measurableSet_firstWin`](Bellman/Calibration/Contacts.lean)、[`exists_unique_firstWin`](Bellman/Calibration/Contacts.lean)、[`surviving_nonempty_iff`](Bellman/Calibration/Cuts.lean)、[`mem_feasibleFrom_iff`](Bellman/Calibration/WeightStates.lean)、[`feasible_merge`](Bellman/Calibration/WeightStates.lean)、[`canonicalBits_eq`](Bellman/Calibration/MaskCode.lean)
- [`canonicalBits_zero`](Bellman/Calibration/MaskCode.lean)、[`canonicalBits_force`](Bellman/Calibration/MaskCode.lean)、[`maskTest_complement`](Bellman/Calibration/WeightStates.lean)

### C6　連續輪廓

TeX 261–275，教學稿第 11 頁。

- [`measurable_lifted_ray`](Bellman/Triangle/Pushforward.lean)、[`profile_load`](Bellman/Triangle/Pushforward.lean)、[`profile_split`](Bellman/Triangle/Profile.lean)、[`angular_tail`](Bellman/Triangle/ProfileChord.lean)、[`source_chord`](Bellman/Triangle/SourceChord.lean)、[`source_chord_at`](Bellman/Triangle/SourceChord.lean)
- [`profile_work`](Bellman/Triangle/ProfileWork.lean)、[`profile_bound`](Bellman/Triangle/ProfileCertificate.lean)、[`profile_lower`](Bellman/Triangle/ProfileCertificate.lean)、[`directed_iff`](Bellman/Triangle/Directed.lean)、[`value`](Bellman/Triangle/Directed.lean)、[`total`](Bellman/Triangle/Directed.lean)
- [`rebase_chord`](Bellman/Triangle/Directed.lean)、[`separated_integral`](Bellman/Triangle/Profile.lean)、[`source_geometry`](Bellman/Triangle/SourceChord.lean)、[`split_origin`](Bellman/Triangle/Origin.lean)、[`split_rebase`](Bellman/Triangle/Origin.lean)

### C6.1　切口、遮罩、份額

TeX 300–340，教學稿第 12 頁。

- [`fixed_mask`](Bellman/Triangle/FixedMask.lean)、[`gap_mask`](Bellman/Calibration/GapCuts.lean)、[`gap_mask_complement`](Bellman/Calibration/GapCuts.lean)、[`cutValue_erase`](Bellman/Calibration/CutEnvelope.lean)、[`merged_envelope`](Bellman/Calibration/CutEnvelope.lean)、[`envelope_chord`](Bellman/Calibration/CutEnvelope.lean)
- [`same_ray_share`](Bellman/Calibration/CutEnvelope.lean)、[`common_atom_fraction`](Bellman/Calibration/OrderedCuts.lean)、[`independent_pair_bound`](Bellman/Calibration/Independent.lean)、[`circular_force_complement`](Bellman/Calibration/OrderedCuts.lean)、[`fixed_envelope`](Bellman/Triangle/GapEnvelope.lean)、[`prefix_key`](Bellman/Triangle/GapEnvelope.lean)
- [`code_balance`](Bellman/Triangle/GapEnvelope.lean)、[`maskKey_complement`](Bellman/Triangle/GapEnvelope.lean)、[`angular_tail_fixed`](Bellman/Triangle/ProfileChord.lean)、[`source_chord_fixed`](Bellman/Triangle/SourceChord.lean)

### C6.2　弧弦界

TeX 276–280、323–334，教學稿第 13 頁。

- [`angular_integral`](Bellman/Calibration/ArcIntegral.lean)、[`hull_distance`](Bellman/Triangle/Sagitta.lean)、[`placed_sagitta_max`](Bellman/Triangle/PlacedArc.lean)、[`placed_two_arc_bound`](Bellman/Triangle/PlacedArc.lean)、[`envelope_difference`](Bellman/Triangle/Origin.lean)

### C6.3　有限方向極限

TeX 281–289，教學稿第 14 頁。

- [`grid_mass`](Bellman/Triangle/Grid.lean)、[`mesh_total`](Bellman/Triangle/MeshTotal.lean)、[`mesh_prefix`](Bellman/Triangle/Mesh.lean)、[`exists_protected_finite_witness`](Bellman/Triangle/ProtectedCertificate.lean)、[`protected_atom_average`](Bellman/Triangle/ProtectedFinite.lean)、[`finite_atomic_tail`](Bellman/Triangle/AtomTail.lean)
- [`protected_windows`](Bellman/Triangle/WindowTail.lean)、[`uniform_circle_cuts`](Bellman/Triangle/CircleCuts.lean)、[`finite_limit`](Bellman/Triangle/GridLimit.lean)、[`grid_limit_lower`](Bellman/Triangle/GridLimit.lean)、[`connected`](Bellman/Triangle/AngularGrid.lean)、[`between`](Bellman/Triangle/AngularGrid.lean)
- [`cut`](Bellman/Triangle/AngularGrid.lean)、[`symm`](Bellman/Triangle/AngularGrid.lean)、[`window_preserves`](Bellman/Triangle/AngularGrid.lean)、[`window_width`](Bellman/Triangle/AngularGrid.lean)、[`angular_grid`](Bellman/Triangle/AngularRepresentatives.lean)、[`window_contacts`](Bellman/Triangle/AngularRepresentatives.lean)
- [`window_representatives`](Bellman/Triangle/AngularRepresentatives.lean)、[`contacts`](Bellman/Triangle/ArcWindow.lean)、[`unique_support`](Bellman/Triangle/ArcWindow.lean)、[`angleDistance_rotate`](Bellman/Triangle/ArcWindow.lean)、[`arc_sign`](Bellman/Triangle/ArcWindow.lean)、[`moving_arc_windows`](Bellman/Triangle/ArcWindow.lean)
- [`all_atoms_grid`](Bellman/Triangle/AtomicMesh.lean)、[`finite_protection`](Bellman/Triangle/AtomicMesh.lean)、[`no_finite_support_all_atoms`](Bellman/Triangle/AtomicMesh.lean)、[`crossing_cell`](Bellman/Triangle/CutApprox.lean)、[`moving_circle_cuts`](Bellman/Triangle/CutApprox.lean)、[`splitCut_error`](Bellman/Triangle/CutApprox.lean)
- [`two_splitCut_error`](Bellman/Triangle/CutApprox.lean)

### C6.4　(3.9)

TeX 290–299，教學稿第 14 頁。

- [`discrete_sharp`](Bellman/Calibration/DiscreteSharp.lean)、[`arc_absolute_continuity`](Bellman/Analysis/Absolute.lean)、[`arc_speed`](Bellman/Triangle/ArcWork.lean)、[`arc_work`](Bellman/Triangle/ArcWork.lean)、[`tail_endpoints`](Bellman/Triangle/FirstContact.lean)、[`first_contact`](Bellman/Triangle/FirstContact.lean)
- [`source_law`](Bellman/Triangle/JointLaw.lean)、[`contact_length`](Bellman/Triangle/ContactLength.lean)、[`joint_equality`](Bellman/Triangle/JointEquality.lean)、[`contactPlan_equality`](Bellman/Triangle/ContactPlan.lean)、[`arc_candidate_upper`](Bellman/Triangle/ArcCandidate.lean)、[`joint_work_length`](Bellman/Triangle/ArcCandidate.lean)
- [`timeLoad_integrable`](Bellman/Triangle/ArcCandidate.lean)、[`joint_work`](Bellman/Triangle/TimeMeasure.lean)、[`source_time_data`](Bellman/Triangle/TimeMeasure.lean)、[`timeLoad_apply`](Bellman/Triangle/TimeMeasure.lean)、[`timeLoad_balance`](Bellman/Triangle/TimeMeasure.lean)、[`timeLoad_tail`](Bellman/Triangle/TimeMeasure.lean)
- [`timeLoad_tails_ae`](Bellman/Triangle/TimeMeasure.lean)、[`timeLoad_variation`](Bellman/Triangle/TimeMeasure.lean)

### C7　(3.10)

TeX 341–351，教學稿第 15 頁。

- [`finite_check`](Bellman/Certification/Finite.lean)、[`interpolate`](Bellman/Certification/Angular.lean)、[`weights`](Bellman/Certification/Angular.lean)、[`angular_escape`](Bellman/Certification/Angular.lean)、[`arc_support`](Bellman/Certification/Phases.lean)、[`finite_phase_check`](Bellman/Certification/Stationary.lean)
- [`finite_sinusoid_ties`](Bellman/Certification/Stationary.lean)、[`mixed_escape`](Bellman/Certification/MixedEscape.lean)、[`arc_endpoints`](Bellman/Certification/ArcCases.lean)、[`arc_support_cases`](Bellman/Certification/ArcCases.lean)、[`weights_sum`](Bellman/Certification/ArcCases.lean)、[`finite_windows`](Bellman/Certification/FiniteWindows.lean)
- [`window_closed_support`](Bellman/Certification/FiniteWindows.lean)

### C7.root　參數根盒

TeX 352–358，教學稿第 16 頁。

- [`weighted_existsUnique`](Bellman/Certification/WeightedBox.lean)、[`weighted_eq_of_roots`](Bellman/Certification/WeightedBox.lean)、[`common_contraction`](Bellman/Certification/Angular.lean)、[`cover_roots`](Bellman/Certification/Angular.lean)、[`glue`](Bellman/Triangle/Existence.lean)

### C8　(3.11)

TeX 359–384，教學稿第 17 頁。

- [`polygon_length`](Bellman/Analysis/ExactLength.lean)、[`interpolant_length_le`](Bellman/Analysis/Polygon.lean)、[`interpolant_near`](Bellman/Analysis/Polygon.lean)、[`interpolant_hausdorff`](Bellman/Analysis/Polygon.lean)、[`inscribed_score_tendsto`](Bellman/Analysis/Inscribed.lean)、[`inflate`](Bellman/Triangle/Lower.lean)
- [`from_escaping_chains`](Bellman/Triangle/Global.lean)、[`all_curves`](Bellman/Triangle/Lower.lean)、[`compact_nearest`](Bellman/Analysis/CompactDistance.lean)、[`compact_perturbation`](Bellman/Analysis/CompactDistance.lean)、[`timed_score`](Bellman/Analysis/CompactDistance.lean)、[`fraction_bounds`](Bellman/Analysis/TimedPolygon.lean)
- [`fraction_mono`](Bellman/Analysis/TimedPolygon.lean)、[`timed_cell`](Bellman/Analysis/TimedPolygon.lean)、[`timed_continuous`](Bellman/Analysis/TimedPolygon.lean)、[`timed_finished`](Bellman/Analysis/TimedPolygon.lean)、[`timed_length`](Bellman/Analysis/TimedPolygon.lean)、[`timed_length_le`](Bellman/Analysis/TimedPolygon.lean)
- [`timed_node`](Bellman/Analysis/TimedPolygon.lean)、[`timed_partial`](Bellman/Analysis/TimedPolygon.lean)、[`timed_uniform`](Bellman/Analysis/TimedPolygon.lean)

### AE　統一結論 A–E

TeX 全篇及 383–399，教學稿第 1–17 頁。

- [`escape_curve`](Bellman/Triangle/Escape.lean)、[`existence`](Bellman/Triangle/Existence.lean)、[`upper`](Bellman/Triangle/Scale.lean)、[`dual`](Bellman/Triangle/Certified.lean)、[`global_optimality`](Bellman/Triangle/Certified.lean)、[`unified`](Bellman/Common.lean)

### Right　直角相容與換算

TeX 39–130，教學稿第 1–4 頁。

- [`normals`](Bellman/Specialization/RightTriangle.lean)、[`old_cost`](Bellman/Specialization/RightTriangle.lean)、[`rotate`](Bellman/Specialization/RightTriangle.lean)、[`compatible`](Bellman/Specialization/RightTriangle.lean)、[`passive_coordinates`](Bellman/Specialization/Transfer.lean)、[`score_transfer`](Bellman/Specialization/Transfer.lean)
- [`value_infimum`](Bellman/Specialization/Transfer.lean)、[`old_optimality`](Bellman/Specialization/Transfer.lean)、[`old_operators`](Bellman/Specialization/Coordinates.lean)、[`simultaneous_coordinates`](Bellman/Specialization/Coordinates.lean)、[`conjugate_length`](Bellman/Specialization/Coordinates.lean)、[`zero_cost`](Bellman/Specialization/UniformCost.lean)
- [`angle_cost_chord`](Bellman/Specialization/AngleChord.lean)、[`angle_cost_sine`](Bellman/Specialization/AngleChord.lean)、[`angle_parameters`](Bellman/Specialization/AngleChord.lean)、[`chord_identity`](Bellman/Specialization/AngleChord.lean)、[`angleScore_sine`](Bellman/Specialization/ThinConstants.lean)、[`angle_circle_bound`](Bellman/Specialization/ThinConstants.lean)
- [`arcsin_sqrt_asymptotic`](Bellman/Specialization/ThinConstants.lean)、[`arcsin_sqrt_bound`](Bellman/Specialization/ThinConstants.lean)、[`closed_angle_maximum`](Bellman/Specialization/ThinConstants.lean)、[`closed_angle_minimum`](Bellman/Specialization/ThinConstants.lean)、[`closed_score_sine`](Bellman/Specialization/ThinConstants.lean)、[`closed_strip_limit`](Bellman/Specialization/ThinConstants.lean)
- [`oldScore_zero`](Bellman/Specialization/ThinConstants.lean)、[`reciprocal_bound`](Bellman/Specialization/ThinConstants.lean)、[`threshold_asymptotic`](Bellman/Specialization/ThinConstants.lean)、[`threshold_error`](Bellman/Specialization/ThinConstants.lean)、[`value_continuousOn`](Bellman/Specialization/ThinConstants.lean)、[`width_circle_bound`](Bellman/Specialization/ThinConstants.lean)

## 核對摘要


### C1、直角特化及式 (3.1)–(3.5)

先將三個非共線點重排成正向，保持頂點集合及行列式絕對值。由邊向量旋轉得到有長度的外法向，從半平面交求開內部。單位複數與保向正交矩陣雙向對應。點集是非空緊集，支撐值取到，嚴格容納用三個同值鬆弛量消元，所以逃逸包含等號。直接由原定義取得固定森林和固定路線兩種表述。

直角族限制在 0 < z ≤ 1/2，兩股為 √(1−z)、√z。固定森林時，旋轉改用逆旋轉。舊稿兩個順時針算子藉同步共軛取得。只鏡射路線並未被許可。以 E 計實長時斜邊為 H 的森林長度乘 H。特化取下確界、精確候選縮放和比較，普通入口沒有反向匯入特化。

### C2 及式 (3.6)–(3.7)

曲線為閉單位區間上的連續映射，長度用有限單調分割的變差上確界。弧長函數保序且連續，同長度時刻的距離為零。弧長重參數化對零長也成立。平移中點並規範尺度後，以緊性取到 D，以正得分的線段證 D > 0，得 E = R/D 與實現。

森林變動的估計用三個加權法向差的範數和之半。任意最優者序列先除以各自最短長度，再取一致收斂子列，極限乘回目標 E 仍最優。接合保證最優值連續，不推出形狀或不同根盒內的根唯一。直角族另對同一法向證角差估計。零角顯式變成最小寬度，條帶最短長度 ζ 取到，ζ = 1/D₀，比值極限及 O(z) 餘項見定理表。依交接範圍不辨識具體條帶曲線。

### C3、C4、C4.1

`first_extreme_traversal` 先按首次抵達捷徑化。舊歸約使用末次出現子列，兩條路徑都保留凸包且不增長。選定首次子列後，從有限排列取最短開放路徑。交叉反轉與凸位置異側弦內交排除後綴首邊為對角線，導出循環兩端刪除。固定首點後將其餘 k−1 點送入去重的遞迴，末點只取一次，k ≥ 2 時有 2^(k−2) 個未篩選字。舊枚舉輔助引理可重複末步，計數專用 `distinctEndOrders`。

交錯支撐的存在只用正寬及方向圓連通性。左右鏈的時序另用兩端刪除，四點投影分別取 F,P,M,T 和 F,M,P,T。反向路線保長，所選支撐面的兩端可據走訪時間命名。法向角序由各頂點的嚴格代表推出，弱接觸以任意小角度擾動證序，做功和分配始終在原始方向上。對指定邊界切分，兩側最後及第一個嚴格代表給出跨界邊，角度落在兩個見證的閉窗，同法向異端沿共同邊可用零窗，反向繞行要展成整圈。`adjacent_normal_cone` 給閉窗充要條件，`horizontal_chains` 給左右鏈與時間界。若兩見證在同頂點，用短槽引理。

同角標記先依邊端，再依端點內的既定次序展開。接縫的兩份位置分開，重複份額各有標籤。支撐邊內點可分給兩端，保持做功，但尾力仍須重驗。投影相容才可交織，固定端點已有逆序時沒有單調擴張。`initial_scan` 同時給出第一塊兩種取向，共同掃描先於新標記選定，無標記頂點也有空塊。只在整個真頂點塊完成後讀真前綴。退化凸包另以最長邊 d_T、點與線段公式處理，長 d 的線段得 R d/d_T。

### C5、C5.1 及式 (3.8)

方向測度為有限非負測度，集中在單位圓。每個旋轉的三個支撐值相加，總方向質量只算一次。有限原子和一般測度分別給出做功，有限首次獲勝集合可測。`circle_measures` 和 `extend_circle` 在圓上與複平面表示間轉換。`split_atom` 還原三個邊緣分配。`profile_identity` 匯出功的等號。每個方向及邊的分配非負、和為一、只給真支撐點。分部求和後已訪和與未訪和互為相反數，零長虛擬段的做功為零。

量詞是每一條正面積最短走訪存在一組分配，同時對全部真前綴成立。證書組用交集遞推。合併歷史需要保留可行集合及未來轉移。位元編碼以整數冪和定義，固定字長的編碼單射。規範化只辨認補集，使用相同力範數須有平衡。

### C6、C6.1、C6.2

三組方向在旋轉測度乘三個邊標籤的計數測度上積分。用角度映射的逆像表示推前力，保留來源以處理同角多份。內弧計全力，邊界與接縫只計已分配給相應端點的份額。`source_chord_at` 在指定合法原點處構造兩個切口，`source_chord` 也給出原點存在。其線性恆等式允許帶符號分解，`ProfileCertificate` 額外要求非負性和可測性。兩者的用途不同。

`Separates` 在同一展開中核對整個前後塊的支撐方向。`directed_iff` 對同一合法分配證明真尾力界與有向切口界等價。`split_origin` 和 `split_rebase` 允許從頂點塊內及部分原子處重定原點。`TraceBlock` 將兩切口約束在同一次旋轉。`fixed_envelope` 先給出依指定接縫排序的邊界，再量化標記和外包。固定編號以 0 起算，兩空隙間的欄位值為 2^j−2^i 或其補集，週期首尾同一點可能以第 0 及第 k 個空隙表示空尾段。全遮罩和空遮罩的規範值同為零。這不表示整個端空隙的力等於零。刪除零跳後，粗空隙仍要取所有細空隙值域的聯集。連續包絡核對全部切點對，包括同一空隙的兩個不同位置。取較大集合時仍須證明涵蓋性。

單個原子採共同份額，同向非負部分可合併，任意獨立份額由所有子集角點的凸包控制。圓弧積分以兩座標表示，等於 cJ(n₀−n)。寬度不超過 π 時，弧弦最大距離與二次餘量對半徑零、窗寬零仍成立。兩弧各加一次餘量。

### C6.3、C6.4 及式 (3.9)

用 `angular_grid` 同時切開三組支撐事件，單點窗可有並列，非單點窗各源有唯一固定支撐，免去假定事件全為單根。格的代表保留真支撐，零質量格可刪，分配為格上平均。角差控制弦距，全部頂點誤差範數和以及每個子集誤差均至多為周長乘總質量乘網格誤差。有限保護集不與其他格混合，原分配保持。若有無窮多個正原子，只能在每個有限近似中保護有限部分，其餘總質量可任意小。圓窗跨端點的誤差使用共同的保護集及窗寬，單獨控制方向移動量與跨界質量。有限近似的共同縮放因子為 1/(1+誤差)，極限傳遞的是下界，無須假設有限證書達界。

離散取等在 C > 0 且位移非零時給出同向飽和，零步與零界不除法。連續版本用 `timeLoad` 把原來源推成時間向量測度，`joint_work` 證明平衡、變差界及功的等號，以可測支撐時刻或條件機率核表示並列分配。由弧長參數化、絕對連續、幾乎處處單位速度與 Fubini 得開尾做功公式。時間原子至多可數，不影響弧長積分。支撐和與尾力同時取等時可算候選長度，全角可行性另驗。

### C7、C8 及式 (3.10)–(3.11)

多邊形有有限切換事件。`finite_windows` 給出覆蓋全週期的閉窗和支撐見證，短角窗可用正弦插值。`arc_support_cases` 在未命中徑向時化為兩端最大值。混合線弧另採等價的有限事件證法，在完整週期的每一角，真支撐和必等於有限個常數加一次三角式之一。用最左最小點及連續性將檢查化為兩端、不同式交點和非恆定駐點，處理恆定窗與並列。事件上要算真支撐值。多參數根盒把正對角權重移入座標，以導數行和及中心殘差控制自映射。已有自映射及收縮時可直接套 `RootBox`，無須中心殘差。根的識別另需共同收縮，僅盒子相交不足。

內接節點可非等距或重複。`timed` 按原時間節點插值，已證連續、一致逼近、精確長度及凸包 Hausdorff 控制。節點版本已足以把齊次界傳遞到任意連續可求長路線。低維折線用消失補段。只有逃逸折線界時，正分母先縮放，零分母另處理。內接折線無須逃逸。未加入單純、有限段或可微等限制。

### A–E 的適用邊界

逃逸判準、最優值及存在性對任意非退化森林有效。上界需要候選得分為正，下界需要共同校準。兩界相遇即給最優者及對全體競爭者的比較。這些條件定理沒有為每個三角形構造達界校準，也沒有求特定參數的最短路形。
