# Paper 22 — Scalar Tame $\mathrm{GL}_2$ Categorical Comparison, Integral Fourier Saturation, Local-Field Recovery, and Sharp Local Artin Detection

A standalone manuscript (conditional on the published Fargues–Scholze, Helm–Moss, and Peskine–Szpiro inputs catalogued in §1.2) and Lean 4.36.0 + Mathlib v4.36.0 formalization establishing:

1. **Scalar Tame $\mathrm{GL}_2$ Categorical Comparison in All Bundle Degrees (Theorem A):** nonsplit square-zero commutator extension $0 \to BN \to \operatorname{End}_{\mathcal X}(V) \to A \to 0$ with $N = (S-I)^m$, exact nilpotence indices ($2m$ on $V$, $m+1$ on $\det S = 1$, $m$ on the ordered torus), outer quotient factorization for $n \ge 2$, nonsplit cyclic gluing homotopy yielding exact analytic survival of $(S-I)^{2m-1} \ne 0$ on $TW$, complete-intersection higher homotopy matrix factorization for $P_0 = V/(XV+YV) \cong NV$, projective hypersurface generation, and (conditional on the standing Fargues–Scholze / spectral-action / integral-Whittaker inputs of §1.2) derived equivalence across all bundle degrees for odd $\ell \mid q-1$ and trivial prime-to-$\ell$ inertia.
2. **Integral Saturation via Finite Fourier Inversion & Independent Local-Field Recovery (Theorem B):** finite Fourier inversion using translates of a single generic character (all $\ell \ne p$, including $\ell = 2$), modular Whittaker faithfulness before central specialization, exact integral Hom lattice saturation and universal base-change injectivity, plus independent recovery of $\mathfrak o_F/\mathfrak p_F^s$ via zero-divisor-safe projective Hjelmslev coordinatization from shared commutator failures on $K_s/K_{3s} \subset \mathrm{GL}_2(F)$ (separating $\mathbb Q_5(\sqrt{5})$ from $\mathbb Q_5(\sqrt{10})$ at $s=3$) and single-level Hensel recovery at $s > E + 2E v_p(E)$.
3. **Sharp Local Artin Detection, Noetherian Frobenius Containment, and All-Rank Tame $\mathrm{GL}_n$ Flags (Theorem C):** exact truncated-curve detection criterion (generic embedding dimension $\le 1$) via the adjugate-determinant identity, sharp Noetherian Frobenius power bound $(\operatorname{Ann}_R M)^{c(P-1)+1} F^{a*} M = 0$ and $J^{c(P-1)+1} \subseteq J^{[P]}$ for finite projective dimension $c$ (yielding exact width-$d$ Artin test kernels), and all-rank tame $\mathrm{GL}_n$ spectral flag generation, unipotent Whittaker thick-subcategory equivalence, exact Jacquet kernel support $Y_\ell$, and finite determinant generation of the lost torus ideal.

## Files

- **Manuscript (PDF):** [Tame-GL2-Categorical-Equivalence-and-Local-Detection.pdf](Tame-GL2-Categorical-Equivalence-and-Local-Detection.pdf)
- **Manuscript (LaTeX):** [Tame-GL2-Categorical-Equivalence-and-Local-Detection.tex](Tame-GL2-Categorical-Equivalence-and-Local-Detection.tex)
- **Lean 4.36.0 Formalization (34 concrete theorems + 3 typed-interface shells, 6 helper lemmas):** [lean/TameGL2AndLocalDetection.lean](lean/TameGL2AndLocalDetection.lean)
- **Kernel & Axiom Audit (`#print axioms` + `#epoch5_audit`):** [lean/Audit.lean](lean/Audit.lean) · [lean/verify.sh](lean/verify.sh)

## Paper $\leftrightarrow$ Lean 4.36.0 Theorem Crosswalk

Every theorem in `lean/TameGL2AndLocalDetection.lean` compiles with zero `sorry`, zero `native_decide`, zero custom axioms, and `leanchecker` replay. The table below explicitly distinguishes **Concrete** theorems (proved unconditionally inside Lean with zero abstract witness structures) from **Interface** shells (conditional induction/filtration wrappers over `ScalarTameWindowSystem` or `FrobeniusFiltrationData`):

| Paper Result | Tier | Verified Lean Theorem (`TameGL2AndLocalDetection.*`) |
|---|---|---|
| Theorem 2.2 (Witness & Non-Splitting) | Concrete | `witness_matrix_relations`, `no_algebra_section_of_noncomm_central_kernel`, `nilpotence_indices_full_detone_torus` |
| Proposition 2.3 (Outer Quotient Factorization) | Concrete | `outer_quotient_commutator_factorization` |
| Lemma 2.5 (Exact Cyclic Gluing Complex $[R_0 \xrightarrow{t} R_0]$) | Concrete | `cyclic_gluing_complex_exact_structure`, `cyclic_gluing_complex_finrank` |
| Theorem 2.7 (Gluing Homotopy & Survival on $TW$) | Concrete | `gluing_homotopy_power_survival`, `analytic_survival_last_tame_power` |
| Lemma 2.10 (Higher Homotopy Matrix Factorization & Cochain Cohomology) | Concrete | `higher_homotopy_matrix_factorization`, `odd_generator_cochain_complex_d_squared_zero`, `odd_generator_cochain_cohomology_regular_seq`, `odd_generator_rhom_cohomology_is_B` |
| Theorem A(3) (All-Degree Gap Induction) | Interface | `scalar_tame_gl2_all_degree_comparison` (strong induction over `ScalarTameWindowSystem`) |
| Lemma 3.1 (Finite Fourier Inversion, all $\ell \ne p$) | Concrete | `character_orthogonality_sum`, `finite_fourier_inversion_at_zero` |
| Theorem 3.3 (Integral Saturation & Base Change) | Concrete | `integral_saturation_from_mod_faithfulness`, `base_change_mod_power_injectivity` |
| Lemma 3.4 & Theorem 3.5 (Hjelmslev Group Orders & Local-Field Recovery) | Concrete | `gl2_commutator_is_exterior_square`, `hjelmslev_congruence_group_orders`, `gl2_card_finite_field`, `gl2_card_finite_local_ring`, `truncated_poly_hjelmslev_group_orders`, `hjelmslev_coordinatization_add_mul`, `q5_sqrt5_vs_sqrt10_depth3_separation`, `q5_sqrt5_vs_sqrt10_nonisomorphic`, `hensel_stopping_rule_bound` (exponent inequality) |
| Theorem 4.1 (Truncated-Curve Detection) | Concrete | `adjugate_det_socle_invisibility`, `truncated_curve_vanishing_from_adjugate` |
| Theorem 4.2 (Coordinate Frobenius & Filtration Engine) | Concrete | `coordinate_ideal_frobenius_containment_and_sharpness`, `filtration_annihilation_power` |
| Theorem 4.2 (Noetherian Filtration Corollaries) | Interface | `frobenius_power_containment_from_filtration`, `ideal_frobenius_power_containment` (over `FrobeniusFiltrationData`) |
| Theorem 4.3 (Complete Width-$d$ Kernel) | Concrete | `base_p_digit_width_vanishing` |
| Proposition 4.4 (All-Rank Tame Nilpotence Index) | Concrete | `tame_nilpotence_index_exact_formula` |
| Theorem 4.5 (Spectral Flag Generation) | Concrete | `twisted_centralizer_dimension_identity` |
| Theorem 4.6 (All-Rank Whittaker & Lost Torus Ideal) | Concrete | `lost_torus_ideal_commutativity_and_left_absorption`, `small_rank_no_ell_multiple_root` |

## Historical Provenance

This paper is 100% self-contained and has zero logical dependency on any other manuscript in this repository. For historical provenance in `Jason1649/Math` (UTC):

- `organization/eidetic-langlands/Langlands.tex`: Edition XXIII (`6aaff4fe86956dcbf3e1fbbff8dfd9ea50045af3`, 2026-12-12 17:48:04 UTC) and Dec 15 §§87–89 finite Fourier saturation repair (`9a5e4b1c26ba9f3dcf09a808800d043dcd60bad4`, 2026-12-16 03:21:56 UTC).
- `organization/eidetic-langlands/The-Map-Lost-on-the-Torus.tex`: initial release (`9a5e4b1c26ba9f3dcf09a808800d043dcd60bad4`, 2026-12-16 03:21:56 UTC), cyclic gluing class (`a0689d44ef4d55436ef14bae583be1dcedf012ac`, 2026-12-16 03:52:57 UTC), all-degree scalar tame comparison (`79ae2ca0df7ec5976a271ce46c3c7d1f4b6171d6`, 2026-12-16 05:15:44 UTC).
- `organization/eidetic-langlands/The-Missing-Map-and-the-Missing-Object.tex`: initial release (`a0d22a58c4fab08404369941f1a9f57548673d48`, 2026-12-16 05:57:32 UTC) and sharp Frobenius power containment (`4e1dc63e3ed6c4dd9a30faf7d589460e62f7e587`, 2026-12-16 06:44:33 UTC).
- `organization/eidetic-langlands/The-Flags-Forced-by-Inertia.tex`: initial release (`26974c90e64a9cf1841be5392f436cc0c8bcddcd`, 2026-12-16 07:03:37 UTC) and all-rank lost torus ideal (`82b91e409aeacd41f1f849f2afdfe4ed9b8c8b42`, 2026-12-16 07:31:47 UTC).

## Reproduce Verification

```bash
# 1. Verify Lean 4.36.0 build, leanchecker kernel replay, #print axioms, and #epoch5_audit
bash papers/22-Tame-GL2-Categorical-Equivalence-and-Local-Detection/lean/verify.sh

# 2. Rebuild the PDF (3 passes)
cd papers/22-Tame-GL2-Categorical-Equivalence-and-Local-Detection
pdflatex -interaction=nonstopmode -halt-on-error Tame-GL2-Categorical-Equivalence-and-Local-Detection.tex
pdflatex -interaction=nonstopmode -halt-on-error Tame-GL2-Categorical-Equivalence-and-Local-Detection.tex
pdflatex -interaction=nonstopmode -halt-on-error Tame-GL2-Categorical-Equivalence-and-Local-Detection.tex
```
