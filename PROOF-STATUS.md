# Statement map and proof boundary

The following describes the written claims of the research drafts, not findings of an independent mathematical audit. See the source manuscripts for full hypotheses and notation.

| Program | Main manuscript location | Verification boundary |
| --- | --- | --- |
| Complex smooth comparison | Revised XXIII source excerpt, §§80–85, especially Theorems 81.1 and 85.1. Generic one-arrow subspaces, compact-projective maps and an automatic-equivalence criterion; normalization and marked identifications matter. | Written representation-theoretic arguments. Finite naturality and saturation scripts do not certify the equivalence. |
| Integral smooth comparison | Revised XXIII §§86–89, including Theorems 86.2, 88.3, and 89.1; Paper 22 §3. | Lean `character_orthogonality_sum`, `finite_fourier_inversion_at_zero`, `integral_saturation_from_mod_faithfulness`, and `base_change_mod_power_injectivity` isolate finite/module statements. The reduction of smooth-map faithfulness to Fourier inversion, characteristic-zero comparison, generation, and general coefficient passage remain written. |
| Scalar tame GL₂ ordered torus | The Map Lost on the Torus §§1–4; Paper 22 Theorem 2.2, Proposition 2.3. | Lean gives witness matrix identities, non-splitting with stated ring conditions, nilpotence bounds, and factorization statements. Geometric invariant and derived-Hom identifications remain manuscript arguments. |
| All bundle degrees, scalar tame GL₂ | The Map Lost on the Torus §§7–16, notably Theorem 12.1; Paper 22 Theorem A(3), §1.2 standing inputs. | `scalar_tame_gl2_all_degree_comparison` is an implication using `ScalarTameWindowSystem`: initial windows and the all-smaller-windows step are premises. It is **not** a formalization of the analytic/coherent equivalence. |
| Local field recovery | Paper 22 §3; local-field source excerpt §§66–69. | Finite local-ring, group-order, arithmetic exponent and nonisomorphism examples are reported Lean-checked. The passage to the general local-field reconstruction is written. |
| Artin test kernels / local algebra | The Missing Map and the Missing Object §§15–16; Paper 22 §4. | Lean includes coordinate Frobenius containment and filtration statements. General `FrobeniusFiltrationData` interfaces assume the required filtration data. |
| All-rank tame flags | The Flags Forced by Inertia §§1–8 and later rank-three/Whittaker calculations; Paper 22 §§4–5. | Selected algebraic identities and finite checks; manuscript proofs of equivariant generation and analytic criterion. The geometric assertions and the independently defined analytic action are not completely formalized. |

**Theorem A(1) correction (26 December):** See [global ordered-torus target](PAPER-22-RING-CORRECTION-2026-12-26.md) and the exact [polynomial/module Lean check](lean/TorusRestriction.lean). The introductory target inverts $x$ incorrectly; §2 states the ring without that global inversion. The kernel uses $B$ unchanged. This is not an audit of the categorical equivalence.

## Source relationships

The revised XXIII excerpt gives the December 15–16 direct Fourier proof for the smooth side instead of relying only on the older XXIV presentation. The torus paper uses this integral smooth comparison and the stated analytic inputs; its longer normalization and generation argument is supplied alongside Paper 22. The missing-object and flags papers expand the local Artin-detection and higher-rank spectral pieces, respectively. Distinguish the ordinary ideal quotient on tensor words from any proposed derived quotient.

The archived author crosswalk in Paper 22 is useful for checking individual declaration names, but neither a zero-sorry build nor an axiom count establishes an omitted geometric reduction or a paper theorem beyond the precise checked statement. In particular the statements named “analytic survival” are algebraic/cochain premises and conclusions as typed in the Lean file; the identification of that model with the actual analytic gluing remains in the mathematical text.

No claim of priority over external literature is made in this release.
