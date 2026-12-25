# Papers

Preprints in the series on arithmetic orbit counting, with the code that goes with each one, plus a separate project on lattice sums and integer hulls. Labels follow the series reading order. Each title opens the PDF in your browser. The superseded S3 geometric sieve is left out. The lattice section has the two walking papers and the Lean formalization of planar local Euler–Maclaurin.

Code is in `code/<label>/`; the Lean project is in [code/Brion2D/](code/Brion2D/README.md). Scripts that read a data file have it beside them, so they run from their folder. Older bundles may use earlier section numbers.

## How the papers depend on each other

An arrow **P → Q** means "Q uses a result of P." Papers in the same stage do not depend on each other and can be read in either order. A4 is drawn with the Selmer branch because that is where it is used. The overviews and the two walking papers do not appear in the diagram: the overviews have no theorem dependencies, and the walking papers and the Lean formalization are a separate project.

```mermaid
flowchart LR
  subgraph Foundations
    C1 --> C2
    C1 --> C3
    C2 --> C3
    TP --> C3
    C1 --> C4
    C3 --> C4
    TP --> C4
    C2 --> C5
    C3 --> C5
    C4 --> C5
  end
  subgraph Applications
    A1
    A3
    A2
    G1 --> A5
    G1 --> G2
  end
  subgraph Quartics
    B1 --> B2
    B1 --> B3
    B2 --> B3
    B3 --> B4
    B2 --> B4
    B1 --> B4
    B4 --> B5
    B3 --> B5
    B1 --> B5
    B1 --> IQ
    B3 --> IQ
    B4 --> IQ
  end
  subgraph Selmer
    A4 --> TC
    A4 --> PS
    S2 --> PS
    TC --> PS
    A4 --> S3L
    PS --> S3L
    TC --> S3L
  end
  A1 --> B1
  C3 --> B1
  C4 --> B1
  A1 --> A2
  B1 --> A2
  C1 --> A2
  A1 --> G1
  B1 --> G1
  A1 --> B3
  A1 --> B4
  C2 --> C6
  C3 --> C6
  C4 --> C6
  C5 --> C6
  A1 --> C6
  G1 --> C6
  G2 --> C6
```

## Overviews

| Label | Title | Description | Code |
|---|---|---|---|
| — | [From Gauss reduction to Arthur truncation: Where the second term in an orbit count comes from](https://jason-levy.github.io/preprints/orbit-counting-survey.pdf) | Expository survey following one class-number coefficient through slicing, truncation and zeta functions. No prerequisites. | [orbit-counting-survey-figure.py](code/orbit-counting-survey/orbit-counting-survey-figure.py). Figure script. The other checks are embedded in the LaTeX source. |
| — | [Where the powers and logarithms come from](https://jason-levy.github.io/preprints/geometric-expansion-summary.pdf) | Short informal guide to C2–C4. | — |
| — | [Which null strata belong together?](https://jason-levy.github.io/preprints/invariant-grouping-summary.pdf) | Short informal guide to C5–C6. | — |

## Foundations: the truncated Poisson formula

| Label | Title | Description | Code |
|---|---|---|---|
| TP | [Two primes and the asymptotic expansion of arithmetic orbit counts](https://jason-levy.github.io/preprints/TP-two-primes.pdf) | Derives the expansion of smooth orbit counts in powers and logarithms from a support condition and dilation identities at two primes, with a remainder uniform in the level. | [two-primes.zip](code/TP/two-primes.zip). Source and checks. |
| C1 | [Elliptic terms in the truncated Poisson summation formula](https://jason-levy.github.io/preprints/C1-elliptic-terms.pdf) | Proves absolute convergence of the elliptic part and that truncation does not change its constant term. | — |
| C2 | [The geometric expansion of the truncated Poisson formula](https://jason-levy.github.io/preprints/C2-geometric-expansion.pdf) | Reads the possible powers and logarithms from vertices and flat faces of a polyhedral arrangement of parabolic heights. | [geometric-expansion.zip](code/C2/geometric-expansion.zip). Source, original checks and referee checks. |
| C3 | [Exact dilation and the truncated Poisson formula](https://jason-levy.github.io/preprints/C3-exact-dilation.pdf) | Gives a one-prime criterion for the whole null term to scale exactly, and a subtracted functional equation. | [check-geometric-expansion.py](code/C3/check-geometric-expansion.py) · [invariance-scripts.zip](code/C3/invariance-scripts.zip). Rank-one and binary checks. The ZIP holds calculations from the earlier paper. |
| C4 | [Orbit layers and logarithmic secondary terms in arithmetic statistics](https://jason-levy.github.io/preprints/C4-orbit-layers-revised.pdf) | Bounds powers and logarithms using local dilation and chains of orbit closures, with applications to quartic and quintic rings and ternary cubics. | [orbit-layers-scripts.zip](code/C4/orbit-layers-scripts.zip) · [vanishing-nonvanishing-scripts.zip](code/C4/vanishing-nonvanishing-scripts.zip). Orbit tables and ring slices. The guides inside use the earlier numbering. |
| C5 | [Arthur truncation and the invariant decomposition of the null cone](https://jason-levy.github.io/preprints/C5-invariant-grouping-theory.pdf) | Asks which partial sums of null strata have invariant constant terms of their own. The main tool is an exact difference formula for Arthur's cutoff. | [check-invariant-grouping-theory.py](code/C5/check-invariant-grouping-theory.py) |
| C6 | [Invariant groupings of the null cone: modular pairs, ternary cubics and self-adjoint operators](https://jason-levy.github.io/preprints/C6-invariant-grouping-examples.pdf) | Applies the methods of C5 to modular pairs, ternary cubics and self-adjoint operators (genus two and three). | [check-invariant-grouping.py](code/C6/check-invariant-grouping.py) · [ternary_shintani_central.py](code/C6/ternary_shintani_central.py). Checks for §§3 and 6; SageMath check for Appendix A. |

## Counting applications

| Label | Title | Description | Code |
|---|---|---|---|
| A1 | [Secondary terms for binary forms of bounded invariant height](https://jason-levy.github.io/preprints/A1-binary_forms.pdf) | Two-term smooth and sharp counts of binary forms of every degree d ≥ 3, with fixed congruences. The guide's recommended first research paper. | [binary_forms_source.zip](code/A1/binary_forms_source.zip). Source and checks. |
| A2 | [Stable and nonsingular counts of binary forms](https://jason-levy.github.io/preprints/A2-stable_forms.pdf) | Compares counts that allow some multiple roots with counts of nonsingular forms. For quintics, removing singular forms can create a new term of degree 12/5. | [stable_forms_source.zip](code/A2/stable_forms_source.zip). Source and seven checks. |
| A3 | [Smoothed counts of binary quartic forms over number fields](https://jason-levy.github.io/preprints/A3-paper_a.pdf) | Smoothed counts over any number field with X^(5/6) and X^(3/4) terms, showing how units and class groups enter. | [paper_a_checks.py](code/A3/paper_a_checks.py) |
| A4 | [Sharp and smoothed counts of ternary cubic forms and the logarithm at X^(3/4)](https://jason-levy.github.io/preprints/A4-unified-ternary.pdf) | Counts ternary cubics modulo SL₃(ℤ), finding a positive X^(3/4) log X term, and computes the effect of removing rational flexes. | [unified_ternary_checks.py](code/A4/unified_ternary_checks.py) · [unified_ternary_constants.py](code/A4/unified_ternary_constants.py) |
| G1 | [Secondary terms and the shape of the smoothed count of 2-coverings of genus-two Jacobians](https://jason-levy.github.io/preprints/G1-paper1.pdf) | Finds the shape of the full smoothed expansion, with layers Y^14, Y^(25/2) and Y^12 coming from seven nilpotent orbits. | [genus-two/](code/genus-two/). Code shared with G2; start with CODE_INDEX.md. |
| G2 | [The third layer in the smoothed count of genus-two 2-coverings and Shintani's zeta function of binary quadratic forms](https://jason-levy.github.io/preprints/G2-paper2.pdf) | Computes the Y^12 layer left open in G1, including its log² and log coefficients. | [genus-two/](code/genus-two/). Code shared with G1, including yukie/ and run_all.sh. |
| A5 | [A secondary term for sharp invariant boxes in genus two](https://jason-levy.github.io/preprints/A5-sharp-genus-two.pdf) | Sharp version of the genus-two count: terms at Y^14 and Y^(25/2) with error O(Y^(86/7+ε)). | [sharp_genus_two_checks.py](code/A5/sharp_genus_two_checks.py) |
| IQ | [Secondary terms in the sharp count of binary quartic forms over imaginary quadratic fields](https://jason-levy.github.io/preprints/IQ-imaginary_quartics.pdf) | Sharp X^(5/6) and X^(3/4) terms for any class group, with error O(X^(15/22+ε)). | [central_values.py](code/IQ/central_values.py) · [ruling_checks.py](code/IQ/ruling_checks.py) · [regular_checks.py](code/IQ/regular_checks.py) · [complex_sharp_checks.py](code/IQ/complex_sharp_checks.py) · [jacobian_C_checks.py](code/IQ/jacobian_C_checks.py) · [constants_C_checks.py](code/IQ/constants_C_checks.py) · [next_steps_checks.py](code/IQ/next_steps_checks.py) · [class_four_checks.py](code/IQ/class_four_checks.py) · [marked_root_checks.py](code/IQ/marked_root_checks.py). The nine checks of Appendix A. |

## Rational binary quartics

| Label | Title | Description | Code |
|---|---|---|---|
| B1 | [The Shintani zeta function and the regularized Poisson formula for binary quartic forms](https://jason-levy.github.io/preprints/B1-quartic_foundations.pdf) | Continues the quartic zeta function meromorphically, locates its possible poles, and establishes the regularized Poisson identity used in B2–B5. | — |
| B2 | [Binary quartic forms: degenerate forms and lower-order terms in smoothed counts](https://jason-levy.github.io/preprints/B2-degenerate_forms_complete_expansion.pdf) | Computes the lower-order terms, such as X^(1/4), that appear when the weight reaches the discriminant locus. | [b2_script21_hurwitz_checks.py](code/B2/b2_script21_hurwitz_checks.py) · [b2_script21.log](code/B2/b2_script21.log) · [b2_script22_constants_fit.py](code/B2/b2_script22_constants_fit.py) · [b2_script22b_constants.py](code/B2/b2_script22b_constants.py) · [b2_script22b.log](code/B2/b2_script22b.log) · [b2_script22_fit.log](code/B2/b2_script22_fit.log) · [b2_enum_script18.c](code/B2/b2_enum_script18.c) · [b2_w2_constants.py](code/B2/b2_w2_constants.py) · [b2_w2_constants.log](code/B2/b2_w2_constants.log) · [b2_enum/](code/B2/b2_enum/). Scripts 21–22 and the enumeration, as extracted in the Stage 6 review, with their logs and runs. |
| B3 | [Binary quartic forms: reducible forms and logarithmic terms in irreducible counts](https://jason-levy.github.io/preprints/B3-irreducible_and_reducible_forms.pdf) | Finds the X^(1/2) log X term created by removing reducible forms. It cancels for four real roots and is negative for two. | [real_root_logarithms_checks.py](code/B3/real_root_logarithms_checks.py) · [smooth_half_check.py](code/B3/smooth_half_check.py) · [sharp_definite.csv](code/B3/sharp_definite.csv). The CSV is the data for Table 5. |
| B4 | [Real triples, radial equations and the sharp count of binary quartics over the rationals](https://jason-levy.github.io/preprints/B4-real_triples.pdf) | Proposes improving the sharp error from O(X^(2/3)) to O(X^(5/9+ε)) for each real type. | [real_triples_checks.py](code/B4/real_triples_checks.py) |
| B5 | [Binary quartic forms: mean squares and logarithmic terms in sharp counts](https://jason-levy.github.io/preprints/B5-mean_squares_and_logarithmic_terms.pdf) | Bounds the sharp error in mean square, which identifies the X^(1/2) log X coefficient for irreducibles on average. | [sharp_mean_square_check.py](code/B5/sharp_mean_square_check.py) · [real_mean_square_checks.py](code/B5/real_mean_square_checks.py) · [b5_constants_checks.py](code/B5/b5_constants_checks.py) · [sharp_definite.cpp](code/B5/sharp_definite.cpp) · [sharp_definite.csv](code/B5/sharp_definite.csv). The CSV is the output of sharp_definite.cpp. |

## Selmer groups and sieves

| Label | Title | Description | Code |
|---|---|---|---|
| S2 | [The first moment of \|Sel₂\| with an error of order X^(11/15+ε)](https://jason-levy.github.io/preprints/S2-selmer_sieve.pdf) | Two-term asymptotic for the first moment of 2-Selmer group sizes, using a sieve with quartic local weights. | [selmer_sieve_checks.py](code/S2/selmer_sieve_checks.py) · [selmer_sieve_referee_checks.py](code/S2/selmer_sieve_referee_checks.py) · [nakagawa_checks.py](code/S2/nakagawa_checks.py). Local, appendix and suborder checks. |
| TC | [Fixed congruences in the ternary cubic count: Local weights, lattice changes and averaging boxes for the 3-Selmer sieve](https://jason-levy.github.io/preprints/TC-ternary_congruences.pdf) | Shows how a fixed congruence weight changes each term of the A4 count, and develops local inputs for the 3-Selmer sieve. | [ternary_congruences_checks.py](code/TC/ternary_congruences_checks.py) · [ternary_congruences_referee_checks.py](code/TC/ternary_congruences_referee_checks.py) · [ternary_selmer_power_saving_checks.py](code/TC/ternary_selmer_power_saving_checks.py). Main checks, slice and support checks, event and lattice checks. |
| PS | [Fourier estimates at prime squares in orbit sieves](https://jason-levy.github.io/preprints/PS-prime-square-sieves.pdf) | Discrepancy estimates for weights modulo prime squares, for binary forms and for ternary cubics at powerful levels. | [prime_square_sieves_checks.py](code/PS/prime_square_sieves_checks.py) |
| S3L | [A logarithmic secondary term in the first moment of the 3-Selmer group](https://jason-levy.github.io/preprints/S3L-selmer-sharp-log.pdf) | Proposed proof, under review, of a positive X^(3/4) log X term in the sum of 3-Selmer group sizes. | [selmer-sharp-log-checks.zip](code/S3L/selmer-sharp-log-checks.zip). Run python3 run_all.py in the extracted folder. |

## Lattice sums and integer hulls

| Label | Title | Description | Code |
|---|---|---|---|
| — | [Walking integer hulls in constant amortized time, with applications to sieving](https://jason-levy.github.io/preprints/hull_sieve_revised.pdf) | Lists integer hull vertices in constant amortized time, then uses this to factor integers and list primes in short intervals. | [hull_sieve_code.zip](code/hull_sieve_revised/hull_sieve_code.zip) |
| — | [Walking and fixing: weighted hyperbola sums and a refinement of the Helfgott–Thompson method](https://jason-levy.github.io/preprints/walking_fixing.pdf) | Shares rational directions across rows to speed up Mertens values, squarefree counts and related sums. | [walking_fixing_code.zip](code/walking_fixing/walking_fixing_code.zip) |

### Formalization companion

| Label | Title | Description | Code |
|---|---|---|---|
| — | [A Lean 4 formalization of the two-dimensional local Euler–Maclaurin formula of Berline–Vergne, for arbitrary complement maps](https://jason-levy.github.io/preprints/Brion2D-writeup.pdf) · [guided tour](https://jason-levy.github.io/preprints/Brion2D-guided-tour.pdf) | Sorry-free Lean 4/Mathlib proofs of Brion's theorem for rational polygons, planar local Euler–Maclaurin with any complement map, and Pick's theorem. The write-up quotes each Lean statement verbatim. | [Brion2D/](code/Brion2D/). The Lean project; build with `lake build` (toolchain and Mathlib commit pinned). Start with its [README](code/Brion2D/README.md). |
