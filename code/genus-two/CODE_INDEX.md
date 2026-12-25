# Verification code for the genus-two papers

Run `bash run_all.sh` with Python 3, NumPy, SciPy, SymPy, mpmath and cypari2 (PARI). Set `PYTHON` to the absolute interpreter path if needed. The driver supplies example arguments, builds lattice and quadrature data before use, and reports a nonzero exit if any program fails. It writes to `logs/`, `logs/yukie/` and local data files. For a clean reproduction run it in a copy of this directory. The historical `logs_summary.txt` predates these fixes. Some scripts print diagnostics for inspection. A successful exit alone does not establish agreement.

See [the review](../REVIEW.md) for the mathematical findings, exact checks and numerical precision. Paper I and Paper II refer to `../paper1` and `../paper2`.

## Scripts that take arguments, and the runs done
| command | log | what it checks | result |
|---|---|---|---|
| `python3 subreg.py +-+-+` | `logs/subreg.log` | normalized Fourier transform vs the period formula (Thm 7.3) | 8.3671 vs 8(A0+A5) = 8.3680 |
| `python3 subreg.py -+-++` | `logs/subreg_-+-++.log` | historical raw coarea integral, R = {4} | 19.720 vs 16 A4 = 19.727, before the factor 1/2 |
| `python3 D2hat.py 1 200` | `logs/D2hat_1_200.log` | Gaussian Monte Carlo of `int Phi hat D_2` (Paper II Prop 3.1) | 0.661 +- 0.048 vs 0.7071 (earlier runs: 0.702 +- 0.009) |
| `cd yukie; python3 yk_Tlaurent.py Phi311 2 0.5 0.5` | `logs/yukie/yk_Tlaurent_311.log` | Laurent data of Yukie's `T(Psi_311, s)` at s=1 (Paper II, Thm 6.3(c)) | no double pole (coeff. 4e-23); residue -1.99213 != 0 |
| `python3 gauss_minsub.py 1 2000` | `logs/gauss_minsub.log` | Gaussian test of minimal/subregular constants | 2,000 samples, seed 1 |
| `cd yukie; python3 yk_xi.py Phi311 2 0.25,0.5 0.5,0.4 0.15,0.8` | `logs/yukie/yk_xi_311.log` | Laurent data of the Yukie pieces for three shapes (Paper II, Table 1) | residue relation sigma = -1/(5 pi) exact |

Other examples include `I2_lat.py <lattice> <n> <seed>` (2-adic Monte Carlo of the distinguished mass),
`subreg_complex.py <pattern>`, `yukie/yk_Tlaurent.py <fin> C a b`, `yukie/yk_Zplus.py <name> <s> <nx> <ny>`,
`yukie/yk_predict.py <fin> a b`.

See the example calls in [run_all.sh](run_all.sh) for the convergence, dilation and shape checks.

## Selected checks
| script | what it proves/checks |
|---|---|
| `inv_exponents.py` | exponents `lambda_P - 2rho_P` of the noninvariance boundary terms (Paper I, (3.4), Thm 3.10): nonzero for every proper P, genus 1-3; zero for the adjoint rep (control) |
| `Pf_circle.py` | Paper II Lemma 4.1 (finite-part circle integral), 15-digit check of the closed form |
| `yukie/E0_twist.py` | Paper II Prop 6.1: symbolic expansion of E_0 with general archimedean data and general 2-adic factors (constant-factor part matches the displayed formula; 2-adic correction checked against E0_ch.py to 1e-14) |
| `yukie/E0_closed.py` | Paper II §6 and Thm 7.1: closed forms of the Gaussian E_0 (K_c and K_ch, with and without the 2-adic factors) |
| `D2_constant.py` | the determinant identity `delta(Q0)delta(Q1)dy = 2^{-c}|V|^{-1}dp` (Paper II, (3.1)) for c = 0,1,2 (exact: ratios 1, 1/2, 1/4), and the resulting constant `|J[2](R)|/(16 pi^3)` of `hat D_2` |

## Index by statement
| statement | scripts |
|---|---|
| Paper I Prop 4.1, Table 1 (dilation degrees) | `nilp.py` |
| Lemma 4.2 (JM densities) | `relinv.py` |
| Section 4.3 (orbit conditions in cusps) | `bcusp.py`, `q1cusp.py`, `q2cusp.py`, `cusp_all.py`, `check32.py`, `check_d2.py` |
| Remark after Thm 5.3 (non-uniform Bruhat cells) | `cells.py` |
| Section 2.4 (Chevalley basis, t0) | `chevalley_check.py` |
| Lemma 6.1 (15 lattices), (6.2), Paper II Prop 4.4 | `yukie/lat15.py`, `yukie/lat_restrict.py`, `yukie/lat_cells.py`, `Rmin_enum.py`, `RL_flags.py`, `D1_constants.py`, `D1_2adic_mc.py` |
| Prop 7.1 (minimal orbit), period relations | `signs.py`, `reduce.py`, `minimal_check.py` |
| Thm 7.3 (subregular/regular) | `P1_identities.py` (Vandermonde identity), checks `gamma.py`, `subreg.py`, `subreg_complex.py`, `regular.py`, `regular_rest.py`, `gauss_minsub.py`, `gauss_reg.py` |
| Prop 9.7, Props 10.2–10.3, Cor 10.4, Paper II Thm 2.1 (constraints, identity-cell polynomial parts, quadratic parts) | `log2_regions.py` (parts A-I) |
| Paper II Prop 3.1 (closed form of `hat D_2`) | `D2_constant.py`; checks `D2hat.py`, `D2closed.py` |
| Paper II Thm 2.1, Prop 2.3, Lemma 4.1, Prop 4.2 (linear parts, invariance, finite-part lemma, intrinsic E) | `log2_regions.py`, `D1_gauss_invariance.py`, `E_intrinsic.py`, `E_anyframe.py`, `E_normal_frame.py`; checks `E_closed.py`, `D1_invariance.py`, `D1_gauss_mc.py` |
| Paper II Thm 4.5 (log Y coefficient, Gaussian value) | `D1_constants.py` |
| Paper I §11.1 (genus one) | `genus1_ST_check.py`, `genus1_reducible_check.py` (the full genus-one treatment and enumeration are in `../../../rank 1 counting via zeta/`) |
| Paper I §11.2 (distinguished count) | `genus2_distinguished_check.py`, `JV_check.py`, `slice_D.py`, `lam2_bfs.py`, `lam2_bfs2.py`, `I2_lat.py` |
| Jet candidates (background, not used in the papers) | `jets.py` |
| Paper II Thm 2.1 (reduction of D_0 and simultaneous shifts of cutoff and dilation) | `D0_structure.py`, `D0_local.py`, `D0_gauss.py` |
| Paper II Thm 5.5 / Cor 5.6 (Yukie identification) | `D0_levi_yukie.py` (symbolic bookkeeping; its (3,1,1) ansatz allows a double pole of T at s=1, which is in fact absent, Thm 6.3(c). The integral identity is proved directly in §5.2), `yukie/yk_Tlaurent.py`, `yukie/yk_elem.py`, `yukie/yk_satcheck.py`, `yukie/yk_conv.py` |
| Paper II Prop 5.2 (Levi test functions, exact lattice permutations) | `yukie/lat15.py`, `yukie/lat_restrict.py`, `yukie/yk2adic.py` |
| Paper II Thm 6.3, Table 1 (universal constants) | `yukie/yk_shape.py`, `yukie/yk_Tfull.py`, `yukie/yk_Tlaurent.py`, `yukie/yk_xi.py`, `yukie/yk_xisolve.py`, `yukie/yk_predict.py`, `yukie/yk_table.py`, `yukie/yk_explicit.py` |
| Paper II Thm 7.1, Table 2 (Gaussian value of C_0) | `yukie/E0_ch.py`, `yukie/E0_ch_exact.py`, `yukie/yk_Zplus.py`, `yukie/yk_Tplus.py`, `yukie/yk_assemble.py`, `yukie/yk_regcheck.py`, `yukie/D0_exactpart.py`, `yukie/D0_final.py` |

## Selected outputs
- `yukie/D0_final.py`: `5 D_0^ch/vol = -2.436626057622`; closed-form part `-0.575531084592301`; incomplete Shintani part `0.08820587306782`.
- `D1_constants.py`: `Y^12 log Y` coefficient for the Gaussian `= 5 sqrt2 (gamma - log 4 pi)/4 vol = -3.453878244 vol`; 2-adic values `2/5, 2/5, 2/5`, log-derivatives weighted to `0`.
- `log2_regions.py`: constraints (a),(b),(c) and per-orbit dilation covariance all `True`.
- `yukie/yk_xisolve.py`: `kappa_+ = -0.16009270330355`, `kappa_- = 0.0577988553480155`, `mu = -0.210363462258083` for (3,1,1). Both fits are recorded in [the fit log](logs/yukie/yk_xisolve.log), with maximum residual below 5e-15.
- `P1_identities.py`, `D2_constant.py`: Vandermonde-type identities with factors `2^{-c}` exactly.
