# Verification Ledger (`s3-subprobe-duality`)

1. **Zero-Float Static AST Audit (`src/audit_zero_float.py`):**
   - Verified `src/verify_all.py` contains `0` floating-point literals, `0` true-division `/` operators, `0` calls to `float`/`round`/`complex`, and `0` imports of `math`, `numpy`, `scipy`, or `decimal`.
2. **Independent Zero-Symmetry-Trust C Verifier (`src/verify_raw_masks.c`):**
   - Compiled with `gcc -O2 -Wall -Wextra -Werror`.
   - Discovered directly from exact integer dot products of $F_4$: `24` bases, `9` copies of $S_8$, `16` copies of $T_6$.
   - Exhaustively scanned all `16,777,216` raw subsets of $F_4$ (`5,808,671` admissible; `alpha = 17`; Theorem 1 max `= 306`, attained on `2,112` raw masks; Theorem 3 max `= 98`).
   - Exhaustively scanned all `729 x 4,096 = 2,985,984` raw admissible pairs in $A_6 \times P_{12}$ of $R_{12}$ (max `= 18`, attained on `17,269` raw pairs) and all `27 x 64 = 1,728` raw pairs of $R_6$ (max `= 0`).
3. **Zero-Float Python Verifier & Pytest Suite (`src/verify_all.py`, `tests/test_verify_all.py`):**
   - `7 passed in 3.40s`.
   - Verified `1,152`-element projective group $\mathrm{Aut}(F_4)/\{\pm I\}$, all `6,437` orbits (sum `= 5,808,671`), explicit $O(4)$ orthogonal frame, exact `(24, 123)` profile projection on $R_{12}$, exact 2-orbit + 4-orbit rational primal tightness witness at $27/40$, and period-12 Chebyshev-II recurrences.
4. **Standalone `Init`-Only Lean 4.36.0 Formalization (`lean/S3SubprobeDuality.lean`):**
   - Compiled with `lean -DwarningAsError=true` (`0` errors, `0` warnings, `0 sorryAx`, `0 Lean.ofReduceBool`).
   - Pure-kernel theorems verified: `f4_all_bases_orthogonal`, `f4_all_s8_o4_congruent`, `f4_all_t6_o4_congruent`, `canonical_t6_orthogonal_frame`, `r12_all_admissible_le_18` (covering all `5,440,527` admissible subsets of $R_{12}$), `master_subprobe_coupling_27_40`, `r6_t6_obstruction_hand_proof`, `chebU2k_period12_step`, `ks_measure_obstruction`, `harmonic_dimensional_lifting`, and `primal_witness_27_40_exact` (depends on no axioms).
