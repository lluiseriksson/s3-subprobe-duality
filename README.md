# Sub-Probe Marginal Duality for Orthonormal-Basis-Avoiding Sets on $S^3$

Exact zero-float integer certificates, zero-symmetry-trust C verifier, AST-audited Python verifier, and standalone `Init`-only Lean 4.36.0 formalization for:

> **Theorem 1:** Every Lebesgue-measurable subset $A \subseteq S^3$ containing no orthonormal basis of $\mathbb{R}^4$ satisfies
> $$\sigma(A) \le \frac{27}{40} = 0.675.$$

## Key Results

| Result | Exact Bound | Verification |
|---|---|---|
| Main Theorem ($F_4 + R_{12}$, $S_8 + T_6$ marginal duality, 11 integer weights) | $27/40 = 0.675000$ | Lean 4.36.0 pure kernel ($R_{12}$, geometry, duality, witness) + C raw scan (5,808,671 $F_4$ masks, 2,985,984 $R_{12}$ pairs) + zero-float Python |
| Primal Tightness Witness (2 $F_4$ orbits + 4 $R_{12}$ orbits) | Exact $27/40$ | Lean 4.36.0 (`primal_witness_27_40_exact`, 0 axioms) + exact `Fraction` |
| 3-Line Hand Proof ($F_4 + R_6$, pure $T_6$ obstruction, 3 unit weights) | $49/72 \approx 0.680556$ | Lean 4.36.0 (`r6_t6_obstruction_hand_proof`) + C raw scan + zero-float Python |
| Exact 12-Periodic Chebyshev-II Harmonics & Dimensional Lifting | $U_{2(k+12)} = U_{2k}$, $m_\perp(S^{d-1}) \le \frac{1+(d-1)m_\perp(S^{d-2})}{d}$ | Lean 4.36.0 (`chebU2k_period12_step`, `ks_measure_obstruction`, `harmonic_dimensional_lifting`) |

## Quick Verification

```bash
# 1. Static AST audit enforcing ZERO floating-point operations in src/verify_all.py
python3 src/audit_zero_float.py

# 2. Zero-float exact Python verification + full pytest suite (includes C raw-mask verifier)
python3 src/verify_all.py
pytest -v tests/test_verify_all.py

# 3. Independent zero-symmetry-trust C raw-mask verifier (all 2^24 F_4 subsets + 2,985,984 R_12 pairs)
gcc -O2 -Wall -Wextra -Werror -o verify_raw_masks src/verify_raw_masks.c && ./verify_raw_masks

# 4. Standalone Init-only Lean 4.36.0 formalization (0 sorry, 0 native_decide / ofReduceBool)
lean -DwarningAsError=true lean/S3SubprobeDuality.lean
```

## License

MIT License (see `LICENSE`).
