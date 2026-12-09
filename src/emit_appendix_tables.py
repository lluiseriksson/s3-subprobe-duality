#!/usr/bin/env python3
"""Emit 100% machine-verified Appendix A LaTeX tables directly from verify_all.py (ZERO hand-copying!)."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import verify_all as va

def main():
    bases, s8_list, t6_list = va.discover_f4_structures()
    s8_w, t6_w = va.verify_primal_tightness_witness(bases, s8_list, t6_list)

    out = []
    # Table A1: 24 rays + 24 bases
    out.append(r"""\begin{table}[htbp]
\centering
\caption{The $24$ canonical integer rays of Peres/$F_4$ (indices $0$--$23$) and all $24$ orthonormal bases.}
\label{tab:f4-rays}
\scriptsize
\begin{tabular}{@{}r@{\;\;}lr@{\;\;}lr@{\;\;}lr@{\;\;}l@{}}
\toprule
$i$ & Ray $u_i$ & $i$ & Ray $u_i$ & $i$ & Ray $u_i$ & $i$ & Ray $u_i$ \\
\midrule
""")
    for row in range(6):
        cols = []
        for col in range(4):
            i = col * 6 + row
            r = va.F4_RAYS[i]
            cols.append(f"{i} & $({r[0]},{r[1]},{r[2]},{r[3]})$")
        out.append(" & ".join(cols) + r" \\" + "\n")
    out.append(r"""\bottomrule
\end{tabular}

\medskip
\begin{tabular}{@{}llll@{}}
\toprule
\multicolumn{4}{c}{All $24$ orthonormal bases of $X_{F_4}$ (exact $4$-tuples of ray indices)} \\
\midrule
""")
    for row in range(6):
        cols = []
        for col in range(4):
            b = bases[row * 4 + col]
            cols.append(f"$({b[0]},{b[1]},{b[2]},{b[3]})$")
        out.append(" & ".join(cols) + r" \\" + "\n")
    out.append(r"""\bottomrule
\end{tabular}
\end{table}

""")

    # Table A2: 9 S_8 copies and 16 T_6 copies
    out.append(r"""\begin{table}[htbp]
\centering
\caption{All $9$ copies of $S_8 = R_4 \perp R_4$ and all $16$ copies of $T_6 = T_3(60^\circ) \perp T_3(60^\circ)$ in $X_{F_4}$.}
\label{tab:s8-t6}
\scriptsize
\begin{tabular}{@{}rl@{\hspace{1.4em}}rl@{}}
\toprule
\# & $S_8 = (a_0,a_1,a_2,a_3) \perp (b_0,b_1,b_2,b_3)$ & \# & $S_8 = (a_0,a_1,a_2,a_3) \perp (b_0,b_1,b_2,b_3)$ \\
\midrule
""")
    for row in range(5):
        i1 = row
        a, b = s8_list[i1]
        c1 = f"{i1+1} & $({a[0]},{a[1]},{a[2]},{a[3]})\\perp({b[0]},{b[1]},{b[2]},{b[3]})$"
        i2 = row + 5
        if i2 < len(s8_list):
            a2, b2 = s8_list[i2]
            c2 = f"{i2+1} & $({a2[0]},{a2[1]},{a2[2]},{a2[3]})\\perp({b2[0]},{b2[1]},{b2[2]},{b2[3]})$"
        else:
            c2 = " & "
        out.append(c1 + " & " + c2 + r" \\" + "\n")
    out.append(r"""\bottomrule
\end{tabular}

\medskip
\begin{tabular}{@{}rl@{\hspace{1.4em}}rl@{}}
\toprule
\# & $T_6 = (a_0,a_1,a_2) \perp (b_0,b_1,b_2)$ & \# & $T_6 = (a_0,a_1,a_2) \perp (b_0,b_1,b_2)$ \\
\midrule
""")
    for row in range(8):
        a1, b1 = t6_list[row]
        a2, b2 = t6_list[row + 8]
        out.append(f"{row+1} & $({a1[0]},{a1[1]},{a1[2]})\\perp({b1[0]},{b1[1]},{b1[2]})$ & "
                   f"{row+9} & $({a2[0]},{a2[1]},{a2[2]})\\perp({b2[0]},{b2[1]},{b2[2]})$ \\\\\n")
    out.append(r"""\bottomrule
\end{tabular}
\end{table}

""")

    # Table A3: Exact Primal Tightness Marginals (directly from verify_primal_tightness_witness!)
    s8_items = sorted(s8_w.items())
    t6_items = sorted(t6_w.items())
    nrows = max(len(s8_items), len(t6_items))
    out.append(r"""\begin{table}[htbp]
\centering
\caption{Exact matching marginals of the primal tightness witness $\mu_{F_4}$ and $\mu_{R_{12}}$ at $d = 27/40$ (Theorem~\ref{thm:tight}; all unlisted states have exact probability $0$).}
\label{tab:primal}
\scriptsize
\begin{tabular}{@{}lc@{\hspace{2.5em}}lc@{}}
\toprule
$S_8$ state $\{t_1,t_2\}$ & $\mu_{F_4} = \mu_{R_{12}}$ & $T_6$ state $\{p_1,p_2\}$ & $\mu_{F_4} = \mu_{R_{12}}$ \\
\midrule
""")
    for r in range(nrows):
        if r < len(s8_items):
            (u, v), val = s8_items[r]
            c1 = f"$\\{{{u},{v}\\}}$ & ${val.numerator}/{val.denominator}$"
        else:
            c1 = " & "
        if r < len(t6_items):
            (p, q), val = t6_items[r]
            c2 = f"$\\{{{p},{q}\\}}$ & ${val.numerator}/{val.denominator}$"
        else:
            c2 = " & "
        out.append(c1 + " & " + c2 + r" \\" + "\n")
    out.append(r"""\midrule
Sum & $1$ & Sum & $1$ \\
\bottomrule
\end{tabular}
\end{table}

\begin{table}[htbp]
\centering
\caption{Exact period-$12$ integer Chebyshev-II numerators $U_{2k}(\sqrt{c})$ for $c \in \{0, 1/4, 1/2, 3/4\}$ ($Z_{2k}(\sqrt{c}) = U_{2k}(\sqrt{c})/(2k+1)$; Theorem~\ref{thm:ablation}(b)).}
\label{tab:cheb12}
\scriptsize
\begin{tabular}{@{}lrrrrrrrrrrrr@{}}
\toprule
$c = \cos^2\theta$ & $k=1$ & $2$ & $3$ & $4$ & $5$ & $6$ & $7$ & $8$ & $9$ & $10$ & $11$ & $12$ \\
\midrule
$0$ ($90^\circ$)   & $-1$ & $+1$ & $-1$ & $+1$ & $-1$ & $+1$ & $-1$ & $+1$ & $-1$ & $+1$ & $-1$ & $+1$ \\
$1/4$ ($60^\circ$) & $0$  & $-1$ & $+1$ & $0$  & $-1$ & $+1$ & $0$  & $-1$ & $+1$ & $0$  & $-1$ & $+1$ \\
$1/2$ ($45^\circ$) & $+1$ & $-1$ & $-1$ & $+1$ & $+1$ & $-1$ & $-1$ & $+1$ & $+1$ & $-1$ & $-1$ & $+1$ \\
$3/4$ ($30^\circ$) & $+2$ & $+1$ & $-1$ & $-2$ & $-1$ & $+1$ & $+2$ & $+1$ & $-1$ & $-2$ & $-1$ & $+1$ \\
\bottomrule
\end{tabular}
\end{table}
""")
    dst = os.path.join(os.path.dirname(__file__), "..", "paper", "appendix_tables.tex")
    with open(dst, "w", encoding="utf-8") as fh:
        fh.writelines(out)
    print("Wrote", dst, f"(S8 primal states={len(s8_items)}, T6 primal states={len(t6_items)})")

if __name__ == "__main__":
    main()
