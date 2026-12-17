# Unconditional Communication, Deterministic Scattered Streaming, Read-$k$ Branching-Program, and Weighted Threshold-of-PTF Lower Bounds for Single-Integer Prime-Square Parity in BQP

**Author:** Daniel Fredriksen (Quantyra Inc., ORCID [0009-0002-9123-7435](https://orcid.org/0009-0002-9123-7435)) · [Manuscript](manuscript.pdf) · [LaTeX source](manuscript.tex) · [Zero-float verification suite](verify.py) · [Prospective Lean plan](lean-certification-plan.md)

## Summary

This standalone preprint package studies the single-integer total ordinary $\mathrm{BQP}$ decision language
$g_{>T}(N) := \bigoplus_{p > T(n)\text{ prime}} \mathbf{1}[p^2 \mid N]$ on $n$-bit integers $N \in [2^{n-1}, 2^n)$ (and $0$ otherwise) in the standing regime $\log n = o(\lambda)$, $\lambda = \lceil\log_2 T(n)\rceil = o(n)$ (flagship $T(n) = 2^{\lceil n^{1/3}\rceil}$), establishing four unconditional lower-bound theorems alongside two sharp self-limiting proof-channel obstructions directly on original $g_{>T}$:

1. **Single-integer $\mathrm{BQP}$ membership, surrogate immunity, and zero-tail projections (Proposition 1):** Shows $g_{>T} \in \mathrm{BQP}$ via Shor factoring and AKS primality, proves the exact $2\eta$ surrogate-transfer barrier and complete vanishing of every small-prime truncated surrogate $g_{>T,\le S} \equiv 0$ ($S \le T$, incurring exact error $1/2$ on uniform embedded parity cubes and $1/2 - 2^{-(k+1)}$ on embedded inner-product tables), proves bounded-period separation up to $P \le 2^{n/2}$, and constructs zero-tail deterministic $\mathrm{IP}_k$ and carry-free literal $\mathrm{PARITY}_k$ projections (contrasting with multi-argument quartic-residue $L_{H_4}(N,y)$ in [DOI:10.5281/zenodo.25136198](https://doi.org/10.5281/zenodo.25136198)).
2. **Universal balanced two-party communication and multiparty NOF lower bounds (Theorems 1–2):** Combines without-replacement CRT collision entropy (explicit Rosser–Schoenfeld constants down to $\lambda \ge 128$), heavy fibers, sequential Haussler–Long binary shattering, odd-modulus label orientation, and a two-sided reduction from Unique Set Disjointness ($\mathrm{UDISJ}$) to prove $\min_{\mathcal{B}\text{ balanced}} R_{1/3,\mathcal{B}}(g_{>T}) = \Omega(n/(\lambda+1))$ ($\Omega(n^{2/3})$ at flagship $T$), alongside a variable-low-block tail lemma yielding $R_{1/3}^{\mathrm{NOF},d}(g_{>T}) = \Omega_d(n/\lambda)$ ($\Omega_d(n^{2/3})$), exact zero-tail $\mathrm{GIP}_{d,k_*}$ subarrays, and $\mathrm{SYM}\circ\mathrm{AND}_{d-1}$ / $\mathrm{MAJ}\circ\mathrm{PTF}_\ell$ bounds.
3. **Signed-CRT planting, deterministic scattered streaming, read-$k$ checkpoints, and periodic Gram growth (Lemma 3, Theorem 3, Proposition 2):** Constructs exact signed-CRT planting $(W, V)$ directly on original $g_{>T}$ ($\mathbb{E}_{U,\mathrm{coins}}[FV] \ge \gamma = 1/3 - o(1)$), proves backward predecessor charging ($|\cos(\pi 2^j\delta)| \le 1 - 4^{-g}$) and the deterministic bounded-gap scattered Gram bound $\|G_I\|_{\mathrm{op}} \le K_g = 1 + w E_B + 2^{-B}$ (non-asymptotic $E_B < 2\cdot 2^{5B/64} < 2^{B/8}$ for $B \ge 22$ via $257^{256} < 4\cdot 256^{256}$), yielding multipass space $S = \Omega_g(n/t)$ on deterministic scattered schedules (including zero-consecutive-pair even/odd schedules) and width $W_{\mathrm{BP}} \ge 2^{\Omega_g(n/k_{\mathrm{read}})}$ for bounded-alternation oblivious read-$k_{\mathrm{read}}$ branching programs, plus random-order streaming $S = \Omega(n/t)$ and the exact periodic Gram-growth counterexample ($8925/128$ at $a=8, q=255$).
4. **Weighted threshold-of-$\mathrm{PTF}$ circuit lower bounds and hybrid extensions (Lemma 4, Theorem 4, Proposition 3):** Combines carry-free modular-inverse block projections, central-binomial majority barriers, Lucas prime-power gates, and a multiplicative weight-product lift to prove stretched-exponential size lower bounds $S > 2^{m^\beta}$ ($\beta < \frac{1-\alpha-\tau}{2d_0}$) directly on original $g_{>T}$ against $\mathrm{THR}_{A_{\mathrm{top}}} \circ \mathrm{PTF}_{k_0, A_{\mathrm{mid}}} \circ \mathsf{AC}^0[q^e, \text{fan-in}\le f]$ whenever $A_{\mathrm{mid}} \le m^\alpha$, $A_{\mathrm{top}} \le m^\tau$, and $\alpha + \tau < 1$, together with rational, bias-accounted margin-rounded real ($(s_0+1)2^{-B_w-1} < \Delta$ vs.\ exact-bias $s_0 2^{-B_w-1} < \Delta$), and integer-core plus small-tail extensions.
5. **Two sharp self-limiting obstructions (Theorems 5–6):** Proves (i) the signed-CRT NOF diagonal-resonance obstruction $\mathcal{M}_d^{\mathrm{CRT}}(V) \ge (2^{-(2^d+1)} T^{2^d-2d-1})^k$ for all $d \ge 3, T^2 \ge 2^{d+1}$ (exponents $1, 7, 21$; complete-CRT vacuity $81009/1024 > 1$ on $P=\{5,7\}$) with finite carry-free block transfer and short-block control ($1/256 < 1/128$); and (ii) the exact-degree contamination-envelope ceiling $\binom{m}{h_0-d}/\binom{m}{h_0} \le (\frac{m}{m+1})^{d(d+1)} \le \exp(-d(d+1)/(m+1))$ capping the inherited certificate envelope $\varepsilon_{\mathrm{cert}} := M\eta_{\mathrm{proj}}$ at $O(\sqrt{m\lambda}) = O(\sqrt{n})$ (distinct from actual error and true exact degree), alongside sharp $\mathrm{MAJ}$ and $\mathrm{MOD}_6$ boundaries.

## Explicit Scope & Non-Claims

- **Ordinary BPP versus BQP remains strictly open.** Every unconditional lower bound here applies to restricted classical communication, streaming, branching-program, or circuit models—not general $\mathrm{P}/\mathrm{poly}$, $\mathsf{TC}^0$, $\mathsf{AC}^0[6]$, or $\mathrm{BPP}$.
- **Explicit open frontiers:** Universal arbitrary oblivious read-$k$ branching programs (without bounded alternation/gap), adaptive read-$2$ branching programs, unrestricted $\mathrm{MAJ}$ ($A = m$), dense unrounded real-weight thresholds, and unbounded-fan-in $\mathrm{MOD}_6$ circuits remain strictly open.
- **Informal AI-assisted preprint:** Proofs, exposition, and executable checks were developed with AI assistance; this package is **not** Lean-formalized (`formal_coverage = 0`; see [`lean-certification-plan.md`](lean-certification-plan.md)) and has **not** undergone external human peer review.

## Reproducibility

Requires Python 3.10+ (standard library only, zero external packages, **100% zero-float exact integer/rational arithmetic**, zero `assert` statements; tested on Python 3.13.7 and Python 3.14.10 in ~1.3 seconds):

```bash
python -O -u -B -W error verify.py
```

`verify.py` self-audits its own AST (`0` `ast.Assert`, `0` `ast.Div`, `0` `float`/`complex` constants) and replays all `124,618` exact finite witnesses, box exhaustions, Gram and periodic norms, weighted $\mathrm{THR}\circ\mathrm{PTF}$ budgets, NOF cube/flow moments, contamination bounds, bias-rounding controls, and $\mathrm{MOD}_6$ checks cited in `manuscript.tex`.

To rebuild `manuscript.pdf` deterministically with Tectonic (`SOURCE_DATE_EPOCH=1797465600`, corresponding to `2026-12-17T00:00:00Z`; SHA-256 `e443c7c83498bac5902c581dfaae23a7718a5f4a09eedfb334e367cd9d02b5cc`, 20 pages, 0 warnings, reproducible bit-for-bit on the same TeX bundle):

```bash
SOURCE_DATE_EPOCH=1797465600 tectonic manuscript.tex
```

On Windows PowerShell:

```powershell
$env:SOURCE_DATE_EPOCH="1797465600"; tectonic manuscript.tex
```

## License

Released under [CC BY 4.0](LICENSE).
