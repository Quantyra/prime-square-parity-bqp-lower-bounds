# Unconditional Communication, Deterministic Scattered Streaming, Read-$k$ Branching-Program, and Weighted Threshold-of-PTF Lower Bounds for Single-Integer Prime-Square Parity in BQP

**Author:** Daniel Fredriksen (Quantyra Inc., ORCID [0009-0002-9123-7435](https://orcid.org/0009-0002-9123-7435)) · [Manuscript](manuscript.pdf) · [LaTeX source](manuscript.tex) · [Zero-float verification suite](verify.py) · [Prospective Lean plan](lean-certification-plan.md)

## Summary

This standalone preprint package studies the single-integer total ordinary $\mathrm{BQP}$ decision language
$g_{>T}(N) := \bigoplus_{p > T(n)\text{ prime}} \mathbf{1}[p^2 \mid N]$ on $n$-bit integers $N \in [2^{n-1}, 2^n)$ (and $0$ otherwise, including empty and $1$-bit inputs) in the standing regime $\log n = o(\lambda)$, $\lambda = \lceil\log_2 T(n)\rceil = o(n)$ (flagship $T(n) = 2^{\lceil n^{1/3}\rceil}$), establishing four unconditional lower-bound theorems alongside two sharp self-limiting proof-channel obstructions directly on original $g_{>T}$:

1. **Single-integer $\mathrm{BQP}$ membership, surrogate immunity, and zero-tail projections (Proposition 1):** Shows $g_{>T} \in \mathrm{BQP}$ via Shor factoring and AKS primality, proves the exact $2\eta$ surrogate-transfer barrier (sharp at disagreement probability $\eta$) and complete vanishing of every small-prime truncated surrogate $g_{>T,\le S} \equiv 0$ ($S \le T$, incurring exact error $1/2$ on uniform embedded parity cubes and $1/2 - 2^{-(k+1)}$ on embedded inner-product tables), proves bounded-period separation up to $P \le 2^{n/2}$, and constructs zero-tail deterministic $\mathrm{IP}_k$ and carry-free literal $\mathrm{PARITY}_k$ projections (with $l \equiv 1 - H \pmod M$ and depth-$d \ge 2$ $\mathsf{AC}^0_d$ lower bounds via Håstad, contrasting with multi-argument quartic-residue $L_{H_4}(N,y)$ in [DOI:10.5281/zenodo.25136198](https://doi.org/10.5281/zenodo.25136198)).
2. **Universal balanced two-party communication and multiparty NOF lower bounds (Theorems 1–2):** Combines without-replacement CRT collision entropy (explicit Rosser–Schoenfeld constants down to $\lambda \ge 128$), heavy fibers, sequential Haussler–Long binary shattering, odd-modulus label orientation, and a two-sided reduction from Unique Set Disjointness ($\mathrm{UDISJ}$) to prove $\min_{\mathcal{B}\text{ balanced}} R_{1/3,\mathcal{B}}(g_{>T}) = \Omega(n/(\lambda+1))$ ($\Omega(n^{2/3})$ at flagship $T$), alongside a variable-low-block tail lemma (with zero $M^d$ blowup and shared-randomness NOF block encodings) yielding $R_{1/3}^{\mathrm{NOF},d}(g_{>T}) = \Omega_d(n/\lambda)$ ($\Omega_d(n^{2/3})$), exact zero-tail $\mathrm{GIP}_{d,k_*}$ subarrays, and $\mathrm{SYM}\circ\mathrm{AND}_{d-1}$ / $\mathrm{MAJ}\circ\mathrm{PTF}_\ell$ bounds (via Viola's Theorem 5 NOF $\mathrm{PTF}$ protocol and BNS discrepancy).
3. **Signed-CRT planting, deterministic scattered streaming, read-$k$ checkpoints, and periodic Gram growth (Lemma 3, Theorem 3, Proposition 2):** Constructs exact signed-CRT planting $(W, V)$ directly on original $g_{>T}$ ($\mathbb{E}_{U,\mathrm{coins}}[FV] \ge \gamma = 1/3 - o(1)$), proves backward predecessor charging ($|\cos(\pi 2^j\delta)| \le 1 - 4^{-g}$) and the deterministic bounded-gap scattered Gram bound $\|G_I\|_{\mathrm{op}} \le K_g = 1 + w E_B + 2^{-B}$ (non-asymptotic $E_B < 2\cdot 2^{5B/64} < 2^{B/8}$ for $B \ge 22$ via $257^{256} < 4\cdot 256^{256}$), yielding finite signed-rectangle checkpoint bounds and—at the linear-window planting $B = \Theta_g(n)$—multipass space $S = \Omega_g(n/t)$ on deterministic scattered schedules (including zero-consecutive-pair even/odd schedules with arbitrary within-half orderings) and width $W_{\mathrm{BP}} \ge 2^{\Omega_g(n/k_{\mathrm{read}})}$ for bounded-alternation, bounded-gap oblivious read-$k_{\mathrm{read}}$ branching programs (including full pass reversals via alternating runs), plus random-order streaming $S = \Omega(n/t)$ (single reused uniform random permutation) and $S = \Omega(n/(t 2^t))$ (fresh independent uniform permutations for $2^t(\lambda + t) = o(n)$), and the exact periodic Gram-growth counterexample ($8925/128$ at $a=8, q=255$) for the complete mod-$q$ character family.
4. **Weighted threshold-of-$\mathrm{PTF}$ circuit lower bounds and hybrid extensions (Lemma 4, Theorem 4, Proposition 3):** Combines carry-free modular-inverse block projections, a telescoping central-binomial majority barrier ($4^{-m}\binom{m}{h_0}^2 \le 1/(m+2)$), a self-contained explicit-constant symmetric probabilistic polynomial construction (degree $\le 768\sqrt{R}$, error $< 1/192 < 1/128$ over every field), Lucas prime-power gates, and a multiplicative weight-product lift to prove stretched-exponential size lower bounds $S > 2^{m^\beta}$ ($\beta < \frac{1-\alpha-\tau}{2d_0}$) directly on original $g_{>T}$ against $\mathrm{THR}_{A_{\mathrm{top}}} \circ \mathrm{PTF}_{k_0, A_{\mathrm{mid}}} \circ \mathsf{AC}^0[q^e, \text{fan-in}\le f]$ whenever $A_{\mathrm{mid}} \le m^\alpha$, $A_{\mathrm{top}} \le m^\tau$, and $\alpha + \tau < 1$, together with rational, bias-accounted margin-rounded real ($(s_0+1)2^{-B_w-1} < \Delta$ vs.\ exact-bias $s_0 2^{-B_w-1} < \Delta$), and bounded-budget integer-core plus small-tail extensions.
5. **Two sharp self-limiting obstructions (Theorems 5–6):** Proves (i) the signed-CRT NOF diagonal-resonance obstruction $\mathcal{M}_d^{\mathrm{CRT}}(V) \ge (2^{-(2^d+1)} T^{2^d-2d-1})^k$ for all $d \ge 3$ and $T^2 \ge 2^{d+1}$ (exponents $1, 7, 21$; complete-CRT vacuity $81009/1024 > 1$ on $P=\{5,7\}$), together with finite carry-free block transfer (for all $d \ge 2$, forcing vacuity for fixed $d \ge 3$, sufficiently large $T$, and $A \ge 4LB$ within $dA \le n - 1$) and a short-block control ($1/256 < 1/128$); and (ii) the exact-degree contamination-envelope ceiling $\binom{m}{h_0-d}/\binom{m}{h_0} \le (\frac{m}{m+1})^{d(d+1)} \le \exp(-d(d+1)/(m+1))$ and full binomial tail bound capping the inherited certificate envelope $\varepsilon_{\mathrm{cert}} := M\eta_{\mathrm{proj}}$ at $O(\sqrt{m\lambda}) = O(\sqrt{n})$ under $\log n = o(\lambda)$ (distinct from actual error and true exact degree), alongside sharp $\mathrm{MAJ}$ and $\mathrm{MOD}_6$ boundaries.

## Explicit Scope & Non-Claims

- **Ordinary BPP versus BQP remains strictly open.** Every unconditional lower bound here applies to restricted classical communication, streaming, branching-program, or circuit models—not general $\mathrm{P}/\mathrm{poly}$, $\mathsf{TC}^0$, $\mathsf{AC}^0[6]$, or $\mathrm{BPP}$.
- **Explicit open frontiers:** General oblivious read-$k$ branching-program lower bounds for $g_{>T}$ (without bounded alternation and linear-window bounded-gap coverage), adaptive read-$2$ branching programs, unrestricted $\mathrm{MAJ}$ ($A = m$), dense unrounded real-weight thresholds, and unbounded-fan-in $\mathrm{MOD}_6$ circuits remain strictly open.
- **Informal AI-assisted preprint:** Proofs, exposition, and executable checks were developed with AI assistance; this package is **not** Lean-formalized (`formal_coverage = 0`; see [`lean-certification-plan.md`](lean-certification-plan.md)) and has **not** undergone external human peer review.

## Reproducibility

Requires Python 3.10+ (standard library only, zero external packages, **100% zero-float exact integer/rational arithmetic**, zero `assert` statements; tested on Python 3.13.7 and Python 3.14.10 in both optimized and unoptimized modes; machine-dependent runtime typically ~1.5–7 seconds):

```bash
python -O -u -B -W error verify.py
python -u -B -W error verify.py
```

`verify.py` self-audits its own AST (`0` `ast.Assert`, `0` `ast.Div`, `0` `float`/`complex` constants) and executes `134,626` explicit zero-float checks covering: same-length small-modulus separation (`75 === 111 mod 36`), 24-bit zero-tail `IP_2`, a genuine 37-bit symbolic CRT literal-parity regression (`l = 1190 === 1 - 2^{36} mod 1225`) plus the separate 34-bit finite witness, exhaustive width-12 (`515/924`), width-14 (`3,431/3,432`), and width-16 (`12,870/12,870`) binary-box and `6,435`-partition (`102,960` truth-table) checks, independent scan-vs-progression signed-CRT loss (`8,378`), concrete-$n$ deterministic scattered and random-order Gram budgets, actual weighted subset-sum periodic histograms across all `64` odd moduli `3..129`, explicit missing rectangle cross-corners on $E_5$, the telescoping central-binomial identity and self-contained `768\sqrt{R}` recursion constants, Lucas prime-power checks, **degree-only** weighted $\mathrm{THR}\circ\mathrm{PTF}$ budgets (`h_bud = 256` FAIL vs.\ `h_bud = 1024` PASS with `314`-bit slack, conditional on the separately checked contamination prerequisite), bias-rounding controls, exact NOF cube/flow moments (`2,624`, `81009/1024`, `1/256`), exact rational ratio and full-tail contamination bounds at `m = 255`, and `MOD_6` / `MAJ_7` boundaries.

To rebuild `manuscript.pdf` deterministically with Tectonic (`SOURCE_DATE_EPOCH=1797465600`, corresponding to `2026-12-17T00:00:00Z`; SHA-256 `9473e9ca53188c2929aca6855aef61f87c963e0012701610fdaaca9eb333db94`, 24 pages, 0 warnings, reproducible bit-for-bit on the same TeX bundle):

```bash
SOURCE_DATE_EPOCH=1797465600 tectonic manuscript.tex
```

On Windows PowerShell:

```powershell
$env:SOURCE_DATE_EPOCH="1797465600"; tectonic manuscript.tex
```

## License

Released under [CC BY 4.0](LICENSE).
