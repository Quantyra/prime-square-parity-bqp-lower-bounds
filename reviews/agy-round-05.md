# Prepublication Review Report — `prime-square-parity-bqp-lower-bounds`

- **Assigned Lens:** Resources and Reproducibility (`agy`, `round-05`)
- **Frozen Candidate Commit:** `19a0a73223e8fd7e184453f9e6c4ff4271e7c6f6`
- **Immutable Target Directory:** `<FROZEN_SNAPSHOT>`
- **Verdict:** `GO-WITH-NOTES`
- **Severity Tally:** `BLOCKER: 0 | MAJOR: 0 | MINOR: 2`

---

## Executive Summary

All ten frozen files match their expected SHA-256 digests before and after the audit (zero mutations, zero extra files created). Live exact-arithmetic execution of [verify.py](../verify.py) passes all `136,673` checks with exit code `0` under both optimized (`-O`) and unoptimized Python `3.14.10` with `-W error`, reproducing the exact per-part check counts documented in [manuscript.tex](../manuscript.tex) and [README.md](../README.md). An isolated external-directory Tectonic `0.17.0` rebuild with `SOURCE_DATE_EPOCH=1797465600` (`2026-12-17T00:00:00Z`) reproduces [manuscript.pdf](../manuscript.pdf) bit-for-bit (`cfbb3af86df7d5c9613a823b8fc0703a3dd5635de7b30a45e6177056b7b65c0b`, `363,711` bytes, `29` pages) with `0` TeX warnings, `0` overfull/underfull boxes, and `0` undefined references or citations. File hygiene (UTF-8, no BOM, LF-only, single trailing newline), raw and FlateDecode-decompressed PDF leak scanning, metadata/citation consistency, and mathematical/code alignment across all theorems, lemmas, propositions, corollaries, and obstructions are clean, with explicit scope boundaries preserving that ordinary $\mathrm{BPP}$ vs. $\mathrm{BQP}$ remains strictly open and `formal_coverage = 0`. Two minor editorial/LaTeX items and three informational notes are recorded below; none block publication.

---

## Numbered Findings

### 1. `[MINOR]` Local symbol reuse of `$r$` inside the proof of Corollary 1
- **Location:** [manuscript.tex](../manuscript.tex#L747-L878) (specifically line [L796](../manuscript.tex#L796-L798) vs. lines [L747](../manuscript.tex#L747), [L762-L783](../manuscript.tex#L762-L783), and [L829-L877](../manuscript.tex#L829-L877))
- **Explanation:** Throughout the statement of Corollary 1 (`cor:obliv-read-r`) and the proof of parts (2)–(3), $r$ denotes the branching-program read count. In the proof of part (1) on line 796 (`for every $r \in \{A, B\}$ ... $|S_r|$`), the symbol $r$ is reused as the player-index variable carried over from Theorem 1 and Lemmas 1–2. Although unambiguous in context because parts (1) and (2)–(3) occupy separate paragraphs, overloading a theorem-level parameter inside the same proof environment is a minor readability blemish.
- **Recommended fix:** Rename the player index in lines 796–798 to $\iota \in \{A, B\}$ (or write `$S_A, S_B$` directly) in any future revision.

### 2. `[MINOR]` Four unreferenced equation labels in `manuscript.tex`
- **Location:** [manuscript.tex](../manuscript.tex#L196) (`eq:gT-def`), [L472](../manuscript.tex#L472) (`eq:univ-comm`), [L1187](../manuscript.tex#L1187) (`eq:det-gram`), and [L1583](../manuscript.tex#L1583) (`eq:lucas`)
- **Explanation:** An automated cross-reference check over all `41` `\label` entries and `20` `\bibitem` entries confirmed `0` undefined references, `0` undefined citations, and `0` uncited bibliography entries, but identified these four `\label{eq:...}` targets as never invoked via `\eqref` or `\ref`. Keeping key theorem/definition equations numbered for external citation is completely benign, so this causes zero build or mathematical issues.
- **Recommended fix:** Optional polish—either cite `\eqref{eq:gT-def}`, `\eqref{eq:det-gram}`, and `\eqref{eq:lucas}` where prose refers back to them (e.g., in Theorem 3(3) and Theorem 4 Step 1), or leave as-is for external reference stability.

### 3. `[NOTE]` Measured `verify.py` runtime vs. README typical range
- **Location:** [README.md](../README.md#L24)
- **Explanation:** [README.md](../README.md#L24) notes `machine-dependent runtime typically ~2–6 seconds`. On this host (Windows, Python `3.14.10`), an uncontended solo run of `python -O -u -B -W error verify.py` took `11,989 ms` internal (`12,959 ms` wall-clock), and concurrent runs during parallel review tasks took `18,733 ms`–`24,127 ms`. Because the text explicitly qualifies the estimate as `machine-dependent`, this is not a defect.
- **Recommended fix:** Optional—widen the documented typical range (e.g., `~2–15 seconds`) if revising `README.md`.

### 4. `[NOTE]` Syntactic scope of `Fraction(...)` check in `verify.py`'s AST safeguard
- **Location:** [verify.py](../verify.py#L254-L257)
- **Explanation:** `verify_source_hygiene()` inspects `Fraction(...)` calls for `ast.Constant` string positional arguments, which matches its exact documentation in [verify.py](../verify.py#L10-L12), [README.md](../README.md#L31), and [manuscript.tex](../manuscript.tex#L2391). Independent AST verification confirmed all `110/110` `Fraction(...)` calls in `verify.py` use strictly 2 positional integer/expression arguments with `0` keyword arguments.
- **Recommended fix:** Optional—if hardening future versions, asserting `len(node.args) == 2 and len(node.keywords) == 0` on `Fraction(...)` calls would syntactically enforce exact numerator/denominator pair construction as well.

### 5. `[NOTE]` Conservative logarithmic factor in Corollary 1(3) flagship specialization
- **Location:** [manuscript.tex](../manuscript.tex#L874-L877)
- **Explanation:** Substituting $\lambda = \lceil n^{1/3}\rceil$ and $r = \lfloor \log_2 \log_2 n\rfloor$ ($4^r \le (\log_2 n)^2$) into `\eqref{eq:obliv-read-r-grow}` gives $\log_2 W_{\mathrm{BP}} = \Omega\!\bigl(n^{2/3}/((\log n)^2(\log\log n)^3)\bigr)$, which strictly implies the stated $\Omega(n^{2/3}/(\log n)^5) = \omega(\log n)$ (since $(\log\log n)^3 = O((\log n)^3)$). The bound as stated is mathematically sound and suffices for $W_{\mathrm{BP}} = n^{\omega(1)}$.
- **Recommended fix:** None required; optionally tighten `(\log n)^5` to `(\log n)^2(\log\log n)^3` in a future revision if desired.

---

## Verification Scope, Evidence, and Operations Performed

### 1. Frozen File Inventory & SHA-256 Integrity (Pre- and Post-Audit)
All 10 tracked files in `<FROZEN_SNAPSHOT>` were read in full (all 9 text files) and hash-checked both before and after all operations (`0` extra files/directories, `10/10` exact SHA-256 matches):

| File | Bytes | SHA-256 | Match |
|---|---:|---|---|
| [.gitattributes](../.gitattributes) | 32 | `3131783d82f971e1a661deab7c0888410a6cdf225968b5a0989816e70a1878c6` | Exact |
| [.gitignore](../.gitignore) | 37 | `b2c0e0e54979e75cc2929ab14d3cd72c06cdd84c0f781455889a54f0fa8ac9c6` | Exact |
| [.zenodo.json](../.zenodo.json) | 8,139 | `387e49ddac1c0bb6d43b1e71d8e2064abdbac2a5a8f4ce711cbacf4aea57e2a8` | Exact |
| [CITATION.cff](../CITATION.cff) | 1,335 | `023fdf679d1895f10f2f64a6bb71df231b25c0631c5a53a38f97a22c8fb1b03f` | Exact |
| [LICENSE](../LICENSE) | 18,656 | `9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94` | Exact |
| [README.md](../README.md) | 14,138 | `fc77214bf81bc7d7d8cb2b2655a7e18b5ea5d1ce509d47cf55ea502f51b81a90` | Exact |
| [lean-certification-plan.md](../lean-certification-plan.md) | 12,280 | `a9b3a01912a3d7a8e9e5e160a1a6593e1a9e495091c212386cb9181cecd53cc3` | Exact |
| [manuscript.pdf](../manuscript.pdf) | 363,711 | `cfbb3af86df7d5c9613a823b8fc0703a3dd5635de7b30a45e6177056b7b65c0b` | Exact |
| [manuscript.tex](../manuscript.tex) | 146,097 | `664aab704ed6e47c3d910c3474b7c32b3c5c706adb262baa58e947ef9a33265f` | Exact |
| [verify.py](../verify.py) | 72,074 | `95b151dec78f5d7a50c3e5e2ab03359ee46480001cfc41ebc945f41046ff42b4` | Exact |

### 2. Live Python Exact Verification (`verify.py`)
Executed directly inside the frozen directory (with `-B` to prevent `__pycache__` writes) on **Python `3.14.10`**:
- **Command 1 (optimized, concurrent load):** `python -O -u -B -W error verify.py`
  - **Exit code:** `0` | **Script runtime:** `24,127 ms` | **Wall runtime:** `26,787 ms`
- **Command 2 (unoptimized, concurrent load):** `python -u -B -W error verify.py`
  - **Exit code:** `0` | **Script runtime:** `18,733 ms` | **Wall runtime:** `19,406 ms`
- **Command 3 (optimized, solo uncontended):** `python -O -u -B -W error verify.py`
  - **Exit code:** `0` | **Script runtime:** `11,989 ms` | **Wall runtime:** `12,959 ms`
- **Key stdout lines (identical across all runs):**
  - `[PASS] Part 0 (Syntactic AST safeguard): 0 ast.Assert, 0 ast.Div, 0 ast.Pow, 0 float/complex/eval/exec/round/str-Fraction, strictly 3-arg pow(), allowlisted stdlib imports.`
  - `[PASS] Part 1 (Section 1): T=4 window {5,7}, 75==111(mod 36, 7-bit), 24-bit IP_2 (16/16, surr 6/16), 37-bit symbolic CRT parity (l=1190, 4/4), 34-bit witness (4/4, surr 1/2).`
  - `[PASS] Part 2 (Section 2): RS & HL exact, 3310 hypergeom, W=12(515/924) W=14(3,431/3,432) W=16(12,870/12,870), 6,435 partitions (102,960/102,960 tt ok, 51 revs / 204 unoriented fails), 5/5 UDISJ, Cor. 1 seg-color (E=13>=8, |A|=|B|=8), Thm. 2 charging & 37-bit GIP_{3,2} (64/64).`
  - `[PASS] Part 3 (Section 3): signed-CRT dep Z=258037/262144 (loss scan==4-prog 8378) & 20,160 CRT freqs; det scatter J=3,030 w=12,288 3B=3,072; rand scatter J=5,709; periodic 64 odd moduli & norm=8925/128 (wrap 33/32 > 30/32).`
  - `[PASS] Part 4 (Section 4): 120 inverse blocks, 101 telescoping MAJ bounds, Lemma 4(3) 768*sqrt(N_sym) & combiner checks, 425 Lucas checks, h_bud=256 (0/3 FAIL) vs h_bud=1024 (3/3 PASS, 314b slack) + compat contam (<=9/128), hybrid & bias-rounding.`
  - `[PASS] Part 5 (Section 5): 4,096 cubes (0), XOR (-2), box(9)==flow(9)==2,624, M_3^CRT(V_{5,7})=81009/1024 > 1, short-block 1/256 < 1/128, 128/128 rational ratio+tail bounds, 8 contam mults, MOD_6 (1,1,4), Lucas q^a & u=7/F_2 deg-5 control, MAJ_7 balance.`
  - `ALL CHECKS PASSED (136673 explicit zero-float checks, ... ms).`
- **Verified per-part breakdown (read-only `-B` import):** Part 0 = `7`, Part 1 = `75`, Part 2 = `119,450` (including `12,870 + 102,960 = 115,830` = `84.8%` for the finite $T=4$ box/orientation sweep), Part 3 = `664`, Part 4 = `11,249`, Part 5 = `5,228`; sum = `136,673`, matching [manuscript.tex](../manuscript.tex#L2393-L2398) and [README.md](../README.md#L31) exactly.

### 3. Deterministic Isolated Tectonic PDF Rebuild
- **Binary:** `tectonic` (**Tectonic `0.17.0`**)
- **Environment:** `$env:SOURCE_DATE_EPOCH="1797465600"` (`2026-12-17T00:00:00+00:00`), executed in fresh external `%TEMP%` directories containing only a copy of `manuscript.tex` (temp dirs cleaned after check).
- **Rebuild 1 (`tectonic manuscript.tex`):**
  - **Exit code:** `0` | **Wall runtime:** `18,720 ms`
  - **Rebuilt PDF SHA-256:** `cfbb3af86df7d5c9613a823b8fc0703a3dd5635de7b30a45e6177056b7b65c0b` (`363,711` bytes) — **bit-for-bit match = `True`**.
- **Rebuild 2 (`tectonic --keep-logs manuscript.tex`):**
  - **Exit code:** `0` | **Rebuilt PDF SHA-256:** `cfbb3af86df7d5c9613a823b8fc0703a3dd5635de7b30a45e6177056b7b65c0b`
  - **Log audit (`425` lines):** `Output written on manuscript.xdv (29 pages, 275204 bytes)`, `0` TeX/LaTeX warnings, `0` overfull/underfull hbox/vbox warnings, `0` undefined references or citations. (Host stderr emitted the benign Windows shim line `Fontconfig error: Cannot load default config file: No such file: (null)`, with no impact on output or determinism.)

### 4. Text Hygiene, Metadata Validation, and Raw + Decompressed PDF Leak Scan
- **Text hygiene (all 9 text files):** `utf8=True`, `bom=False`, `cr=0` (strictly LF-only), `eof_lf=True`, `dbl_lf=False` (exact single trailing newline). `manuscript.tex`, `verify.py`, `CITATION.cff`, `.gitattributes`, and `.gitignore` are strictly 7-bit ASCII.
- **Metadata & schema checks:**
  - [.zenodo.json](../.zenodo.json) parses cleanly as valid JSON; HTML description has balanced `<p>`/`</p>` tags (`2`/`2`), `0` unescaped `<`/`>`, `0` malformed entities; all `11` bibliographic `references` DOIs/arXiv IDs match [manuscript.tex](../manuscript.tex#L2408-L2524), plus `isSupplementedBy` GitHub URL.
  - [CITATION.cff](../CITATION.cff) matches CFF `1.2.0` fields, ORCID URI format, CC-BY-4.0 SPDX identifier, release date `2026-12-17`, and exact title across all 7 title occurrences in the package.
- **Leak scan (all 9 text files + raw PDF + all `101` FlateDecode PDF streams):**
  - `0` hits across all 9 text files and raw PDF bytes (`363,711` bytes).
  - All `101/101` streams in [manuscript.pdf](../manuscript.pdf) decompressed cleanly via `zlib` (`41` font/XRef streams, `60` non-font page/object streams including `4` `/ObjStm` streams).
  - `0` hits across all `60` non-font streams; the sole regex hit (`XXX` in stream `#68` / obj `638`) was verified to be raw binary Type1C font glyph data inside `XKCNTN+CMMI8`.
  - PDF metadata confirms `/Type /Page` count = `29`, `/CreationDate` = `(D:20261217000000-00'00')`, `/Creator` = `(LaTeX with hyperref)`, `/Producer` = `(xdvipdfmx (0.1))`, UTF-16BE `/Author` = `Daniel Fredriksen`, clean `/Title` and bookmarks, and `12` clean `/URI` links (`11` bibliography DOIs/arXiv links + ORCID).

### 5. Mathematical, Code-Alignment, and Primary-Literature Checks
- Independently checked proof algebra, constants, boundary conditions, and code alignment for Proposition 1 (standing poly-time binary computability of $T(n)$, Shor+AKS, bounded-period separation, zero-tail $\mathrm{IP}_k$/literal $\mathrm{PARITY}_k$ with $l \equiv 1 - H \pmod{M_{\mathrm{crt}}}$), Theorem 1 & Lemmas 1–2 (Rosser–Schoenfeld $\lambda \ge 128$, without-replacement collision entropy, Haussler–Long shattering, odd-modulus orientation, $\mathrm{UDISJ}$ reduction), Corollary 1 (uniform private-set bound, $4f^2$-segment coloring, growing-read $r = \lfloor \log_2\log_2 n\rfloor$), Theorem 2 (variable-low-block tail, zero-tail $\mathrm{GIP}_{d,k_*}$, Viola 2015 Thm. 5 $\mathrm{MAJ}\circ\mathrm{PTF}_\ell$ bound), Lemma 3, Theorem 3 & Proposition 2 (signed-CRT planting, backward predecessor charging, $B \ge 22$ threshold, dual-Bessel signed-rectangle checkpoints, linear-window $B = \Theta_g(n)$ streaming/read-$k$, worst-case-over-input random-order streaming, periodic Gram counterexample $8925/128$), Lemma 4, Theorem 4 & Proposition 3 (carry-free modular-inverse blocks, field-independent $\mathrm{MAJ}$ barrier, $768\sqrt{N_{\mathrm{sym}}}$ single-chain construction, Lucas prime-power gates, finite dual prerequisites $D_\ell < m$ and $M(\eta_{\mathrm{proj}} + \frac{1}{64(m+1)}) < 1/4$, bias-accounted rounding), and Theorems 5–6 (NOF diagonal-resonance $81009/1024 > 1$, finite carry-free block transfer, $1/256 < 1/128$ short-block control, $O(\sqrt{m\lambda}) = O(\sqrt{n})$ contamination-envelope ceiling, and matched prime-power Lucas $\mathrm{MOD}_6$ exact degree $q^a$ over $\mathbb{F}_q$ with uncoupled $u = 7, q = 2$ degree-$5$ control).
- Spot-checked primary-literature DOIs and results via read-only web search (`Alon-Maass 1988` `10.1016/0022-0000(88)90002-5`, `Allender-Saks-Shparlinski 2001` `10.1006/jcss.2000.1725`, `Lee-Shraibman 2009` `10.1561/0400000040`, `Viola 2015` Thm. 5, `Srinivasan-Tripathi-Venkitesh 2021` `10.1137/19M1294162`, `Kalyanasundaram-Schnitger 1992` `10.1137/0405044`, `Razborov 1992` `10.1016/0304-3975(92)90260-M`, `Natarajan 1989` `10.1007/BF00114804`, and `Rosser-Schoenfeld 1962` `10.1215/ijm/1255631807`); all matched their cited papers and formulations.

### 6. Limitations / Operations Explicitly Not Performed
- **No Lean 4 formalization check:** No Lean code exists (`formal_coverage = 0`); [lean-certification-plan.md](../lean-certification-plan.md) is prospective only.
- **Single host Python version:** Executed on Python `3.14.10` (Python `3.13.7` mentioned in `README.md` was not separately installed/tested on this host).
- **No PyYAML schema validator installed:** `CITATION.cff` was validated by manual structural inspection against CFF `1.2.0` rather than an external YAML/CFF validator library.
- **No external git, publishing, or subagent operations:** Zero edits, zero git commands, zero external publication actions, and zero subagents were used; helper audit scripts were written strictly inside the conversation scratch folder outside the frozen directory.
