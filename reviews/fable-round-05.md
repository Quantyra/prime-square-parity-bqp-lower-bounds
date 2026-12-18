Review is complete; here is the report. The session was in plan mode, so I delivered the read-only review directly and wrote or modified nothing.

# Round-05 Proofs-and-Quantifiers Review — `prime-square-parity-bqp-lower-bounds`

**Lens:** fable (proofs and quantifiers) · **Frozen commit:** `19a0a73223e8fd7e184453f9e6c4ff4271e7c6f6`

## 1. Verdict

**GO-WITH-NOTES**

## 2. Severity tally

`BLOCKER: 0 | MAJOR: 0 | MINOR: 4`

I found no error in any theorem, lemma, proposition or corollary. Every proof step I could check by hand holds, taking the cited external theorems as given. The four MINOR findings concern how the executable evidence is framed, the title, and small unstated steps. Seven further NOTES are untallied.

## 3. Findings

Line numbers are given for `manuscript.tex` lines 1–631, which I re-read from the frozen copy. Later material is cited by label and anchor text, because the numbered read stopped at line 631 of 2527.

### 1. MINOR — The headline check count overstates the evidential weight

- **Where:** `manuscript.tex:150–151` (abstract), §6 item 4, README "Reproducibility", `.zenodo.json` description.
- **What:** The total 136,673 and the per-part breakdown (7 / 75 / 119,450 / 664 / 11,249 / 5,228) are correct; I reproduced them by statically counting every `check()` call. The wrappers disclose only the 115,830-check T=4 sweep (84.8%). Eight loops in fact supply 133,107 checks (97.4%):

| Check code | Count | Nature |
|---|---|---|
| `S2_W16_BOX` + `S2_ORIENTED_TT` | 115,830 | T=4 sweep (disclosed) |
| `S4_MAJ_TEL_STEP` | 5,151 | only 101 distinct inequalities; j=1 is rechecked 101 times |
| `S5_CUBE_ALT` | 4,096 | linear identity, true by construction |
| `S4_SYM_SAMPLE` | 4,033 | elementary inequality N ≤ 127⌊N/64⌋ |
| `S2_HYPERGEOM` | 3,310 | J ≤ 20 only, for an inequality proved analytically |
| `S3_DIAG_CORNERS` | 496 | tests (i,j) ∉ {(i,i)} for i ≠ j |
| `S5_MAJ7_BAL_EQ` | 128 | integer tautology (2w ≥ 7) ⇔ (w ≥ 4) |
| `S4_SYM_BASE` | 63 | N² < 64N for N < 64 |

- **Fix:** Publish this per-family breakdown next to the count, or drop the raw number from the abstract. Hoist `S4_MAJ_TEL_STEP` out of the outer loop.

### 2. MINOR — Several central quantitative claims have no executable counterpart

- **Where:** `verify.py` Parts 2–5 against Theorem `thm:scatter`, Theorem `thm:nof-obs`(3), Lemma `lem:circuit-tools`(3), Proposition `prop:periodic`.
- **What:** Nothing is falsely claimed, but the correspondence is thinner than "parameter-budget certificates" suggests.
  - **Gram bound (Theorem 3(1)–(2)):** Part 3 is integer parameter arithmetic only. No Gram entry, transition count or the cosine bound `eq:backward` is ever evaluated.
  - **Block transfer (`eq:block-transfer`):** Not tested on any instance. Only the complete-CRT moment and the 1-bit control are computed.
  - **Lemma 4(3):** The combiner check runs at N=16, below the lemma's N ≥ 64 recursion threshold. It uses γ=1/8 rather than the lemma's γ_i, and ideal bits for P_lo and P_hi. Sampling, Chebyshev, and the multi-level degree induction are untested.
  - **Proposition 2:** In `weighted_and_binom_histograms`, the weights `pow(2, i*d_ord, q)` are all 1. `hist_w == hist_b` therefore compares a popcount histogram to binomials. The circulant-eigenvalue step is not checked.
  - **`S2_JOINT_CTRL`:** The check `4096/5 ≤ 1536 ≤ 8·4^6` is arithmetic with no stated model instance.
  - **Lemmas 1–2, Theorem 1, Corollary 1:** Exercised only at T=4, λ=2 (disclosed).
- **Fix:** Add an explicit not-covered list to §6 item 4 and the README. Label the N=16 check "outside the recursion regime", as is already done for the T=4 sweeps. Document or delete `S2_JOINT_CTRL`.

### 3. MINOR — The title omits "oblivious"

- **Where:** `manuscript.tex:8,47`; README H1; `CITATION.cff` (two places); `.zenodo.json` title; Lean plan.
- **What:** Every branching-program result requires an oblivious, fixed, coin-independent schedule. The abstract itself lists adaptive read-2 as open (`manuscript.tex:107–111`). The title is the one place a reader can take away a stronger claim.
- **Fix:** Use "Oblivious Read-k Branching-Program" and propagate to all wrappers.

### 4. MINOR — Small unstated steps and notation clashes (none affects a result)

- **(a) Progression hit probability.** The bound "≤ q⁻² + 2M/2^h" is used as an exact inequality in non-asymptotic statements (`manuscript.tex:343–344`, Lemma 4(1) proof, Theorem 2 first tail bullet). It holds exactly when X = 2^h/M ≥ 9/4, which is true at every use. Add the one-line derivation.
- **(b) Corollary 1, case f=0.** The step ⌊|U₀|/2⌋ ≥ n/(4(r+1)) needs n ≥ 6r+12, not just n ≥ 6. This is implied by the k ≥ 64 hypothesis; say so.
- **(c) Lemma 4(2), exact-degree display.** The exponent sum is ≤ 2d(d+1)/h₀, which is ≤ 4d²/h₀ only for d ≥ 1. The case d=0 is trivial; state it.
- **(d) Theorem 3(2).** "I covers w disjoint windows" is undefined, and I need not contain the windows. State the predecessor condition as the definition.
- **(e) Lemma 3(1).** E_err is used but never defined.
- **(f) Symbol reuse.** d₀ is a probabilistic degree in the Lemma 4(2) proof and a circuit depth in Theorem 4 and `eq:wp-beta`. D_tot sits beside D = 4T². Rename one of each.

### NOTES (untallied)

- **N1 — 7-bit witness range.** In 75 ≡ 111 (mod 36), the period P=36 exceeds 2^{n−2}=32 (`manuscript.tex:363–366` against `231–233`). It is correctly labelled "small-modulus non-determination", but it is not an instance of Proposition 1(3). The Lean plan should not list it as one.
- **N2 — Table `tab:wp-budgets`.** The PASS row certifies only S ≤ 2^1024 ≈ m, at n ≈ 2^1035 bits (β ≈ 0.01). The FAIL rows show the criterion is vacuous at m = 2^256−1 even for S = 2^16. The caption should say this is parameter arithmetic, not evidence at feasible sizes.
- **N3 — Viola citation.** `viola15` is cited without a theorem number. The proof needs only cost O_ℓ(log n + log 1/ε), pointwise error, real weights, and an arbitrary (ℓ+1)-part partition. The manuscript's prefactor is (ℓ+1)log(ℓ+1), while the review brief says ℓ log ℓ. I did not consult the primary literature; this is for the Grok lens to pin down.
- **N4 — Unverifiable README claims.** "Python 3.14.10", the "~2–6 seconds" runtime, the PDF SHA-256 and the 29-page count cannot be checked in this lens.
- **N5 — "6-copy" label.** The remark after Proposition 3 and `S4_SIGN_LIFT` say "6-copy", but the code replicates 5 features against threshold 3.
- **N6 — 34-bit witness.** 197 and 1176 share bit 7, so that bit of N′ equals ¬x. The manuscript's wording ("carry-free across the two blocks… still a literal projection", `manuscript.tex:382–383`) is correct. No change needed.
- **N7 — Wrapper consistency.** I compared README, `CITATION.cff`, `.zenodo.json` and the Lean plan against the manuscript claim by claim. Every constant, hypothesis, exponent, open-problem statement and status line matches. All four carry "BPP versus BQP remains strictly open" and `formal_coverage = 0`. I found no overclaim other than the title (finding 3).

## 4. Verification scope

**What I did.** I read the supplied packet in full and made two read-only `Read` calls on the frozen copy: `manuscript.tex` (lines 1–631 returned, matching the packet) and `LICENSE` (present, CC BY 4.0 text). I ran no shell commands, made no edits or git operations, used no subagents and contacted no external service.

**I did not execute `verify.py`.** Every statement about it comes from static reading. I found no `assert`, no `/` or `**`, no float literal, and no runtime bug on inspection.

**Proofs checked line by line:**
- Proposition 1(1)–(4).
- Lemmas 1–2, Theorem 1, Corollary 1(1)–(3).
- Theorem 2(1)–(3).
- Lemma 3, Theorem 3(1)–(3) including both random-order arguments, Proposition 2.
- Lemma 4(1)–(4), Theorem 4, Proposition 3.
- Theorem 5(1)–(3), Theorem 6(1)–(3).

**Numerical claims confirmed by hand:**
- The check total and per-part breakdown.
- All congruences for the 24-bit IP₂, 37-bit (u₀=294, u₁=300, l=1190) and GIP₃,₂ tables.
- The canonical boxes (0,3,0,18) and (0,1,0,2), A_pad=573, and the five UDISJ integers with the factorizations of (iii)–(v).
- Corollary 1's 208 pairs, E=13, |S_A|=|S_B|=8 and 15 alternations, via the two 8-cycles of the segment graph.
- Z = 258037/262144.
- J = 3,030 and 5,709 (from the known prime counts π(2^15), π(2^16), π(2^17), not re-sieved), and the derived s, B, w, L, n values.
- Table 2 bit lengths and minimal ℓ.
- The cube-flow count: I derived flow(Q) = Q⁴ − 8Q³ + 28Q² − 44Q + 23 independently. It gives 2,624 at Q=9 and, with the 12 planar-split terms, exactly 81009/1024.
- The eight contaminated multiples of 25, c₁₆ = 9829, c₇ = −8, and the periodic norms 8925/128, 9/8, 33/32.

**Taken on trust (requires execution):**
- Zero-tail (no unselected prime square) for every finite witness.
- The sweep counts 515/924, 3,431/3,432, 12,870/12,870, and 51 reversals / 204 unoriented failures.
- The signed-CRT loss 8,378.
- The exact large-binomial inequalities, which I only estimated by magnitude.

**Limitations.**
- Imported theorems were taken as stated and not checked against sources: Shor, AKS, Rosser–Schoenfeld, Håstad, Razborov/Kalyanasundaram–Schnitger, Natarajan/Haussler–Long, Babai–Nisan–Szegedy, Viola, Razborov–Smolensky, Lucas.
- `manuscript.pdf` was not in the packet and was not inspected.
- This is one informal AI audit pass. It is not a formal proof check or human peer review. Ordinary BPP versus BQP remains strictly open, and nothing here bears on it.
