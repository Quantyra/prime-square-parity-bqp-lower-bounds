#!/usr/bin/env python3
"""Self-contained zero-float exact verification script for:
  "Unconditional Communication, Deterministic Scattered Streaming, Read-k
   Branching-Program, and Weighted Threshold-of-PTF Lower Bounds for
   Single-Integer Prime-Square Parity in BQP"

Pure Python 3 standard library only (zero external packages).
Exact integer and Fraction arithmetic throughout, paired with a syntactic
AST safeguard (zero ast.Assert, zero ast.Div, zero ast.Pow, zero
float/complex literals, zero float/complex/eval/exec/round calls or
string-argument Fraction() calls, strictly 3-argument modular pow(), and
allowlisted stdlib imports; every verification guard uses check() raising
RuntimeError so execution under -O can never disable checks).

Run with:
    python -O -u -B -W error verify.py
    python -u -B -W error verify.py

Honesty & scope note:
  - formal_coverage = 0 (not Lean-formalized or externally peer-reviewed).
  - Ordinary total-language BPP versus BQP remains strictly open.
  - Standing computability hypothesis: T(n) >= 2 is computable in binary
    from 1^n in deterministic time polynomial in n (alongside log n = o(lambda),
    lambda = o(n)).
  - Imported asymptotic/analytic theorems (Shor factoring, AKS primality,
    Rosser-Schoenfeld explicit prime bounds, Hastad AC^0 parity,
    Kalyanasundaram-Schnitger / Razborov UDISJ, Natarajan / Haussler-Long
    multiclass Sauer-Shelah, Babai-Nisan-Szegedy cylinder discrepancy,
    Viola NOF PTF protocols, Razborov-Smolensky, and Lucas's
    theorem) are separated from the finite exact witnesses, symbolic
    regressions, and integer/rational parameter-budget certificates
    checked below.
"""

import ast
import sys
import time
from fractions import Fraction
from math import gcd, isqrt


CHECKS_RUN = 0


def check(cond, code, msg):
    """Fail-closed explicit guard (unaffected by -O; requires exact bool)."""
    global CHECKS_RUN
    if type(cond) is not bool:
        raise TypeError(f"[{code}] check condition must be exact bool: {msg}")
    if not cond:
        raise RuntimeError(f"[{code}] CHECK FAILED: {msg}")
    CHECKS_RUN += 1


# ============================================================================
# Exact integer & rational primitives (zero floats, zero ast.Div)
# ============================================================================

def ipow(base, exp):
    """Exact integer or Fraction exponentiation by squaring (exp >= 0)."""
    if type(exp) is not int or exp < 0:
        raise ValueError("ipow requires exact int exp >= 0")
    res = Fraction(1, 1) if type(base) is Fraction else 1
    cur = base
    e = exp
    while e > 0:
        if (e & 1) == 1:
            res = res * cur
        e >>= 1
        if e > 0:
            cur = cur * cur
    return res


def fdiv(num, den):
    """Exact Fraction division avoiding ast.Div."""
    if type(num) is int and type(den) is int:
        return Fraction(num, den)
    fn = num if type(num) is Fraction else Fraction(num, 1)
    fd = den if type(den) is Fraction else Fraction(den, 1)
    if fd.numerator == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(fn.numerator * fd.denominator, fn.denominator * fd.numerator)


def comb_exact(n, k):
    """Exact binomial coefficient C(n, k) in pure integer arithmetic."""
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def ceil_log2(val):
    """Exact ceil(log_2(val)) for integer val >= 1."""
    if type(val) is not int or val < 1:
        raise ValueError("ceil_log2 requires exact int >= 1")
    return (val - 1).bit_length()


def is_prime(n):
    """Deterministic trial-division primality test for exact integers."""
    if n < 2:
        return False
    if n == 2 or n == 3:
        return True
    if (n & 1) == 0 or (n % 3) == 0:
        return False
    d = 5
    lim = isqrt(n)
    while d <= lim:
        if (n % d) == 0 or (n % (d + 2)) == 0:
            return False
        d += 6
    return True


def sieve_primes_window(t_lo, t_hi):
    """Sieve all primes p with t_lo < p <= t_hi."""
    flags = bytearray(b"\x01") * (t_hi + 1)
    if t_hi >= 0:
        flags[0] = 0
    if t_hi >= 1:
        flags[1] = 0
    lim = isqrt(t_hi)
    for p in range(2, lim + 1):
        if flags[p]:
            start = p * p
            step = p
            flags[start:t_hi + 1:step] = bytearray((t_hi - start) // step + 1)
    out = []
    for p in range(max(2, t_lo + 1), t_hi + 1):
        if flags[p]:
            out.append(p)
    return tuple(out)


def square_prime_divisors_gt(n_val, t_cut):
    """Exact trial factorization returning (primes p > t_cut with p^2 | n, cofactor, g_{>T}(n))."""
    rem = n_val
    sq_gt = []
    # Factor out 2
    cnt = 0
    while (rem & 1) == 0:
        rem >>= 1
        cnt += 1
    if cnt >= 2 and 2 > t_cut:
        sq_gt.append(2)
    d = 3
    while d * d <= rem:
        if (rem % d) == 0:
            cnt = 0
            while (rem % d) == 0:
                rem //= d
                cnt += 1
            if cnt >= 2 and d > t_cut:
                sq_gt.append(d)
        d += 2
    # Any remaining prime factor rem > 1 appears with multiplicity 1.
    return (tuple(sq_gt), rem, len(sq_gt) & 1)


def ord_2_mod_odd(q):
    """Multiplicative order of 2 modulo odd integer q >= 3."""
    cur = 2 % q
    step = 1
    while cur != 1:
        cur = (cur * 2) % q
        step += 1
    return step


def det_int_small(mat):
    """Exact integer determinant for 1x1..4x4 integer matrices via cofactor expansion."""
    m = len(mat)
    if m == 1:
        return mat[0][0]
    if m == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = 0
    for c in range(m):
        val = mat[0][c]
        if val != 0:
            sub = tuple(
                tuple(mat[r][j] for j in range(m) if j != c)
                for r in range(1, m)
            )
            cof = det_int_small(sub)
            if (c & 1) == 1:
                total -= val * cof
            else:
                total += val * cof
    return total


def round_dyadic_nearest_even(frac_val, bits):
    """Exact nearest-even rounding of Fraction to a multiple of 2^(-bits)."""
    scale = 1 << bits
    scaled = frac_val * scale
    num = scaled.numerator
    den = scaled.denominator
    neg = num < 0
    anum = -num if neg else num
    q_int, r_int = divmod(anum, den)
    twice_r = 2 * r_int
    if twice_r > den or (twice_r == den and (q_int & 1) == 1):
        q_int += 1
    if neg:
        q_int = -q_int
    return Fraction(q_int, scale)


# ============================================================================
# PART 0: SELF-AUDIT OF ZERO-FLOAT / ZERO-ASSERT SOURCE HYGIENE
# ============================================================================

def verify_source_hygiene():
    """Parse this file's AST to verify strict zero-float/zero-assert hygiene and import allowlist."""
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    allowed_imports = {"ast", "sys", "time"}
    allowed_from = {("fractions", "Fraction"), ("math", "gcd"), ("math", "isqrt")}
    n_assert = 0
    n_div = 0
    n_pow = 0
    n_nonexact = 0
    n_nonexact_call = 0
    n_bad_pow = 0
    n_bad_import = 0
    for node in ast.walk(tree):
        nt = type(node)
        if nt is ast.Assert:
            n_assert += 1
        elif nt is ast.Div:
            n_div += 1
        elif nt is ast.Pow:
            n_pow += 1
        elif nt is ast.Constant:
            vt = type(node.value)
            if vt is float or vt is complex:
                n_nonexact += 1
        elif nt is ast.Call:
            fn = node.func
            if isinstance(fn, ast.Name):
                if fn.id in ("float", "complex", "eval", "exec", "round"):
                    n_nonexact_call += 1
                elif fn.id == "Fraction" and any(
                    isinstance(a, ast.Constant) and isinstance(a.value, str) for a in node.args
                ):
                    n_nonexact_call += 1
                elif fn.id == "pow" and (len(node.args) != 3 or len(node.keywords) != 0):
                    n_bad_pow += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in ("float", "complex", "pow", "eval", "exec", "round"):
                n_nonexact_call += 1
        elif nt is ast.Import:
            for alias in node.names:
                if alias.name not in allowed_imports or alias.asname is not None:
                    n_bad_import += 1
        elif nt is ast.ImportFrom:
            if node.level != 0:
                n_bad_import += 1
            else:
                for alias in node.names:
                    if (node.module, alias.name) not in allowed_from or alias.asname is not None:
                        n_bad_import += 1
    check(n_assert == 0, "HYG_NO_ASSERT", f"found {n_assert} assert statements")
    check(n_div == 0, "HYG_NO_DIV", f"found {n_div} float-division operators")
    check(n_pow == 0, "HYG_NO_POW", f"found {n_pow} power operators")
    check(n_nonexact == 0, "HYG_NO_FLOAT_CONST", f"found {n_nonexact} float/complex literals")
    check(n_nonexact_call == 0, "HYG_NO_FLOAT_CALL", f"found {n_nonexact_call} disallowed float/complex/eval/exec/round/str-Fraction calls")
    check(n_bad_pow == 0, "HYG_POW_3ARG", f"found {n_bad_pow} non-3-arg pow() calls")
    check(n_bad_import == 0, "HYG_IMPORT_ALLOWLIST", f"found {n_bad_import} disallowed imports")
    print(
        "  [PASS] Part 0 (Syntactic AST safeguard): 0 ast.Assert, 0 ast.Div, 0 ast.Pow, "
        "0 float/complex/eval/exec/round/str-Fraction, strictly 3-arg pow(), allowlisted stdlib imports."
    )


# ============================================================================
# PART 1: SURROGATE IMMUNITY & ZERO-TAIL IP / PARITY PROJECTIONS (SECTION 1)
# ============================================================================

def verify_section1_surrogates():
    """Verify same-length small-modulus separation, 24-bit IP_2, 37-bit symbolic CRT parity, and 34-bit witness."""
    t_win = 4  # Standing prime window P = (4, 8] cap P = {5, 7}
    check(t_win < 5 <= 2 * t_win and t_win < 7 <= 2 * t_win, "S1_WINDOW_T4", "primes 5, 7 lie in (T, 2T] for T=4")
    check(sieve_primes_window(t_win, 2 * t_win) == (5, 7), "S1_WINDOW_EXACT", "complete T=4 prime window is exactly (5, 7)")

    # 1. Same-length (7-bit) small-modulus congruence non-determination: 75 == 111 (mod 36)
    check((75).bit_length() == 7 and (111).bit_length() == 7, "S1_CONG36_LEN", "75 and 111 are both 7-bit in [64, 128)")
    check((75 % 36) == (111 % 36), "S1_CONG36", "75 == 111 (mod 36)")
    sq75, _, g75 = square_prime_divisors_gt(75, t_win)
    sq111, _, g111 = square_prime_divisors_gt(111, t_win)
    check(sq75 == (5,) and g75 == 1 and sq111 == () and g111 == 0, "S1_CONG36_VALS", "g_{>4}(75)=1 != 0=g_{>4}(111)")

    # 2. Exact 24-bit zero-tail IP_2 submatrix for g_{>4} (H=4096, p0=5, p1=7 in (4, 8])
    a_vals = (3256, 3131, 2962, 2837)
    b_vals = (1222, 47, 1173, 1223)
    h_half = 4096
    ip_hits = 0
    for x in range(4):
        x1, x2 = (x >> 1) & 1, x & 1
        for y in range(4):
            y1, y2 = (y >> 1) & 1, y & 1
            n_val = a_vals[x] * h_half + b_vals[y]
            check(n_val.bit_length() == 24, "S1_IP24_BITS", f"N={n_val} must be 24-bit")
            sq_gt, _, g_val = square_prime_divisors_gt(n_val, t_win)
            exp_sq = []
            if (x1 & y1) == 1:
                exp_sq.append(5)
            if (x2 & y2) == 1:
                exp_sq.append(7)
            exp_ip = (x1 & y1) ^ (x2 & y2)
            check(sq_gt == tuple(exp_sq) and g_val == exp_ip, "S1_IP24_MATCH", f"IP_2 mismatch at ({x},{y})")
            ip_hits += g_val
    # Truncated surrogate g_{>4, <=4} === 0 errs on all 6 ones of IP_2: 6/16 = 1/2 - 1/8
    check(Fraction(ip_hits, 16) == Fraction(1, 2) - Fraction(1, 8), "S1_IP24_SURR_ERR", "surrogate error on IP_2 = 6/16")

    # 3. Algebraic CRT literal-parity regression (Proposition 1(4): l == 1 - H mod M_crt, T=4, P={5,7} in (4,8])
    #    Note: h_par=12, n=37 tests the algebraic CRT recipe with exhaustively verified zero tail (outside asymptotic h_par >= 7n/8)
    p_sym = (5, 7)
    q_sym = (25, 49)
    m_sym = 25 * 49
    w0_sym = ceil_log2(m_sym) + 1
    hpar_sym = 12
    n_sym = 1 + hpar_sym + 2 * w0_sym
    big_h_sym = 1 << (n_sym - 1)
    check(w0_sym == 12 and n_sym == 37 and m_sym < (1 << w0_sym), "S1_SYM_PARAMS", "w_0=12, n=37, M_crt < 2^{w_0}")
    # Solve u_i * 2^{h_par + i*w0} == -1 (mod q_i) and u_i == 0 (mod q_j, j != i)
    u_sym = []
    for idx in range(2):
        qi = q_sym[idx]
        qj = q_sym[1 - idx]
        shift_i = hpar_sym + idx * w0_sym
        target_qi = (-pow(pow(2, shift_i, qi), -1, qi)) % qi
        t_i = (target_qi * pow(qj % qi, -1, qi)) % qi
        u_i = qj * t_i
        check(
            0 <= u_i < m_sym
            and ((u_i * pow(2, shift_i, qi)) % qi) == (qi - 1)
            and (u_i % qj) == 0,
            "S1_SYM_UI",
            f"symbolic CRT coefficient u_{idx} verified",
        )
        u_sym.append(u_i)
    check(tuple(u_sym) == (294, 300), "S1_SYM_COEFFS", "published CRT coefficients (294, 300)")
    # Low offset congruence l == 1 - H (mod M_crt), searching deterministically for first clean zero-tail l in [0, 2^{h_par})
    l_res = (1 - big_h_sym) % m_sym
    clean_l = None
    l_cand = l_res
    while l_cand < (1 << hpar_sym):
        ok_all = True
        for x0 in (0, 1):
            for x1 in (0, 1):
                nv = big_h_sym + l_cand + x0 * (u_sym[0] << hpar_sym) + x1 * (u_sym[1] << (hpar_sym + w0_sym))
                sq_gt, _, _ = square_prime_divisors_gt(nv, t_win)
                exp_sq = tuple(p_sym[idx] for idx, bit in ((0, x0), (1, x1)) if bit == 1)
                if sq_gt != exp_sq:
                    ok_all = False
                    break
            if not ok_all:
                break
        if ok_all:
            clean_l = l_cand
            break
        l_cand += m_sym
    check(clean_l is not None and 0 <= clean_l < (1 << hpar_sym), "S1_SYM_CLEAN_L", "found clean symbolic l == 1 - H mod M_crt")
    check(clean_l == 1190 and ((clean_l + big_h_sym - 1) % m_sym) == 0, "S1_SYM_OFFSET", "published clean CRT offset l=1190")
    sym_hits = 0
    for x0 in (0, 1):
        for x1 in (0, 1):
            nv = big_h_sym + clean_l + x0 * (u_sym[0] << hpar_sym) + x1 * (u_sym[1] << (hpar_sym + w0_sym))
            check(nv.bit_length() == n_sym, "S1_SYM_NBITS", "symbolic N(x) in [H, 2H)")
            check((nv % 25) == (1 - x0) and (nv % 49) == (1 - x1), "S1_SYM_RES", "N(x) == 1 - x_i (mod p_i^2)")
            sq_gt, _, g_val = square_prime_divisors_gt(nv, t_win)
            exp_sq = tuple(p_sym[idx] for idx, bit in ((0, x0), (1, x1)) if bit == 1)
            check(sq_gt == exp_sq and g_val == (x0 ^ x1), "S1_SYM_PARITY", "symbolic CRT parity exact with zero tail")
            sym_hits += g_val
    check(Fraction(sym_hits, 4) == Fraction(1, 2), "S1_SYM_SURR_ERR", "symbolic parity surrogate error = 1/2")

    # 4. Separate 34-bit finite carry-free literal parity witness (local convention N' == x mod 25, y mod 49)
    par_hits = 0
    check(197 + 1176 < 2048 and 975 < 2048, "S1_PAR34_NOCARRY", "zero interblock carries in 11-bit fields")
    for x in (0, 1):
        for y in (0, 1):
            n_val = 2082 * (2048 * 2048) + 197 + 1176 * x + 975 * 2048 * y
            check(n_val.bit_length() == 34 and (n_val % 4) == 1, "S1_PAR34_LEN", f"34-bit N'={n_val} == 1 mod 4")
            # N' == x (mod 25), y (mod 49): x=0 -> 5^2|N', y=0 -> 7^2|N', XOR = (1-x)^(1-y) = x^y
            check((n_val % 25) == x and (n_val % 49) == y, "S1_PAR34_RES", "N' == x mod 25 and y mod 49")
            sq_all, _, g_all = square_prime_divisors_gt(n_val, 1)
            sq_gt4, _, g_gt4 = square_prime_divisors_gt(n_val, t_win)
            exp_sq = []
            if x == 0:
                exp_sq.append(5)
            if y == 0:
                exp_sq.append(7)
            check(sq_all == tuple(exp_sq) and sq_gt4 == tuple(exp_sq), "S1_PAR34_PRIMES", "exact repeated primes")
            check(g_all == (x ^ y) and g_gt4 == (x ^ y), "S1_PAR34_XOR", "g(N') = g_{>4}(N') = x ^ y")
            par_hits += g_gt4
    check(Fraction(par_hits, 4) == Fraction(1, 2), "S1_PAR34_SURR_ERR", "truncated surrogate error on parity = 1/2")
    print(
        f"  [PASS] Part 1 (Section 1): T=4 window {{5,7}}, 75==111(mod 36, 7-bit), 24-bit IP_2 (16/16, surr 6/16), "
        f"37-bit symbolic CRT parity (l={clean_l}, 4/4), 34-bit witness (4/4, surr 1/2)."
    )


# ============================================================================
# PART 2: UNIVERSAL BALANCED COMMUNICATION & UDISJ CRT SHATTERING (SECTION 2)
# ============================================================================

def find_lex_box_25_49(mask, width, shift_h):
    """Find lexicographically smallest binary box (u0, u1, v0, v1) mod (25, 49) realized by a balanced mask."""
    bits = []
    for pos in range(width):
        if ((mask >> pos) & 1) == 1:
            bits.append(pos + shift_h)
    k_bits = len(bits)
    w25 = [pow(2, b, 25) for b in bits]
    w49 = [pow(2, b, 49) for b in bits]
    row_bits = [0] * 25
    n_sub = 1 << k_bits
    sums25 = [0] * n_sub
    sums49 = [0] * n_sub
    for i in range(k_bits):
        step = 1 << i
        a25 = w25[i]
        a49 = w49[i]
        for j in range(step):
            s25 = sums25[j] + a25
            if s25 >= 25:
                s25 -= 25
            s49 = sums49[j] + a49
            if s49 >= 49:
                s49 -= 49
            sums25[j + step] = s25
            sums49[j + step] = s49
    for idx in range(n_sub):
        row_bits[sums25[idx]] |= 1 << sums49[idx]
    for u0 in range(25):
        m0 = row_bits[u0]
        if m0.bit_count() < 2:
            continue
        for u1 in range(u0 + 1, 25):
            common = m0 & row_bits[u1]
            if common.bit_count() >= 2:
                low0 = common & -common
                v0 = low0.bit_length() - 1
                rem = common ^ low0
                low1 = rem & -rem
                v1 = low1.bit_length() - 1
                return (u0, u1, v0, v1)
    return None


def verify_section2_universal_comm():
    """Verify Rosser-Schoenfeld, hypergeometric & Haussler-Long bounds, 12,870 boxes, 102,960 checks, and 5 UDISJ witnesses."""
    # 1. Rosser-Schoenfeld exact rational inequality certifying J > 2^(lambda-1)/lambda for lambda >= 128
    rs_margin = Fraction(254, 128) - Fraction(125506, 100000)
    exp_07 = (
        Fraction(1, 1)
        + Fraction(7, 10)
        + Fraction(49, 200)
        + Fraction(343, 6000)
        + Fraction(2401, 240000)
    )
    check(rs_margin == Fraction(145863, 200000) and rs_margin > Fraction(7, 10), "S2_RS_MARGIN", "RS factor > 0.7")
    check(exp_07 == Fraction(482921, 240000) and exp_07 > Fraction(2, 1), "S2_RS_EXP07", "exp(0.7) > 2 => 0.7 > ln 2")

    # 2. Hypergeometric without-replacement inequality C(d,s)/C(J,s) <= (d/J)^s for 1 <= J <= 20
    hg_checked = 0
    for j_val in range(1, 21):
        for d_val in range(j_val + 1):
            for s_val in range(j_val + 1):
                lhs = Fraction(comb_exact(d_val, s_val), comb_exact(j_val, s_val))
                rhs = ipow(Fraction(d_val, j_val), s_val)
                check(lhs <= rhs, "S2_HYPERGEOM", f"hypergeometric failed at J={j_val}, d={d_val}, s={s_val}")
                hg_checked += 1
    check(hg_checked == 3310, "S2_HYPERGEOM_CNT", "3,310 hypergeometric checks for 1 <= J <= 20")

    # 3. Haussler-Long exact integer bound at lambda=16, s=8, d=1, D=2^34
    d34 = 1 << 34
    hl_exact = 1 + 8 * ((d34 * (d34 - 1)) // 2)
    hl_upper = (1 << 8) * d34 * d34
    check(hl_exact < hl_upper and hl_upper == (1 << 76) and hl_upper < (1 << 94), "S2_HL_BOUND", "1 + 8*C(2^34,2) < 2^76 < 2^94")

    # 4. Exponent slack 1/6 - 3/64 = 23/192 and omitted-factor density controls
    check(Fraction(1, 6) - Fraction(3, 64) == Fraction(23, 192), "S2_TAIL_SLACK", "1/6 - 3/64 = 23/192")
    pad_cnt = len([x for x in range(256) if (x % 35) == 34])
    check(pad_cnt == 7 and Fraction(256, 7) > 35 and Fraction(256, 7) <= 70, "S2_PAD_CTRL", "256/7 in (35, 70]")
    check(Fraction(4096, 5) > 256 and Fraction(4096, 5) <= 1536 and 1536 <= 32768, "S2_JOINT_CTRL", "4096/5 <= 1536 <= 8*4^6")

    # 5. Exhaustive W=12, W=14, and W=16 (h=15) balanced masks mod (25, 49):
    #    W=12: 515/924; W=14: 3,431/3,432; W=16: 12,870/12,870 boxes & 6,435 partitions
    for width_cmp, exp_tot, exp_ok in ((12, 924, 515), (14, 3432, 3431)):
        half_w = width_cmp // 2
        tot_w = 0
        ok_w = 0
        for mask in range(1 << width_cmp):
            if mask.bit_count() == half_w:
                tot_w += 1
                if find_lex_box_25_49(mask, width_cmp, 15) is not None:
                    ok_w += 1
        check(
            tot_w == exp_tot and ok_w == exp_ok,
            f"S2_W{width_cmp}_BOXES",
            f"W={width_cmp}: {ok_w}/{tot_w} != {exp_ok}/{exp_tot}",
        )

    boxes = {}
    mask_count = 0
    box_count = 0
    for mask in range(1 << 16):
        if mask.bit_count() == 8:
            mask_count += 1
            bx = find_lex_box_25_49(mask, 16, 15)
            check(bx is not None, "S2_W16_BOX", f"mask {mask} missing binary box")
            boxes[mask] = bx
            box_count += 1
    check(mask_count == 12870 and box_count == 12870, "S2_W16_12870", "all 12,870 balanced masks contain a 2-coord box")

    full16 = (1 << 16) - 1
    parts = 0
    tt_checks = 0
    rev_25 = 0
    rev_49 = 0
    unoriented_fails = 0
    for mask_a, ba in boxes.items():
        if (mask_a & 1) == 0:
            continue  # Canonical representative: bit 15 in S_A (6,435 unordered partitions)
        parts += 1
        bb = boxes[full16 ^ mask_a]
        # ba = (a0, a1, c0, c1), bb = (b0, b1, d0, d1)
        a0, a1, c0, c1 = ba
        b0, b1, d0, d1 = bb
        # Check whether unoriented sum vanishes on (0,0) when A_pad fixes (1,1)
        need_rev_25 = ((a0 - a1 + b0 - b1) % 25) == 0
        need_rev_49 = ((c0 - c1 + d0 - d1) % 49) == 0
        if need_rev_25:
            rev_25 += 1
        if need_rev_49:
            rev_49 += 1
        # Unoriented truth-table failures across all 16 pairs (x0, x1, y0, y1)
        a_arr = (a0, a1)
        b_arr_un = (b0, b1)
        c_arr = (c0, c1)
        d_arr_un = (d0, d1)
        b_arr = (b1, b0) if need_rev_25 else (b0, b1)
        d_arr = (d1, d0) if need_rev_49 else (d0, d1)
        pad25_un = (-(a_arr[1] + b_arr_un[1])) % 25
        pad49_un = (-(c_arr[1] + d_arr_un[1])) % 49
        pad25 = (-(a_arr[1] + b_arr[1])) % 25
        pad49 = (-(c_arr[1] + d_arr[1])) % 49
        for x0 in (0, 1):
            for x1 in (0, 1):
                for y0 in (0, 1):
                    for y1 in (0, 1):
                        tt_checks += 1
                        ok25_un = (((a_arr[x0] + b_arr_un[y0] + pad25_un) % 25) == 0) == ((x0 & y0) == 1)
                        ok49_un = (((c_arr[x1] + d_arr_un[y1] + pad49_un) % 49) == 0) == ((x1 & y1) == 1)
                        if not (ok25_un and ok49_un):
                            unoriented_fails += 1
                        ok25 = (((a_arr[x0] + b_arr[y0] + pad25) % 25) == 0) == ((x0 & y0) == 1)
                        ok49 = (((c_arr[x1] + d_arr[y1] + pad49) % 49) == 0) == ((x1 & y1) == 1)
                        check(ok25 and ok49, "S2_ORIENTED_TT", "oriented coordinatewise truth table failed")
    check(parts == 6435 and tt_checks == 102960, "S2_PARTS_102960", "6,435 partitions, 102,960 checks, 0 failures")
    check((rev_25, rev_49, unoriented_fails) == (0, 51, 204), "S2_REV_51_204", "canonical lex: 51 reversals, 204 unoriented fails")

    # 6. Five factored finite UDISJ witnesses on canonical split Alice {15..22}, Bob {23..30}, T=4
    ba_can = boxes[0x00FF]
    bb_can = boxes[0xFF00]
    check(ba_can == (0, 3, 0, 18) and bb_can == (0, 1, 0, 2), "S2_CANON_BOXES", "canonical boxes (0,3,0,18) & (0,1,0,2)")
    # Locate exact Alice & Bob realizations directly
    xa_map = {}
    for m in range(256):
        val = m << 15
        key = (val % 25, val % 49)
        if key not in xa_map:
            xa_map[key] = val
    xb_map = {}
    for m in range(256):
        val = m << 23
        key = (val % 25, val % 49)
        if key not in xb_map:
            xb_map[key] = val
    xa_00, xa_01, xa_11 = xa_map[(0, 0)], xa_map[(0, 18)], xa_map[(3, 18)]
    xb_11 = xb_map[(1, 2)]
    check(
        xa_00 == 0 and xa_01 == 819200 and xa_11 == 7241728 and xb_11 == 1442840576,
        "S2_UDISJ_WORDS",
        "derived Alice & Bob integer realizations",
    )
    a_pad = -1
    for c in range(1225):
        if ((c + (1 << 31) + 3 + 1) % 25) == 0 and ((c + (1 << 31) + 18 + 2) % 49) == 0:
            a_pad = c
            break
    check(a_pad == 573, "S2_APAD_573", "A_pad = 573 mod 1225")
    check(
        (10373 % 1225) == a_pad
        and (12823 % 1225) == a_pad
        and 10373 < (1 << 15)
        and 12823 < (1 << 15),
        "S2_LPAD_SEC",
        "secondary L_pad witnesses 10373 and 12823 satisfy === 573 (mod 1225) and < 2^15",
    )
    n1 = (1 << 31) + xa_00 + xb_11 + 573
    n2 = (1 << 31) + xa_01 + xb_11 + 573
    n3 = (1 << 31) + xa_11 + xb_11 + 10373
    n4 = (1 << 31) + xa_00 + xb_11 + 12823
    n5 = (1 << 31) + xa_01 + xb_11 + 10373
    sq1, _, g1 = square_prime_divisors_gt(n1, 4)
    sq2, _, g2 = square_prime_divisors_gt(n2, 4)
    sq3, rem3, g3 = square_prime_divisors_gt(n3, 4)
    sq4, _, g4 = square_prime_divisors_gt(n4, 4)
    sq5, _, g5 = square_prime_divisors_gt(n5, 4)
    check(
        n1 == 3590324797 and sq1 == () and g1 == 0
        and n2 == 3591143997 and sq2 == (7,) and g2 == 1
        and n3 == 3597576325 and sq3 == (5, 7) and rem3 == 2936797 and is_prime(2936797) and g3 == 0
        and n4 == 3590337047 and sq4 == (11,) and g4 == 1
        and n5 == 3591153797 and sq5 == (7, 11) and g5 == 0,
        "S2_FIVE_UDISJ",
        "all 5 factored UDISJ / double-intersection / two-sided-toggle witnesses exact",
    )

    # 7. Corollary 1 brute-force 4f^2-segment coloring check on a 16-variable interleaved read-2 schedule (f=2, b=16)
    sched_r2 = tuple(range(16)) + tuple((5 * i) % 16 for i in range(16))
    sig_r2 = [0] * 16
    for seg_idx in range(16):
        for var_u in sched_r2[2 * seg_idx : 2 * seg_idx + 2]:
            sig_r2[var_u] |= 1 << seg_idx
    disj_pairs = sum(1 for u in range(16) for v in range(16) if (sig_r2[u] & sig_r2[v]) == 0)
    check(disj_pairs == 208 and disj_pairs >= 128, "S2_COR1_DISJ", "disjoint-signature pairs 208 >= (1/2)*16^2")
    tot_ab_prod = 0
    best_prod = -1
    best_mask = 0
    for cmask in range(1 << 16):
        comp_m = 0xFFFF ^ cmask
        cnt_a = 0
        cnt_b = 0
        for u in range(16):
            su = sig_r2[u]
            if (su & comp_m) == 0:
                cnt_a += 1
            elif (su & cmask) == 0:
                cnt_b += 1
        pr_ab = cnt_a * cnt_b
        tot_ab_prod += pr_ab
        if pr_ab > best_prod:
            best_prod = pr_ab
            best_mask = cmask
    check(
        Fraction(tot_ab_prod, 1 << 16) == Fraction(13, 1) and Fraction(tot_ab_prod, 1 << 16) >= Fraction(8, 1),
        "S2_COR1_EXP",
        "exact brute-force E[|A||B|] = 13 >= (1/2)*16^2*4^-2 = 8",
    )
    best_comp = 0xFFFF ^ best_mask
    sa_r2 = {u for u in range(16) if (sig_r2[u] & best_comp) == 0}
    sb_r2 = {u for u in range(16) if (sig_r2[u] & best_mask) == 0}
    owners_r2 = [0 if u in sa_r2 else 1 for u in sched_r2 if (u in sa_r2 or u in sb_r2)]
    alts_r2 = sum(1 for idx in range(1, len(owners_r2)) if owners_r2[idx] != owners_r2[idx - 1])
    check(
        len(sa_r2) == 8 and len(sb_r2) == 8 and sa_r2.isdisjoint(sb_r2) and alts_r2 == 15,
        "S2_COR1_PART",
        "best segment coloring gives disjoint |S_A|=|S_B|=8 with exact 15 <= 15 alternations",
    )

    # 8. Theorem 2 variable-low-block charging inequalities & finite 37-bit zero-tail GIP_{3,2} witness (T=4, p=5,7)
    for m_b in range(40, 61):
        check(8 * (m_b // 4) >= m_b + 32, "S2_THM2_ACUT", f"a_cut/2 >= m_blk/16 + 2 at m_blk={m_b}")
        for h_idx in range(2, 7):
            check(
                h_idx * (m_b + 32) <= 4 * (h_idx - 1) * m_b,
                "S2_THM2_CHARGE",
                f"h/(h-1)*(m/16+2) <= m/4 at m={m_b}, h={h_idx}",
            )
    for d_p in range(2, 9):
        for m_mod in (1, 2, 5, 25, 1225):
            check(2 * ipow(2 * m_mod, d_p) <= ipow(4 * m_mod, d_p), "S2_THM2_DENS", "2*(2M)^d <= (4M)^d")
    gip_x1 = (0, 50, 1176, 1)
    gip_x2 = (0, 1100, 931, 806)
    gip_x3 = (871, 571, 332, 2482)
    h37 = 1 << 36
    gip_ones = 0
    for xb in range(4):
        for yb in range(4):
            for zb in range(4):
                nv = h37 + gip_x1[xb] + (gip_x2[yb] << 12) + (gip_x3[zb] << 24)
                check(nv.bit_length() == 37, "S2_GIP32_LEN", "37-bit GIP_{3,2} integer")
                sq_gt, _, gv = square_prime_divisors_gt(nv, 4)
                exp_sq = []
                if ((xb >> 1) & (yb >> 1) & (zb >> 1)) == 1:
                    exp_sq.append(5)
                if ((xb & 1) & (yb & 1) & (zb & 1)) == 1:
                    exp_sq.append(7)
                exp_gip = (((xb >> 1) & (yb >> 1) & (zb >> 1)) ^ ((xb & 1) & (yb & 1) & (zb & 1)))
                check(sq_gt == tuple(exp_sq) and gv == exp_gip, "S2_GIP32_CELL", f"zero-tail GIP_{{3,2}} at ({xb},{yb},{zb})")
                gip_ones += gv
    check(gip_ones == 14, "S2_GIP32_ONES", "exact 14 ones in 64-cell GIP_{3,2} table")

    print(
        f"  [PASS] Part 2 (Section 2): RS & HL exact, {hg_checked} hypergeom, W=12(515/924) W=14(3,431/3,432) W=16(12,870/12,870), "
        f"6,435 partitions (102,960/102,960 tt ok, 51 revs / 204 unoriented fails), 5/5 UDISJ, Cor. 1 seg-color (E=13>=8, |A|=|B|=8), "
        f"Thm. 2 charging & 37-bit GIP_{{3,2}} (64/64)."
    )


# ============================================================================
# PART 3: SIGNED-CRT, DETERMINISTIC & RANDOM SCATTERED GRAM, PERIODIC GROWTH (SECTION 3)
# ============================================================================

def verify_section3_signed_crt_and_scattered():
    """Verify signed-CRT dependence, deterministic scattered Gram & read-k, random-order, & periodic growth."""
    # 1. Exact signed-CRT dependence witness: T=8, H=65536, P1={11}, P2={13}
    h_dep = 1 << 16
    p1_sq, p2_sq = 121, 169
    prod_sq = p1_sq * p2_sq
    check(prod_sq == 20449, "S3_PROD20449", "11^2 * 13^2 = 20449")
    # Independent 4-progression counts on [H, 2H)
    c1 = ((2 * h_dep - 1) // p1_sq) - ((h_dep - 1) // p1_sq)
    c2 = ((2 * h_dep - 1) // p2_sq) - ((h_dep - 1) // p2_sq)
    c12 = ((2 * h_dep - 1) // prod_sq) - ((h_dep - 1) // prod_sq)
    check(c12 == 3, "S3_MULTS_3", "exactly 3 multiples of 20449 in [65536, 131072)")
    # Full 65,536-input scan cross-checked with 4-progression formula
    # Mark prime-square parity for primes > 8 up to isqrt(2*H) = 362
    primes_gt8 = sieve_primes_window(8, isqrt(2 * h_dep - 1))
    g_par = bytearray(h_dep)
    for pr in primes_gt8:
        q = pr * pr
        first = ((h_dep + q - 1) // q) * q
        for val in range(first, 2 * h_dep, q):
            g_par[val - h_dep] ^= 1
    w4_sum = 0
    loss4_sum = 0
    for off in range(h_dep):
        n_v = h_dep + off
        y1 = p1_sq if (n_v % p1_sq) == 0 else 0
        y2 = p2_sq if (n_v % p2_sq) == 0 else 0
        w4 = (1 + y1) * (1 + y2)
        v4 = (1 - y1) * (1 - y2)
        chi = -1 if g_par[off] == 1 else 1
        w4_sum += w4
        loss4_sum += w4 - chi * v4
    w4_prog = h_dep + p1_sq * c1 + p2_sq * c2 + prod_sq * c12
    # Independent 4-progression expansion of 4*H*E[W - chi_g*V] summing Q_S*(1 - (-1)^|S| * chi_g(N))
    # directly over multiples of Q_S in [H, 2H), computing parity independently via trial-division
    # factorization (square_prime_divisors_gt) rather than reusing g_par!
    loss4_prog = 0
    for q_s, sign_s in ((1, 1), (p1_sq, -1), (p2_sq, -1), (prod_sq, 1)):
        first_s = ((h_dep + q_s - 1) // q_s) * q_s
        for val_s in range(first_s, 2 * h_dep, q_s):
            _, _, g_indep = square_prime_divisors_gt(val_s, 8)
            chi_s = -1 if g_indep == 1 else 1
            if sign_s * chi_s == -1:
                loss4_prog += 2 * q_s
    check(w4_sum == w4_prog and w4_sum == 258037, "S3_DEP_Z", f"4*H*Z = {w4_sum} == 258037")
    check(
        loss4_sum == loss4_prog and loss4_sum == 8378 and (loss4_sum // 2) == 4189,
        "S3_DEP_LOSS",
        "4*H*E[W-chiV]=8378 (sieve scan == independent trial-division 4-progression), E_err=4189/262144",
    )
    # Distinct CRT frequencies (169*i + 121*j) mod 20449
    crt_freqs = set()
    for i in range(1, p1_sq):
        base = (p2_sq * i) % prod_sq
        for j in range(1, p2_sq):
            crt_freqs.add((base + p1_sq * j) % prod_sq)
    check(len(crt_freqs) == 20160 and 0 not in crt_freqs, "S3_CRT_20160", "20,160 distinct nonzero CRT freqs")

    # 2. Deterministic bounded-gap scattered Gram budget (Theorem 3): T=32768, k=32, g=2
    primes_32k = sieve_primes_window(32768, 65536)
    j32 = len(primes_32k)
    check(j32 == 3030 and primes_32k[0] == 32771 and primes_32k[-1] == 65521, "S3_J32768", "J(32768) = 3,030")
    k_det = 32
    s_det = j32 // k_det
    d_det = 4 * 32768 * 32768
    b_det = ceil_log2(ipow(d_det, k_det))
    check(s_det == 94 and b_det == 1024, "S3_DET_SB", "s=94, B=1024")
    g_gap = 2
    w_det = 384 * g_gap * ipow(4, g_gap)
    l_det = (b_det + 127) // 128
    check(w_det == 12288 and l_det == 8, "S3_DET_WL", "w=12,288, L=8")
    # Non-asymptotic inequality 257^256 < 4 * 256^256 and exact threshold B >= 22
    check(ipow(257, 256) < 4 * ipow(256, 256), "S3_257_256", "257^256 < 4 * 256^256")
    check((64 + 5 * 21 >= 8 * 21) and (64 + 5 * 22 < 8 * 22), "S3_B22_THRESH", "2*2^(5B/64) < 2^(B/8) iff B >= 22")
    eb_det = 2 * sum(comb_exact(2 * b_det, i) for i in range(l_det))
    check(eb_det <= 2 * (1 << ((5 * b_det) // 64)), "S3_EB_ENV", "E_B <= 2 * 2^80")
    check(w_det * eb_det < (1 << 128), "S3_WEB_128", "w * E_B < 2^128")
    contr_exp = (w_det * l_det) // (g_gap * ipow(4, g_gap))
    check(contr_exp == 3072 and contr_exp == 3 * b_det, "S3_CONTR_3B", "w*L/(g*4^g) = 3072 = 3*B")
    c_det = ipow(2 * s_det, k_det)
    check(c_det > 4 * (2 + (1 << 128)) * (1 << 100), "S3_C_SLACK", "188^32 > 4*(2 + 2^128)*2^100")
    # Derive gamma > 1/4 explicitly from concrete n_det and H = 2^(n_det - 1)
    lam_det = 15  # T = 32768 = 2^15
    n_det = 2 * b_det * w_det + g_gap  # 25,165,826 bits: fits w=12,288 disjoint 2B-windows + gap-1
    check(n_det == 25165826 and (n_det - 1) >= 2 * b_det * w_det + (g_gap - 1), "S3_DET_N", "n_det fits w disjoint 2B-windows")
    # Exact exponent checks: R <= 2^B, H = 2^(n_det-1) => R/H < 1/T iff n_det-1 > B + lam;
    # (R*sqrt(2H)/H)^2 = 2*R^2/H <= 2^(1 + 2B - (n_det-1)) < 2^(-2*lam) = 1/T^2 iff n_det-1 > 1 + 2*(B + lam)
    check((n_det - 1) > b_det + lam_det and (n_det - 1) > 1 + 2 * (b_det + lam_det), "S3_DET_H_EXP", "R/H < 1/T and R*sqrt(2H)/H < 1/T")
    # Therefore |Z - 1| < 1/T and eta = 1/T + R*sqrt(2H)/H < 2/T => gamma = Z/3 - 2*eta > (1-1/T)/3 - 4/T > 1/4
    margin_det = 4 * (Fraction(1, 3) * (Fraction(1, 1) - Fraction(1, 32768)) - Fraction(4, 32768))
    check(margin_det > Fraction(1, 1), "S3_MARGIN_GT1", "gamma > 1/4 derived from n_det and H=2^(n_det-1)")

    # Local gap predicate & read-2 scattered even/odd schedule (zero consecutive pairs)
    def local_gaps(sel, gap, n_bits):
        s_set = set(sel)
        for u in range(gap - 1, n_bits):
            if not any(j in s_set for j in range(u - gap + 1, u + 1)):
                return False
        return True

    evens = (0, 2, 4, 6, 8, 10)
    odds = (1, 3, 5, 7, 9, 11)
    damaged = (0, 2, 6, 8, 10)
    check(
        (local_gaps(evens, 2, 12), local_gaps(odds, 2, 12), local_gaps(damaged, 2, 12)) == (True, True, False),
        "S3_LOCAL_GAPS",
        "even/odd pass gap=2, damaged fails",
    )
    sched = evens + odds + evens[::-1] + odds[::-1]
    mults = [sched.count(b) for b in range(12)]
    owners = [0 if b in evens else 1 for b in sched]
    changes = sum(1 for i in range(1, len(owners)) if owners[i] != owners[i - 1])
    consec_e = sum(1 for b in evens if (b + 1) in evens)
    consec_o = sum(1 for b in odds if (b + 1) in odds)
    check(max(mults) == 2 and changes == 3 and consec_e == 0 and consec_o == 0, "S3_READ2_SCHED", "read-2: (2, 3), 0 consec pairs")

    # 3. Complete finite fresh-permutation random-order instance (Theorem 3(3)):
    #    t=3 fresh passes (p = 2^-3 = 1/8), w_rnd = 16384/p = 131072, T = 65536 (lam = 16), k = 64, n = 570,425,345
    t_rnd = 3
    p_inv_rnd = 1 << t_rnd  # 8
    w_rnd = 16384 * p_inv_rnd  # 131,072 = 2^17
    lam_rnd = 16
    t_thresh_rnd = 1 << lam_rnd  # 65,536
    primes_64k = sieve_primes_window(t_thresh_rnd, 2 * t_thresh_rnd)
    j64 = len(primes_64k)
    check(j64 == 5709 and primes_64k[0] == 65537 and primes_64k[-1] == 131071, "S3_J65536", "J(65536) = 5,709")
    k_rnd = 64
    s_rnd = j64 // k_rnd
    d_rnd = 4 * t_thresh_rnd * t_thresh_rnd
    b_rnd = ceil_log2(ipow(d_rnd, k_rnd))
    n_rnd = 2 * b_rnd * w_rnd + 1  # 570,425,345 bits
    check(w_rnd == 131072 and n_rnd == 570425345, "S3_RND_WN", "w_rnd=131,072, n_rnd=570,425,345")
    check((n_rnd - 1) // (2 * w_rnd * (2 * lam_rnd + 2)) == k_rnd, "S3_RND_K_FORMULA", "planting-count formula gives k=64")
    check(2 * b_rnd * w_rnd <= n_rnd - 1, "S3_RND_WFIT", "w_rnd disjoint 2B-windows fit inside {0..n_rnd-2}")
    c_rnd = ipow(2 * s_rnd, k_rnd)
    check(s_rnd == 89 and b_rnd == 2176 and c_rnd.bit_length() == 479, "S3_RND_PARAMS", "s=89, B=2176, bits(178^64)=479")
    check(ipow(513, 512) < 4 * ipow(512, 512), "S3_513_512", "513^512 < 4 * 512^512")
    l_rnd = (2 * b_rnd) // 512
    eb_rnd_exact = 2 * sum(comb_exact(2 * b_rnd, i) for i in range(l_rnd + 1))
    e_rnd_exp = (22 * b_rnd + 511) // 512
    eb_rnd = 2 * (1 << e_rnd_exp)  # E_B^rnd = 2 * 2^ceil(22B/512)
    check(l_rnd == 8 and eb_rnd_exact <= eb_rnd, "S3_RND_EB_EXACT", "exact random-order exceptional count <= E_B^rnd")
    check(w_rnd * (l_rnd + 1) > 64 * b_rnd * p_inv_rnd, "S3_RND_TRANS", "nonexceptional transitions > 64B/p")
    # K_rnd = 1 + w_rnd * E_B^rnd + 2^{-B} < 2 + w_rnd * E_B^rnd <= 2 + 2^{B/8}
    check(e_rnd_exp == 94 and (w_rnd * eb_rnd <= (1 << (b_rnd // 8))), "S3_RND_B8", "w_rnd * E_B^rnd <= 2^(B/8)")
    # Integer-exponent derivation of gamma - 2^{-B} Z > 1/4 from n_rnd, H = 2^(n_rnd-1), T = 2^16, B = 2176:
    # R/H < 1/T, R*sqrt(2H)/H < 1/T, and 2^{-B}*Z < 2^{-B}*(1 + 1/T) < 1/T => gamma - 2^{-B}Z > (1-1/T)/3 - 5/T > 1/4
    check(
        (n_rnd - 1) > b_rnd + lam_rnd
        and (n_rnd - 1) > 1 + 2 * (b_rnd + lam_rnd)
        and b_rnd > lam_rnd + 1,
        "S3_RND_H_EXP",
        "exponent bounds for R/H < 1/T, R*sqrt(2H)/H < 1/T, and 2^{-B}Z < 1/T",
    )
    margin_rnd = Fraction(1, 3) * (Fraction(1, 1) - Fraction(1, t_thresh_rnd)) - Fraction(5, t_thresh_rnd)
    check(margin_rnd > Fraction(1, 4), "S3_RND_MARGIN", "gamma - 2^{-B}Z > 1/4")
    # Discrepancy slack: C*(gamma - 2^{-B}Z) / K_rnd > 2^{200} (and stronger 12*(2^{B/8}+2)*2^{200} < C)
    k_rnd_ceil = 2 + w_rnd * eb_rnd
    check(4 * k_rnd_ceil * (1 << 200) < c_rnd and 12 * ((1 << (b_rnd // 8)) + 2) * (1 << 200) < c_rnd, "S3_RND_SLACK200", ">200-bit discrepancy slack")
    check((1 << (b_rnd // 4)) > c_rnd, "S3_RND_B4_FAIL", "retained falsifier 2^(B/4) > C")

    # 4. Exact periodic Gram growth counterexample (Proposition 2) via direct weighted-histogram helper
    def weighted_and_binom_histograms(a_bits, q_mod):
        d_ord = ord_2_mod_odd(q_mod)
        check(pow(2, d_ord, q_mod) == 1, "S3_ORD2", f"2^{d_ord} == 1 mod {q_mod}")
        w_q = [pow(2, i * d_ord, q_mod) for i in range(a_bits)]
        hist_w = {}
        for mask in range(1 << a_bits):
            acc = 0
            for b in range(a_bits):
                if (mask >> b) & 1:
                    acc += w_q[b]
            r_mod = acc % q_mod
            hist_w[r_mod] = hist_w.get(r_mod, 0) + 1
        hist_b = {}
        for j_v in range(a_bits + 1):
            r_mod = j_v % q_mod
            hist_b[r_mod] = hist_b.get(r_mod, 0) + comb_exact(a_bits, j_v)
        return d_ord, hist_w, hist_b

    q_checked = 0
    ord_129 = 0
    for q_v in range(3, 130, 2):
        d_ord, hist_w, hist_b = weighted_and_binom_histograms(7, q_v)
        ord_129 = d_ord
        check(
            hist_w == hist_b and set(hist_w.keys()) == {i % q_v for i in range(8)},
            "S3_PERIODIC_COLLAPSE",
            f"actual weighted residue histogram matches binomial collapse at a=7, q={q_v}",
        )
        q_checked += 1
    check(q_checked == 64 and ord_129 == 14, "S3_PERIODIC_64", "all 64 odd moduli 3..129 verified, ord_129(2)=14")
    # Direct weighted subset-sum histograms for all 3 special instances: (8, 255), (3, 3), and (5, 3)
    d255, hw255, hb255 = weighted_and_binom_histograms(8, 255)
    norm_255 = Fraction(255 * max(hw255.values()), 1 << 8)
    check(
        d255 == 8 and hw255 == hb255 and norm_255 == Fraction(8925, 128) and norm_255 >= Fraction(255, 9),
        "S3_NORM_8925_128",
        "direct weighted histogram norm(8, 255) = 8925/128",
    )
    d33, hw33, hb33 = weighted_and_binom_histograms(3, 3)
    norm_3_3 = Fraction(3 * max(hw33.values()), 8)
    cent_3_3 = Fraction(3 * comb_exact(3, 1), 8)
    check(
        d33 == 2 and hw33 == hb33 and norm_3_3 == Fraction(9, 8) and norm_3_3 == cent_3_3,
        "S3_EQ_3_3",
        "direct weighted histogram a=q=3 equality 9/8 == 9/8",
    )
    d35, hw35, hb35 = weighted_and_binom_histograms(5, 3)
    norm_3_5 = Fraction(3 * max(hw35.values()), 32)
    cent_3_5 = Fraction(3 * comb_exact(5, 2), 32)
    check(
        d35 == 2 and hw35 == hb35 and norm_3_5 == Fraction(33, 32) and cent_3_5 == Fraction(30, 32) and norm_3_5 > cent_3_5,
        "S3_WRAP_3_5",
        "direct weighted histogram wrap-around 33/32 > 30/32",
    )

    # 5. Diagonal equality rectangle obstruction E_5: explicit check that both cross-corners (i,j), (j,i) are missing
    diag_set = {(i, i) for i in range(32)}
    missing_corner_pairs = 0
    for i in range(32):
        for j in range(i + 1, 32):
            check(
                (i, i) in diag_set and (j, j) in diag_set and (i, j) not in diag_set and (j, i) not in diag_set,
                "S3_DIAG_CORNERS",
                f"cross-corners ({i},{j}) and ({j},{i}) missing from E_5",
            )
            missing_corner_pairs += 1
    check(missing_corner_pairs == 496, "S3_DIAG_E5", "E_5 has 496 non-rectangular pairs => C(E_5) = 32")
    print(
        f"  [PASS] Part 3 (Section 3): signed-CRT dep Z=258037/262144 (loss scan==4-prog 8378) & 20,160 CRT freqs; det scatter J=3,030 w=12,288 3B=3,072; "
        f"rand scatter J=5,709; periodic 64 odd moduli & norm=8925/128 (wrap 33/32 > 30/32)."
    )


# ============================================================================
# PART 4: CARRY-FREE PROJECTION, LUCAS GATES, WEIGHTED THR o PTF & HYBRID ROUNDING (SECTION 4)
# ============================================================================

def verify_section4_circuits():
    """Verify inverse-block encoding, MAJ dimension, Lucas gates, weighted THR o PTF budgets, and hybrid rounding."""
    # 1. Disjoint modular-inverse block encoding across 6 odd primes (120 inverses)
    inv_ok = 0
    for p in (3, 5, 7, 11, 13, 17):
        q = p * p
        d_blk = ceil_log2(q)
        for i in range(20):
            a_i = 16 + d_blk * i
            c_i = pow(pow(2, a_i, q), -1, q)
            check(1 <= c_i < q and c_i < (1 << d_blk) and ((c_i * pow(2, a_i, q)) % q) == 1, "S4_INV_BLK", "inverse block exact")
            inv_ok += 1
    check(inv_ok == 120, "S4_INV_120", "120/120 disjoint modular-inverse blocks verified")

    # 2. Central-binomial telescoping identity & majority dimension barrier for all odd m = 2r - 1 <= 201
    for r_idx in range(1, 102):
        m_odd = 2 * r_idx - 1
        h0 = r_idx - 1
        c0 = comb_exact(m_odd, h0)
        prod_w = Fraction(1, 1)
        for j_v in range(1, r_idx + 1):
            fj = Fraction(2 * j_v - 1, 2 * j_v)
            prod_w = prod_w * fj
            check(fj * fj <= Fraction(2 * j_v - 1, 2 * j_v + 1), "S4_MAJ_TEL_STEP", "((2j-1)/(2j))^2 <= (2j-1)/(2j+1)")
        check(Fraction(c0, 1 << m_odd) == prod_w, "S4_MAJ_WALLIS", f"2^(-m)*C(m,h0) == prod (2j-1)/(2j) at m={m_odd}")
        check((m_odd + 2) * c0 * c0 <= (1 << (2 * m_odd)), "S4_MAJ_CENT", f"(m+2)*C(m,h0)^2 <= 4^m at m={m_odd}")
        d_lim = isqrt(m_odd) // 4
        tail_sum = sum(comb_exact(m_odd, i) for i in range(h0 - d_lim + 1))
        check(4 * tail_sum >= (1 << m_odd), "S4_MAJ_TAIL", f"4*sum_{{i<=h0-d}} C(m,i) >= 2^m at m={m_odd}")

    # Unit-determinant integer binomial interpolation matrix det(C(a+i, j)) == 1
    for a_v in range(8):
        for k_v in range(1, 5):
            mat = tuple(tuple(comb_exact(a_v + i, j) for j in range(k_v)) for i in range(k_v))
            check(det_int_small(mat) == 1, "S4_BINOM_DET1", f"det(C(a+i,j)) = 1 at a={a_v}, k={k_v}")

    # Self-contained Lemma 4(3) 768*sqrt(N_sym) symmetric-polynomial recursion constants
    for n_rec in range(1, 64):
        check(n_rec * n_rec < 64 * n_rec, "S4_SYM_BASE", f"base case N < 8*sqrt(N) at N={n_rec}")
    for n_rec in range(64, 4097):
        check(n_rec <= 127 * (n_rec // 64), "S4_SYM_SAMPLE", f"N <= 127*floor(N/64) at N={n_rec}")
    check(127 < 12 * 12 and 32 * 12 == 384, "S4_SYM_WIDTH", "sqrt(127) < 12 => 4*N*gamma_i < 384*2^i*sqrt(N)")
    check((768 * 2) // 8 + 384 == 576 and 576 <= 768, "S4_SYM_DEG_IND", "768*(2/8) + 384 = 576 <= 768")
    check(Fraction(1, 256) * Fraction(4, 3) == Fraction(1, 192) and Fraction(1, 192) < Fraction(1, 128), "S4_SYM_ERR", "single-chain error <= 1/192 < 1/128")

    # Single-level Lemma 4(3) combiner identity check (N=16, gamma=1/8; exact integer interpolation & telescoping)
    def solve_binom_int_poly(a_start, targets):
        k_dim = len(targets)
        aug = [
            [Fraction(comb_exact(a_start + u, j), 1) for j in range(k_dim)] + [Fraction(targets[u], 1)]
            for u in range(k_dim)
        ]
        for col in range(k_dim):
            piv = None
            for r_i in range(col, k_dim):
                if aug[r_i][col] != 0:
                    piv = r_i
                    break
            check(piv is not None, "S4_SYM_PIV", "binomial interpolation matrix invertible")
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            pv_inv = Fraction(pv.denominator, pv.numerator)
            for c_i in range(col, k_dim + 1):
                aug[col][c_i] = aug[col][c_i] * pv_inv
            for r_i in range(k_dim):
                if r_i != col and aug[r_i][col] != 0:
                    fac = aug[r_i][col]
                    for c_i in range(col, k_dim + 1):
                        aug[r_i][c_i] = aug[r_i][c_i] - fac * aug[col][c_i]
        coeffs = []
        for r_i in range(k_dim):
            val_f = aug[r_i][k_dim]
            check(val_f.denominator == 1, "S4_SYM_INT_COEFF", "interpolating coefficients are exact integers")
            coeffs.append(val_f.numerator)
        return tuple(coeffs)

    n_comb = 16
    gamma_comb = Fraction(1, 8)
    # Build C_{k/16} for every threshold k = 1..16 on I_{k/16}^{cl} = {u in [0,16] : 16(w-2*gamma) < u < 16(w+2*gamma)}
    c_polys = {}
    for k_th in range(1, n_comb + 1):
        w_th = Fraction(k_th, n_comb)
        iv = [m_w for m_w in range(n_comb + 1) if n_comb * (w_th - 2 * gamma_comb) < m_w < n_comb * (w_th + 2 * gamma_comb)]
        if iv:
            targs = [1 if m_w >= k_th else 0 for m_w in iv]
            c_polys[k_th] = solve_binom_int_poly(iv[0], targs)
            check(len(c_polys[k_th]) - 1 < 4 * n_comb * gamma_comb, "S4_SYM_COMB_DEG", "deg(C_w) < 4*N*gamma")
        else:
            c_polys[k_th] = ()
    # Verify single-level combiner P_lo + (P_hi - P_lo)*C_w(X) and telescoping non-monotone symmetric g(|X|) over Z
    g_sym_comb = tuple(1 if w in (3, 4, 5, 11, 12) else 0 for w in range(n_comb + 1))
    comb_good_pairs = 0
    for w_act in range(n_comb + 1):
        p_act = Fraction(w_act, n_comb)
        for num_hat in range(n_comb + 1):
            p_hat = Fraction(num_hat, n_comb)
            if abs(p_hat - p_act) < gamma_comb:
                comb_good_pairs += 1
                q_z = g_sym_comb[0]
                for k_th in range(1, n_comb + 1):
                    w_th = Fraction(k_th, n_comb)
                    l_bit = 1 if p_hat >= w_th + gamma_comb else 0
                    u_bit = 1 if p_hat >= w_th - gamma_comb else 0
                    c_val = sum(c_polys[k_th][j] * comb_exact(w_act, j) for j in range(len(c_polys[k_th])))
                    p_comb = l_bit + (u_bit - l_bit) * c_val
                    exp_th = 1 if w_act >= k_th else 0
                    check(p_comb == exp_th, "S4_SYM_COMB_TH", f"single-level combiner exact at w={w_act}, p_hat={p_hat}, k={k_th}")
                    q_z += (g_sym_comb[k_th] - g_sym_comb[k_th - 1]) * p_comb
                check(q_z == g_sym_comb[w_act], "S4_SYM_COMB_TEL", f"telescoping Q_g exact at w={w_act}")
    check(comb_good_pairs == 49, "S4_SYM_COMB_CNT", "49 good-event (w, p_hat) pairs verified for single-level combiner")

    # 3. Lucas prime-power identity 1[q^e | w] == prod_{i=0}^{e-1} (1 - C(w, q^i)^(q-1)) mod q
    lucas_weights = 0
    for q_v in (2, 3, 5):
        for e_v in (1, 2, 3):
            qe = ipow(q_v, e_v)
            for w in range(2 * qe + 1):
                prod_q = 1
                for i in range(e_v):
                    qi = ipow(q_v, i)
                    e_qi = comb_exact(w, qi) % q_v
                    factor = (1 - pow(e_qi, q_v - 1, q_v)) % q_v
                    prod_q = (prod_q * factor) % q_v
                exp_b = 1 if (w % qe) == 0 else 0
                check(prod_q == exp_b, "S4_LUCAS_ID", f"Lucas identity failed at q={q_v}, e={e_v}, w={w}")
                lucas_weights += 1
    check(lucas_weights == 425, "S4_LUCAS_CNT", f"all {lucas_weights} Lucas prime-power weights verified")

    # 4. Theorem 4 exact Boolean-monomial negative-term complementation & replication test (3*x0*x1 - 2*x2 >= 1)
    #    Replacing -2*x2 by 2*(1 - x2) - 2 shifts threshold to 1 + 2 = 3 over A_mid = 5 Boolean features
    bool_ties = 0
    for x0 in (0, 1):
        for x1 in (0, 1):
            for x2 in (0, 1):
                m0 = x0 * x1
                orig_score = 3 * m0 - 2 * x2
                if orig_score == 1:
                    bool_ties += 1
                lhs_b = orig_score >= 1
                replicated_feats = (m0, m0, m0, 1 - x2, 1 - x2)
                rhs_b = sum(replicated_feats) >= 3
                check(lhs_b == rhs_b, "S4_BOOL_LIFT", "Theorem 4 Boolean-monomial complement+replication exact")
    check(bool_ties == 1, "S4_BOOL_LIFT_TIE", "exact boundary tie 3*1*1 - 2*1 == 1 preserved")

    # Auxiliary signed-domain (+/-1) 6-copy majority check on 3*sa*sb - 2*sc - 1 >= 0
    ties = 0
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                sa = 2 * a - 1
                sb = 2 * b - 1
                sc = 2 * c - 1
                score = 3 * (sa * sb) - 2 * sc - 1
                if score == 0:
                    ties += 1
                lhs = score >= 0
                pos_cnt = 3 * (1 if (sa * sb) == 1 else 0) + 2 * (1 if (-sc) == 1 else 0)
                rhs = pos_cnt >= 3
                check(lhs == rhs, "S4_SIGN_LIFT", "auxiliary signed 6-copy lift exact")
    check(ties == 2, "S4_SIGN_TIES", "exact 2 zero-score ties preserved")

    # 5. Weighted THR o PTF o AC^0[q^e, fan-in <= f] budgets (Table 2: degree budgets D_ell < m together with
    #    explicit compatible parameter constructions certifying the contamination prerequisite M*(eta_proj + 1/(64*(m+1))) < 1/4)
    def check_wp_degree_budget(h_bud, log2_s, ell_odd, exp_is_min, exp_bp, exp_pass, exp_slack):
        m_val = (1 << h_bud) - 1
        m_half = (m_val + 1) // 2
        # Compatible contamination-prerequisite instantiation:
        # T = 32*M = 2^(h_bud+4), lam = h_bud+4, d_blk = 2*lam+2, n = 4*(m*d_blk + 1), h = 3*n/4
        t_compat = 32 * m_half
        lam_compat = ceil_log2(t_compat)
        d_blk_compat = 2 * lam_compat + 2
        n_compat = 4 * (m_val * d_blk_compat + 1)
        h_compat = (3 * n_compat) // 4
        m_recovered = (n_compat - 1 - h_compat) // d_blk_compat
        check(
            lam_compat == h_bud + 4
            and (1 << lam_compat) == t_compat
            and (n_compat & 3) == 0
            and m_recovered == m_val
            and (m_recovered & 1) == 1
            and m_val < t_compat * t_compat,
            "S4_WP_COMPAT_PARAMS",
            "compatible (T, lam, d_blk, n, h) recovers exact odd block count m < T^2",
        )
        # Since H = 2^(n-1) with even n, sqrt(2H) = 2^(n/2) and D = 4*T^2 = 2^(2*lam+2), so
        # 2*D*sqrt(2H)/2^h = 2^(2*lam + 3 + n/2 - h) <= 2^(-lam) = 1/T iff h - n/2 >= 3*lam + 3
        check(
            h_compat - (n_compat // 2) >= 3 * lam_compat + 3,
            "S4_WP_TAIL_EXP",
            "exact integer exponent certifies 2*D*sqrt(2H)/2^h <= 1/T",
        )
        # Exact identity M/(64*(m+1)) = 1/128 and total certified error M*(2/T + 1/(64*(m+1))) = 9/128 < 1/4
        check(Fraction(m_half, 64 * (m_val + 1)) == Fraction(1, 128), "S4_WP_CONTAM_ID", "M/(64*(m+1)) == 1/128")
        tot_cert_err = Fraction(2 * m_half, t_compat) + Fraction(m_half, 64 * (m_val + 1))
        check(tot_cert_err == Fraction(9, 128) and tot_cert_err < Fraction(1, 4), "S4_WP_CONTAM_SUFF", "certified total error <= 9/128 < 1/4")
        b_val = 1 << (h_bud // 4)
        a_mid = b_val
        a_top = b_val
        r_cop = 96 * (m_val + 1).bit_length()
        t_param = log2_s + ceil_log2(128 * b_val)
        check((ell_odd & 1) == 1, "S4_WP_ODD", "ell must be odd")
        check(b_val * (1 << ell_odd) * 128 <= ipow(128, (ell_odd + 1) // 2), "S4_WP_ADM", "ell admissible")
        prev_ok = (ell_odd >= 3) and (b_val * (1 << (ell_odd - 2)) * 128 <= ipow(128, (ell_odd - 1) // 2))
        check((not prev_ok) == exp_is_min, "S4_WP_MIN", "minimal odd ell check")
        ell_p1 = ell_odd + 1
        got_bp = []
        p_l = 0
        p_lp1 = 0
        worst_lp1 = 0
        for q_v in (2, 3, 5):
            g_val = max((q_v - 1) * t_param, q_v * q_v - 1, 6)
            base_c = r_cop * (q_v - 1) * (q_v - 1) * (768 * 768) * 2 * ipow(g_val, 4)
            d_l = 16 * (base_c * ell_odd) * (base_c * ell_odd) * a_mid * a_top
            d_lp1 = 16 * (base_c * ell_p1) * (base_c * ell_p1) * a_mid * a_top
            check(d_l * ell_p1 * ell_p1 == d_lp1 * ell_odd * ell_odd and d_l < d_lp1, "S4_WP_RATIO", "D_ell ratio exact")
            bl_l = d_l.bit_length()
            bl_lp1 = d_lp1.bit_length()
            got_bp.append((bl_l, bl_lp1))
            if bl_lp1 > worst_lp1:
                worst_lp1 = bl_lp1
            if d_l < m_val:
                p_l += 1
            if d_lp1 < m_val:
                p_lp1 += 1
            if exp_slack > 0:
                check((1 << exp_slack) * d_l < (1 << exp_slack) * d_lp1 < m_val, "S4_WP_SLACK", "slack bits verified")
        check(tuple(got_bp) == exp_bp, "S4_WP_BITS", f"bit-length pairs {got_bp} != {exp_bp}")
        check(p_l == exp_pass and p_lp1 == exp_pass, "S4_WP_PASS", f"pass count ({p_l},{p_lp1}) != {exp_pass}")
        if exp_slack > 0:
            check(h_bud - worst_lp1 == exp_slack, "S4_WP_SLACK_EXACT", f"worst slack = {h_bud - worst_lp1}")

    check_wp_degree_budget(256, 16, 29, False, ((263, 263), (275, 275), (287, 287)), 0, 0)
    check_wp_degree_budget(256, 16, 27, True, ((263, 263), (275, 275), (287, 287)), 0, 0)
    check_wp_degree_budget(1024, 1024, 105, True, ((686, 686), (698, 698), (710, 710)), 3, 314)

    # 6. Hybrid real-core & bias-rounding controls (Proposition 3)
    core_vals = tuple(1 if (4 * x - 2 + y >= 0) else 0 for x in (0, 1) for y in (0, 1))
    check(core_vals == (0, 0, 1, 1), "S4_HYB_CORE", "4x - 2 + y >= 0 equals x -> (0,0,1,1)")
    w_ex, b_ex = Fraction(151, 100), Fraction(-249, 100)
    delta_m = min(abs(w_ex * x + b_ex) for x in (0, 1))
    orig_tt = tuple((w_ex * x + b_ex) >= 0 for x in (0, 1))
    w0, b0 = round_dyadic_nearest_even(w_ex, 0), round_dyadic_nearest_even(b_ex, 0)
    w1, b1 = round_dyadic_nearest_even(w_ex, 1), round_dyadic_nearest_even(b_ex, 1)
    both_tt = tuple((w0 * x + b0) >= 0 for x in (0, 1))
    exact_b_tt = tuple((w0 * x + b_ex) >= 0 for x in (0, 1))
    bw1_tt = tuple((w1 * x + b1) >= 0 for x in (0, 1))
    check(
        delta_m == Fraction(98, 100)
        and Fraction(1, 2) < delta_m < Fraction(1, 1)
        and (w0, b0) == (Fraction(2, 1), Fraction(-2, 1))
        and (w1, b1) == (Fraction(3, 2), Fraction(-5, 2))
        and orig_tt == (False, False)
        and both_tt == (False, True)
        and exact_b_tt == (False, False)
        and bw1_tt == (False, False),
        "S4_BIAS_CTRL",
        "151/100 x - 249/100: joint rounding flips x=1, exact-bias & B_w=1 preserve",
    )
    # Dependency regression: (201/100, -299/100) rounds to (2, -3) with no flip (check BOTH original & rounded truth tables)
    w_alt, b_alt = Fraction(201, 100), Fraction(-299, 100)
    w_alt0 = round_dyadic_nearest_even(w_alt, 0)
    b_alt0 = round_dyadic_nearest_even(b_alt, 0)
    orig_alt_tt = tuple((w_alt * x + b_alt) >= 0 for x in (0, 1))
    rnd_alt_tt = tuple((w_alt0 * x + b_alt0) >= 0 for x in (0, 1))
    check(
        (w_alt0, b_alt0) == (Fraction(2, 1), Fraction(-3, 1))
        and orig_alt_tt == (False, False)
        and rnd_alt_tt == orig_alt_tt,
        "S4_BIAS_REG",
        "201/100 x - 299/100 -> (2, -3) preserves original (False, False) truth table",
    )
    print(
        "  [PASS] Part 4 (Section 4): 120 inverse blocks, 101 telescoping MAJ bounds, Lemma 4(3) 768*sqrt(N_sym) & combiner checks, "
        "425 Lucas checks, h_bud=256 (0/3 FAIL) vs h_bud=1024 (3/3 PASS, 314b slack) + compat contam (<=9/128), hybrid & bias-rounding."
    )


# ============================================================================
# PART 5: SELF-LIMITING OBSTRUCTIONS: NOF BOX-MOMENT & CONTAMINATION CEILING (SECTION 5)
# ============================================================================

def verify_section5_obstructions():
    """Verify NOF cube/flow/2-prime box-moment (2624, 81009/1024, 1/256), contamination ceiling, & MOD_6."""
    # 1. 3D disjoint carry-free linear character cube alternating sum == 0 across all 4,096 cubes
    cube_cnt = 0
    for x0 in range(4):
        for x1 in range(4):
            for y0 in range(4):
                for y1 in range(4):
                    for z0 in range(4):
                        for z1 in range(4):
                            alt = 0
                            for w0 in (0, 1):
                                xv = x1 if w0 else x0
                                for w1 in (0, 1):
                                    yv = y1 if w1 else y0
                                    for w2 in (0, 1):
                                        zv = z1 if w2 else z0
                                        nv = 64 + xv + (yv << 2) + (zv << 4)
                                        alt += -nv if ((w0 + w1 + w2) & 1) else nv
                            check(alt == 0, "S5_CUBE_ALT", "3D alternating cube sum must vanish")
                            cube_cnt += 1
    check(cube_cnt == 4096, "S5_CUBE_4096", "4,096 3D cubes exact")

    # 2. Overlapping XOR failure: N(x, y) = x ^ y -> exact 2D alternating difference -2
    xor_diff = (0 ^ 0) - (0 ^ 1) - (1 ^ 0) + (1 ^ 1)
    check(xor_diff == -2, "S5_XOR_NEG2", "overlapping XOR 2D diff = -2")

    # 3. Prime-square flow count at Q=9, d=3: direct 9^4 box(9) == flow(9) == 2,624
    q9 = 9
    tot_box = 0
    for a_v in range(q9):
        for h1 in range(q9):
            for h2 in range(q9):
                for h3 in range(q9):
                    prod = 1
                    for w0 in (0, 1):
                        t0 = a_v + (h1 if w0 else 0)
                        for w1 in (0, 1):
                            t1 = t0 + (h2 if w1 else 0)
                            for w2 in (0, 1):
                                t2 = t1 + (h3 if w2 else 0)
                                prod = prod * (q9 - 1) if (t2 % q9) == 0 else -prod
                    tot_box += prod
    q9_4 = ipow(q9, 4)
    check((tot_box % q9_4) == 0, "S5_BOX9_DIV", "box(9) divisible by 9^4")
    box9 = tot_box // q9_4
    flow9 = 0
    for a3 in range(1, q9):
        for a5 in range(1, q9):
            for a6 in range(1, q9):
                for a7 in range(1, q9):
                    if (
                        ((a3 + a5 + a7) % q9) != 0
                        and ((a3 + a6 + a7) % q9) != 0
                        and ((a5 + a6 + a7) % q9) != 0
                        and ((a3 + a5 + a6 + 2 * a7) % q9) != 0
                    ):
                        flow9 += 1
    check(box9 == 2624 and flow9 == 2624 and 729 <= box9 <= 6561, "S5_FLOW9_2624", "box(9) == flow(9) == 2,624")

    # 4. Two-prime 3D complete-CRT box moment on P={5, 7}: exact 81009/1024 > 1
    rows8 = tuple((1, w & 1, (w >> 1) & 1, (w >> 2) & 1) for w in range(8))
    for r0 in range(8):
        for r1 in range(r0 + 1, 8):
            for c0 in range(4):
                for c1 in range(c0 + 1, 4):
                    d2 = rows8[r0][c0] * rows8[r1][c1] - rows8[r0][c1] * rows8[r1][c0]
                    check(-2 <= d2 <= 2, "S5_MINORS_2X2", "all 2x2 cube minors in [-2, 2]")
    for r0 in range(8):
        for r1 in range(r0 + 1, 8):
            for r2 in range(r1 + 1, 8):
                for skip_c in range(4):
                    m3 = tuple(tuple(rows8[r][c] for c in range(4) if c != skip_c) for r in (r0, r1, r2))
                    d3 = det_int_small(m3)
                    check(-2 <= d3 <= 2, "S5_MINORS_3X3", "all 3x3 cube minors in [-2, 2]")
    for r0 in range(8):
        for r1 in range(r0 + 1, 8):
            for r2 in range(r1 + 1, 8):
                for r3 in range(r2 + 1, 8):
                    d4 = det_int_small((rows8[r0], rows8[r1], rows8[r2], rows8[r3]))
                    check(-2 <= d4 <= 2, "S5_MINORS_2", "all 4x4 cube minors in [-2, 2]")
    # Exact affine ranks over Q and minor-gcd certification in {1, 2} for every nonempty subset
    # (directly certifying odd-modulus affine rank invariance for ranks 1, 2, 3, and 4)
    ranks = [0] * 256
    for mask in range(1, 256):
        sub = [rows8[w] for w in range(8) if (mask >> w) & 1]
        sz = len(sub)
        rk = 1
        minor_g = 1
        if sz >= 4:
            g4 = 0
            for r0 in range(sz):
                for r1 in range(r0 + 1, sz):
                    for r2 in range(r1 + 1, sz):
                        for r3 in range(r2 + 1, sz):
                            d4 = det_int_small((sub[r0], sub[r1], sub[r2], sub[r3]))
                            if d4 != 0:
                                g4 = gcd(g4, abs(d4))
            if g4 != 0:
                rk = 4
                minor_g = g4
        if rk < 4 and sz >= 3:
            g3 = 0
            for r0 in range(sz):
                for r1 in range(r0 + 1, sz):
                    for r2 in range(r1 + 1, sz):
                        for skip_c in range(4):
                            m3 = tuple(tuple(sub[r][c] for c in range(4) if c != skip_c) for r in (r0, r1, r2))
                            d3 = det_int_small(m3)
                            if d3 != 0:
                                g3 = gcd(g3, abs(d3))
            if g3 != 0:
                rk = 3
                minor_g = g3
        if rk < 3 and sz >= 2:
            g2 = 0
            for r0 in range(sz):
                for r1 in range(r0 + 1, sz):
                    for c0 in range(4):
                        for c1 in range(c0 + 1, 4):
                            d2 = sub[r0][c0] * sub[r1][c1] - sub[r0][c1] * sub[r1][c0]
                            if d2 != 0:
                                g2 = gcd(g2, abs(d2))
            if g2 != 0:
                rk = 2
                minor_g = g2
        check(minor_g in (1, 2), "S5_RANK_MINOR_GCD", f"subset rank-{rk} minor gcd in {{1, 2}}")
        ranks[mask] = rk

    def mobius_subset_moments(q_mod):
        tab = []
        for mask in range(256):
            sz = mask.bit_count()
            acc = Fraction(0, 1)
            sub_m = mask
            while True:
                sbc = sub_m.bit_count()
                rks = ranks[sub_m]
                term = Fraction(ipow(q_mod, sbc - rks), 1) if sbc >= rks else Fraction(1, ipow(q_mod, rks - sbc))
                acc = acc - term if ((sz - sbc) & 1) else acc + term
                if sub_m == 0:
                    break
                sub_m = (sub_m - 1) & mask
            tab.append(acc)
        return tab

    e25 = mobius_subset_moments(25)
    e49 = mobius_subset_moments(49)
    # Cross-check E_255(25) against independent flow(25)
    flow25 = 0
    for a3 in range(1, 25):
        for a5 in range(1, 25):
            for a6 in range(1, 25):
                for a7 in range(1, 25):
                    if (
                        ((a3 + a5 + a7) % 25) != 0
                        and ((a3 + a6 + a7) % 25) != 0
                        and ((a5 + a6 + a7) % 25) != 0
                        and ((a3 + a5 + a6 + 2 * a7) % 25) != 0
                    ):
                        flow25 += 1
    check(e25[255] == Fraction(flow25, 1), "S5_FLOW25_MATCH", "Mobius E_255(25) == flow(25)")
    m3_vp = fdiv(sum(e25[m] * e49[255 ^ m] for m in range(256)), ipow(4, 8))
    check(m3_vp == Fraction(81009, 1024) and m3_vp > Fraction(1, 1), "S5_M3_81009_1024", "M_3^CRT(V_{5,7}) = 81009/1024 > 1")

    # 5. Growing box exponents (1, 7, 21) & 1-bit short-block rejection control [64, 71] -> 1/256 < 1/128
    exps = tuple(((1 << d), (1 << d) - 2 * d - 1) for d in (3, 4, 5))
    check(exps == ((8, 1), (16, 7), (32, 21)), "S5_BOX_EXPS", "exponents (1, 7, 21) for d=3,4,5")
    v_short = []
    hits = 0
    for off in range(8):
        nv = 64 + off
        ys = (25 if (nv % 25) == 0 else 0) + (49 if (nv % 49) == 0 else 0)
        if ys > 0:
            hits += 1
        v_short.append(Fraction(2 - ys, 4))
    check(hits == 0 and all(v == Fraction(1, 2) for v in v_short), "S5_SHORT_V_HALF", "V === 1/2 on [64, 71]")
    cube_sum = Fraction(0, 1)
    for cfg in range(64):
        x0, x1 = cfg & 1, (cfg >> 1) & 1
        y0, y1 = (cfg >> 2) & 1, (cfg >> 3) & 1
        z0, z1 = (cfg >> 4) & 1, (cfg >> 5) & 1
        pv = Fraction(1, 1)
        for w0 in (0, 1):
            for w1 in (0, 1):
                for w2 in (0, 1):
                    pv = pv * v_short[(x1 if w0 else x0) + ((y1 if w1 else y0) << 1) + ((z1 if w2 else z0) << 2)]
        cube_sum = cube_sum + pv
    m3_short = fdiv(cube_sum, 64)
    check(m3_short == Fraction(1, 256) and m3_short < Fraction(4, 512), "S5_SHORT_1_256", "short-block 1/256 < 1/128")

    # 6. Exact rational contamination-ratio & full-tail bounds for all 128 values at m=255 + 8 contaminated mults
    #    (Exponential bound (1 - 1/(m+1))^(j(j+1)) <= exp(-j(j+1)/(m+1)) follows analytically from 1 - u <= exp(-u).)
    m255 = 255
    h0_255 = 127
    c0_255 = comb_exact(m255, h0_255)
    base_f = Fraction(m255, m255 + 1)
    cur_p = Fraction(1, 1)
    pref_sum = [0] * (h0_255 + 1)
    running = 0
    for i_v in range(h0_255 + 1):
        running += comb_exact(m255, i_v)
        pref_sum[i_v] = running
    for j in range(h0_255 + 1):
        if j > 0:
            cur_p = cur_p * ipow(base_f, 2 * j)
        check(Fraction(comb_exact(m255, h0_255 - j), c0_255) <= cur_p, "S5_CONTAM_RATIO", f"ratio bound failed at j={j}")
        # Full-tail rational bound: sum_{i=0}^{h0-j} C(m,i) <= (h0 - j + 1) * C(m, h0) * (m/(m+1))^(j(j+1))
        check(
            Fraction(pref_sum[h0_255 - j], 1) <= Fraction((h0_255 - j + 1) * c0_255, 1) * cur_p,
            "S5_CONTAM_TAIL",
            f"full-tail rational bound failed at j={j}",
        )
    contam = tuple(
        nv for nv in range(8192, 12288)
        if (nv % 25) == 0 and square_prime_divisors_gt(nv, 4)[2] == 0
    )
    check(
        contam == (8450, 8575, 9025, 9075, 9800, 11025, 12100, 12250),
        "S5_CONTAM_8",
        "exact 8 contaminated multiples of 25 in [8192, 12288)",
    )

    # 7. Circuit boundaries: MOD_6 top-degree coeff c_16 mod (2, 3, 5) == (1, 1, 4),
    #    general Lucas prime-power verification c_{q^a} == (-1)^{q^a} != 0 (mod q), weak mod-6, & MAJ_7 balance regression
    c16 = []
    for q_v in (2, 3, 5):
        acc = 0
        for i in range(0, 17, 6):
            term = comb_exact(16, i)
            acc += -term if ((16 - i) & 1) else term
        c16.append(acc % q_v)
    check(tuple(c16) == (1, 1, 4), "S5_MOD6_114", "MOD_6 c_16 mod (2, 3, 5) == (1, 1, 4)")
    for q_v, exp_list in ((2, (1, 2, 3, 4)), (3, (1, 2, 3)), (5, (1, 2))):
        for a_e in exp_list:
            u_qa = ipow(q_v, a_e)
            acc = 0
            for j_v in range(0, u_qa + 1, 6):
                term = comb_exact(u_qa, j_v)
                acc += -term if ((u_qa - j_v) & 1) else term
            exp_res = (q_v - 1) if ((u_qa & 1) == 1) else 1
            check((acc % q_v) == exp_res and (acc % q_v) != 0, "S5_MOD6_LUCAS_QA", f"MOD_6 c_{u_qa} == (-1)^{u_qa} mod {q_v}")
    # Negative control for uncoupled prime-power arity vs field characteristic: u = 7 (prime), q = 2 -> c_7 = -8 == 0 mod 2, exact deg 5
    c_mod6_7_int = []
    for deg_k in range(8):
        acc = 0
        for j_v in range(0, deg_k + 1, 6):
            term = comb_exact(deg_k, j_v)
            acc += -term if ((deg_k - j_v) & 1) else term
        c_mod6_7_int.append(acc)
    c_mod6_7_f2 = tuple(val % 2 for val in c_mod6_7_int)
    check(
        c_mod6_7_int[7] == -8 and c_mod6_7_f2 == (1, 1, 1, 1, 1, 1, 0, 0),
        "S5_MOD6_U7_F2_COEFF",
        "MOD_6 on u=7 over F_2 has c_7 = -8 == 0 (mod 2) and exact degree 5",
    )
    # Directly verify exact degree-5 polynomial sum_{k=0}^5 E_k(x) mod 2 matches 1[6 | |x|] on all 8 Hamming weights 0..7
    for w_7 in range(8):
        poly_val = sum(comb_exact(w_7, deg_k) for deg_k in range(6)) % 2
        exp_m6 = 1 if (w_7 % 6) == 0 else 0
        check(poly_val == exp_m6, "S5_MOD6_U7_F2_EVAL", f"degree-5 F_2 polynomial matches MOD_6^(7) at weight {w_7}")
    weak6 = tuple((3 * w + 4 * w * w) % 6 for w in range(7))
    check(weak6 == (0, 1, 4, 3, 4, 1, 0), "S5_WEAK6", "3w + 4w^2 mod 6 -> (0,1,4,3,4,1,0)")
    # Majority-balance regression on 7 bits
    maj7_acc = 0
    for mask in range(128):
        w = mask.bit_count()
        check(((2 * w) >= 7) == (w >= 4), "S5_MAJ7_BAL_EQ", "MAJ_7 balance-regression equivalence")
        if w >= 4:
            maj7_acc += 1
    check(maj7_acc == 64, "S5_MAJ7_BAL", "MAJ_7 balanced 64/128")
    print(
        f"  [PASS] Part 5 (Section 5): 4,096 cubes (0), XOR (-2), box(9)==flow(9)==2,624, "
        f"M_3^CRT(V_{{5,7}})=81009/1024 > 1, short-block 1/256 < 1/128, 128/128 rational ratio+tail bounds, "
        f"8 contam mults, MOD_6 (1,1,4), Lucas q^a & u=7/F_2 deg-5 control, MAJ_7 balance."
    )


def main():
    t0 = time.monotonic_ns()
    print(f"Running zero-float exact verification on Python {sys.version.split()[0]}...")
    verify_source_hygiene()
    verify_section1_surrogates()
    verify_section2_universal_comm()
    verify_section3_signed_crt_and_scattered()
    verify_section4_circuits()
    verify_section5_obstructions()
    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"ALL CHECKS PASSED ({CHECKS_RUN} explicit zero-float checks, {elapsed_ms} ms).")


if __name__ == "__main__":
    main()
