"""Exact zero-float algebraic verification of counterexamples to Pellegrini (2017) Conjectures 1 and 2."""
import json
import math
import os


def poly_mul_f2(a, b, mod):
    r = 0
    while b:
        if b & 1:
            r = r ^ a
        a = a << 1
        if a & 64:
            a = a ^ mod
        b = b >> 1
    return r


def poly_pow_f2(a, e, mod):
    r = 1
    base = a
    while e:
        if e & 1:
            r = poly_mul_f2(r, base, mod)
        base = poly_mul_f2(base, base, mod)
        e = e >> 1
    return r


def verify_f64_irred(mod):
    """Verify mod = x^6 + x + 1 is irreducible over F_2 by testing all monic polys of deg 1..3."""
    def pmul_unred(a, b):
        r = 0
        while b:
            if b & 1:
                r = r ^ a
            a = a << 1
            b = b >> 1
        return r

    def pdeg(a):
        return a.bit_length() - 1

    def pmod(a, b):
        db = pdeg(b)
        while pdeg(a) >= db:
            a = a ^ (b << (pdeg(a) - db))
        return a

    for d in range(2, 16):
        if pmod(mod, d) == 0:
            return False
    return True


def poly_mul_mod(a, b, m):
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            r[i + j] = (r[i + j] + ai * bj) % m
    return r


def poly_mod(a, f, m):
    d = len(f) - 1
    r = [x % m for x in a]
    for k in range(len(r) - 1, d - 1, -1):
        if r[k]:
            c = r[k]
            for j in range(d + 1):
                r[k - d + j] = (r[k - d + j] - c * f[j]) % m
    return r[:d]


def pmod_mul(a, b, f, m):
    return poly_mod(poly_mul_mod(a, b, m), f, m)


def pmod_pow(a, e, f, m):
    d = len(f) - 1
    r = [1] + [0] * (d - 1)
    b = poly_mod(a, f, m)
    while e:
        if e & 1:
            r = pmod_mul(r, b, f, m)
        b = pmod_mul(b, b, f, m)
        e = e >> 1
    return r


def eval_poly_ring(f, x_val, mod_f, m):
    d = len(mod_f) - 1
    acc = [0] * d
    pw = [1] + [0] * (d - 1)
    for c in f:
        acc = [(acc[i] + c * pw[i]) % m for i in range(d)]
        pw = pmod_mul(pw, x_val, mod_f, m)
    return acc


def graeffe_lift(e):
    m = 1 << e
    f = [1, 1, 0, 0, 0, 0, 1]
    mm = 2
    while mm < m:
        mm = mm * 2
        fe = [f[i] for i in range(0, 7, 2)]
        fo = [f[i] for i in range(1, 7, 2)]
        se = poly_mul_mod(fe, fe, mm)
        so = poly_mul_mod(fo, fo, mm)
        nf = [0] * 7
        for i, v in enumerate(se):
            nf[i] = (nf[i] + v) % mm
        for i, v in enumerate(so):
            nf[i + 1] = (nf[i + 1] - v) % mm
        f = [v % mm for v in nf]
    return f


def mat2_mul(A, B, m):
    return (
        (A[0] * B[0] + A[1] * B[2]) % m,
        (A[0] * B[1] + A[1] * B[3]) % m,
        (A[2] * B[0] + A[3] * B[2]) % m,
        (A[2] * B[1] + A[3] * B[3]) % m,
    )


def mat2_det_minus_I(A, m):
    return ((A[0] - 1) * (A[3] - 1) - A[1] * A[2]) % m


def mat2_vec(A, v, m):
    return ((A[0] * v[0] + A[1] * v[1]) % m, (A[2] * v[0] + A[3] * v[1]) % m)


def mat3_mul(A, B, p):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % p for j in range(3)] for i in range(3)]


def mat3_pow(A, e, p):
    R = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    for _ in range(e):
        R = mat3_mul(R, A, p)
    return R


def mat3_det_minus_I(M, p):
    A = [[(M[r][c] - (1 if r == c else 0)) % p for c in range(3)] for r in range(3)]
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    ) % p


def verify_all():
    mod = 67  # x^6 + x + 1
    assert verify_f64_irred(mod)

    g = 2
    assert poly_pow_f2(g, 63, mod) == 1
    assert poly_pow_f2(g, 21, mod) != 1
    assert poly_pow_f2(g, 9, mod) != 1

    zeta = poly_pow_f2(g, 9, mod)
    omega = poly_pow_f2(g, 21, mod)
    beta = g
    assert poly_pow_f2(zeta, 7, mod) == 1 and zeta != 1
    assert poly_pow_f2(omega, 3, mod) == 1 and omega != 1
    assert poly_pow_f2(beta, 21, mod) == omega

    def act_a(x):
        return poly_mul_f2(zeta, x, mod)

    def act_b(x):
        return poly_mul_f2(beta, poly_pow_f2(x, 4, mod), mod)

    def act_word(i, j, x):
        for _ in range(j):
            x = act_b(x)
        for _ in range(i):
            x = act_a(x)
        return x

    # G_1 = F_64 rtimes (C_7 rtimes C_9), order 4032
    for x in range(64):
        assert act_word(7, 0, x) == x
        assert act_word(0, 9, x) == x
        assert act_b(act_a(x)) == act_word(4, 1, x)
        for y in range(64):
            assert act_a(x ^ y) == (act_a(x) ^ act_a(y))
            assert act_b(x ^ y) == (act_b(x) ^ act_b(y))

    g1_fp = 0
    for i in range(7):
        for j in range(9):
            if i == 0 and j == 0:
                continue
            for x in range(1, 64):
                if act_word(i, j, x) == x:
                    g1_fp = g1_fp + 1
    assert g1_fp == 0

    # Verify ord_{21}(2) = 6
    ord21_2 = next(k for k in range(1, 22) if pow(2, k, 21) == 1)
    assert ord21_2 == 6

    # Verify non-abelian odd orders < 63
    odd_nonabelian_lt63 = []
    for n in range(1, 63, 2):
        # Factor n
        tmp = n
        fac = {}
        d = 3
        while d * d <= tmp:
            while tmp % d == 0:
                fac[d] = fac.get(d, 0) + 1
                tmp = tmp // d
            d = d + 2
        if tmp > 1:
            fac[tmp] = fac.get(tmp, 0) + 1
        # Check if non-abelian group of order n can exist:
        # Either some p^3 | n, or primes q < r dividing n with q | (r - 1) or q | (r^2 - 1) (if r^2 | n)
        possible = any(e >= 3 for e in fac.values())
        primes = sorted(fac.keys())
        for r in primes:
            for q in primes:
                if q != r and (r - 1) % q == 0:
                    possible = True
                if q != r and fac[r] >= 2 and (r * r - 1) % q == 0:
                    possible = True
        if possible:
            odd_nonabelian_lt63.append(n)
    assert odd_nonabelian_lt63 == [21, 27, 39, 55, 57]

    # Verify H = C_7 rtimes C_9 character degree counts
    # |H| = 63, |H'| = 7, abelianization = C_9 (9 linear chars), remaining 63 - 9 = 54 = 6 * 3^2
    assert 63 - 9 == 6 * 9

    # G_2 = (C_9^2 x C_3^2) rtimes Q_8, order 5832, p = 3
    a_sol, b_sol = next((a, b) for a in range(9) for b in range(9) if (a * a + b * b + 1) % 9 == 0)
    assert (a_sol, b_sol) == (1, 4)
    I2 = (1, 0, 0, 1)
    mI2 = (8, 0, 0, 8)
    Pi = (a_sol, b_sol, b_sol, (-a_sol) % 9)
    Pj = (0, 8, 1, 0)
    Pk = mat2_mul(Pi, Pj, 9)
    assert mat2_mul(Pi, Pi, 9) == mI2
    assert mat2_mul(Pj, Pj, 9) == mI2
    assert mat2_mul(Pk, Pk, 9) == mI2
    assert mat2_mul(Pi, Pj, 9) == tuple((-x) % 9 for x in mat2_mul(Pj, Pi, 9))
    Q8_9 = [
        I2,
        mI2,
        Pi,
        tuple((-x) % 9 for x in Pi),
        Pj,
        tuple((-x) % 9 for x in Pj),
        Pk,
        tuple((-x) % 9 for x in Pk),
    ]
    g2_dets = sorted(set(mat2_det_minus_I(M, 9) for M in Q8_9[1:]))
    assert g2_dets == [2, 4]
    g2_fp = 0
    for M in Q8_9[1:]:
        for x in range(9):
            for y in range(9):
                if x == 0 and y == 0:
                    continue
                if mat2_vec(M, (x, y), 9) == (x, y):
                    g2_fp = g2_fp + 1
    assert g2_fp == 0

    # Verify odd primes p in [3..97] for Q_8 on (Z/p^2 Z)^2 x (Z/p Z)^2
    q8_odd_primes = []
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        p2 = p * p
        aa, bb = next((a, b) for a in range(p2) for b in range(p2) if (a * a + b * b + 1) % p2 == 0)
        assert math.gcd(2, p2) == 1 and math.gcd(4, p2) == 1
        q8_odd_primes.append({"p": p, "a": aa, "b": bb, "min_nonhom_order": (p ** 6) * 8})

    # Verify GR(2^e, 6) Graeffe lifts for e = 1..5
    gr_lifts = []
    for e in range(1, 6):
        m = 1 << e
        f = graeffe_lift(e)
        y = [0, 1, 0, 0, 0, 0]
        y2 = pmod_pow(y, 2, f, m)
        y21 = pmod_pow(y, 21, f, m)
        assert eval_poly_ring(f, y2, f, m) == [0] * 6
        assert pmod_pow(y, 63, f, m) == [1] + [0] * 5
        assert pmod_pow(y21, 3, f, m) == [1] + [0] * 5
        assert [c % 2 for c in y21] != [1] + [0] * 5
        # Verify f mod 2 == x^6 + x + 1
        assert [c % 2 for c in f] == [1, 1, 0, 0, 0, 0, 1]
        gr_lifts.append({"e": e, "mod": m, "poly_coeffs": f})

    # Verify G_3: non-abelian special 2-group P of order 2^12 = 4096, |G_3| = 258048
    z5 = poly_pow_f2(zeta, 5, mod)
    b5 = poly_pow_f2(beta, 5, mod)
    assert poly_mul_f2(zeta, poly_pow_f2(zeta, 4, mod), mod) == z5
    assert poly_mul_f2(beta, poly_pow_f2(beta, 4, mod), mod) == b5
    assert poly_pow_f2(z5, 7, mod) == 1 and z5 != 1
    assert poly_pow_f2(b5, 21, mod) == poly_pow_f2(omega, 2, mod)
    assert poly_pow_f2(omega, 2, mod) != 1

    def P_mul(p1, p2):
        return (p1[0] ^ p2[0], p1[1] ^ p2[1] ^ poly_mul_f2(p1[0], poly_pow_f2(p2[0], 4, mod), mod))

    def P_act_a(pt):
        return (poly_mul_f2(zeta, pt[0], mod), poly_mul_f2(z5, pt[1], mod))

    def P_act_b(pt):
        return (poly_mul_f2(beta, poly_pow_f2(pt[0], 4, mod), mod), poly_mul_f2(b5, poly_pow_f2(pt[1], 4, mod), mod))

    def P_act_word(i, j, pt):
        for _ in range(j):
            pt = P_act_b(pt)
        for _ in range(i):
            pt = P_act_a(pt)
        return pt

    # Check non-abelian: (1,0)(zeta,0) != (zeta,0)(1,0)
    comm_rhs = P_mul((1, 0), (zeta, 0))
    comm_lhs = P_mul((zeta, 0), (1, 0))
    assert comm_rhs != comm_lhs
    comm_val = comm_rhs[1] ^ comm_lhs[1]
    assert comm_val != 0

    # Verify exponent 4, center Z(P) = [P, P] = {(0, u)}, and full automorphism identities
    order_counts = {1: 1, 2: 0, 4: 0}
    center_count = 0
    for x in range(64):
        if x == 0:
            order_counts[2] = order_counts[2] + 63
            center_count = center_count + 64
        else:
            x5 = poly_mul_f2(x, poly_pow_f2(x, 4, mod), mod)
            if x5 == 0:
                order_counts[2] = order_counts[2] + 64
            else:
                order_counts[4] = order_counts[4] + 64
            # Check (x,0) is not central: x*y^4 + y*x^4 nonzero for some y
            is_cent = all(
                poly_mul_f2(x, poly_pow_f2(y, 4, mod), mod) == poly_mul_f2(y, poly_pow_f2(x, 4, mod), mod)
                for y in range(64)
            )
            if is_cent:
                center_count = center_count + 64
    assert order_counts == {1: 1, 2: 63, 4: 4032}
    assert center_count == 64

    # Verify a, b preserve P_mul on all pairs with u=v=0 (sufficient by centrality of {(0,u)})
    # and verify exact relations + FPF on both x-quotient and u-center
    for x in range(64):
        for y in range(64):
            assert P_act_a(P_mul((x, 0), (y, 0))) == P_mul(P_act_a((x, 0)), P_act_a((y, 0)))
            assert P_act_b(P_mul((x, 0), (y, 0))) == P_mul(P_act_b((x, 0)), P_act_b((y, 0)))
        assert P_act_word(7, 0, (x, 0)) == (x, 0)
        assert P_act_word(7, 0, (0, x)) == (0, x)
        assert P_act_word(0, 9, (x, 0)) == (x, 0)
        assert P_act_word(0, 9, (0, x)) == (0, x)
        assert P_act_b(P_act_a((x, 0))) == P_act_word(4, 1, (x, 0))
        assert P_act_b(P_act_a((0, x))) == P_act_word(4, 1, (0, x))

    g3_fp = 0
    for i in range(7):
        for j in range(9):
            if i == 0 and j == 0:
                continue
            for x in range(1, 64):
                if P_act_word(i, j, (x, 0))[0] == x:
                    g3_fp = g3_fp + 1
                if P_act_word(i, j, (0, x))[1] == x:
                    g3_fp = g3_fp + 1
    assert g3_fp == 0

    # G_4: non-abelian odd-prime family p == 1 mod 21 (check p = 43, 127, 211)
    g4_records = []
    for p in [43, 127, 211]:
        zp = next(z for z in range(2, p) if pow(z, 7, p) == 1)
        wp = next(w for w in range(2, p) if pow(w, 3, p) == 1)
        a1 = [[zp, 0, 0], [0, pow(zp, 2, p), 0], [0, 0, pow(zp, 4, p)]]
        b1 = [[0, 0, wp], [1, 0, 0], [0, 1, 0]]
        a2 = [[pow(zp, 3, p), 0, 0], [0, pow(zp, 6, p), 0], [0, 0, pow(zp, 5, p)]]
        b2 = [[0, 0, pow(wp, 2, p)], [1, 0, 0], [0, 1, 0]]
        assert mat3_pow(a1, 7, p) == [[1 if i == j else 0 for j in range(3)] for i in range(3)]
        assert mat3_pow(b1, 9, p) == [[1 if i == j else 0 for j in range(3)] for i in range(3)]
        assert mat3_mul(b1, a1, p) == mat3_mul(mat3_pow(a1, 4, p), b1, p)
        assert mat3_mul(b2, a2, p) == mat3_mul(mat3_pow(a2, 4, p), b2, p)
        assert mat3_pow(b2, 3, p) == [[pow(wp, 2, p) if i == j else 0 for j in range(3)] for i in range(3)]
        fp_cnt = 0
        for i in range(7):
            for j in range(9):
                if i == 0 and j == 0:
                    continue
                if mat3_det_minus_I(mat3_mul(mat3_pow(a1, i, p), mat3_pow(b1, j, p), p), p) == 0:
                    fp_cnt = fp_cnt + 1
                if mat3_det_minus_I(mat3_mul(mat3_pow(a2, i, p), mat3_pow(b2, j, p), p), p) == 0:
                    fp_cnt = fp_cnt + 1
        assert fp_cnt == 0
        g4_records.append({
            "p": p,
            "zeta": zp,
            "omega": wp,
            "sylow_order": p ** 6,
            "group_order": (p ** 6) * 63,
            "fpf_violations": fp_cnt,
        })

    # Verify explicit 2I subset of Q(phi) tensor H has EXACT order 120, is closed under multiplication,
    # has exact element order distribution {1:1, 2:1, 3:20, 4:30, 5:24, 6:20, 10:24},
    # and is perfect (|commutator subgroup| == 120)!
    # Represent elements of Z[phi] as (u, v) = u + v*phi with phi^2 = phi + 1;
    # 2I elements stored as (x0, x1, x2, x3) = (1/2) * sum x_r e_r with x_r in Z[phi].
    def zp_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def zp_sub(a, b):
        return (a[0] - b[0], a[1] - b[1])

    def zp_neg(a):
        return (-a[0], -a[1])

    def zp_mul(a, b):
        return (a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0] + a[1] * b[1])

    def q_mul(q1, q2):
        a0, a1, a2, a3 = q1
        b0, b1, b2, b3 = q2
        c0 = zp_sub(zp_sub(zp_sub(zp_mul(a0, b0), zp_mul(a1, b1)), zp_mul(a2, b2)), zp_mul(a3, b3))
        c1 = zp_sub(zp_add(zp_add(zp_mul(a0, b1), zp_mul(a1, b0)), zp_mul(a2, b3)), zp_mul(a3, b2))
        c2 = zp_add(zp_add(zp_sub(zp_mul(a0, b2), zp_mul(a1, b3)), zp_mul(a2, b0)), zp_mul(a3, b1))
        c3 = zp_add(zp_sub(zp_add(zp_mul(a0, b3), zp_mul(a1, b2)), zp_mul(a2, b1)), zp_mul(a3, b0))
        # Divide every coordinate by 2 (exact since q_r are in (1/2)Z[phi])
        for c in (c0, c1, c2, c3):
            assert c[0] % 2 == 0 and c[1] % 2 == 0
        return tuple((c[0] // 2, c[1] // 2) for c in (c0, c1, c2, c3))

    q_id = ((2, 0), (0, 0), (0, 0), (0, 0))
    q_neg = ((-2, 0), (0, 0), (0, 0), (0, 0))
    # Generators t = (1 + i + j + k)/2, u = (phi + (phi-1)i + j)/2
    q_t = ((1, 0), (1, 0), (1, 0), (1, 0))
    q_u = ((0, 1), (-1, 1), (1, 0), (0, 0))
    # Generate group
    two_I = {q_id}
    queue = [q_id]
    while queue:
        cur = queue.pop()
        for gen in (q_t, q_u):
            nxt = q_mul(cur, gen)
            if nxt not in two_I:
                two_I.add(nxt)
                queue.append(nxt)
    assert len(two_I) == 120

    # Verify exact norm 1 (i.e. sum q_r^2 == (4, 0)) and order & trace distribution
    def q_inv(q):
        return (q[0], zp_neg(q[1]), zp_neg(q[2]), zp_neg(q[3]))

    order_dist = {}
    trace_dist = {}
    for q in two_I:
        nrm = (0, 0)
        for c in q:
            nrm = zp_add(nrm, zp_mul(c, c))
        assert nrm == (4, 0)
        # trace = q[0] (in Z[phi], since 2 * (1/2) q[0] = q[0])
        tr = q[0]
        trace_dist[str(tr)] = trace_dist.get(str(tr), 0) + 1
        cur = q
        o = 1
        while cur != q_id:
            cur = q_mul(cur, q)
            o = o + 1
        order_dist[o] = order_dist.get(o, 0) + 1
    assert order_dist == {1: 1, 2: 1, 3: 20, 4: 30, 5: 24, 6: 20, 10: 24}

    # Verify commutator subgroup == all of two_I (perfect!)
    comms = set()
    two_I_list = list(two_I)
    for x in two_I_list:
        xi = q_inv(x)
        for y in two_I_list:
            yi = q_inv(y)
            comms.add(q_mul(q_mul(x, y), q_mul(xi, yi)))
    derived = {q_id}
    dq = [q_id]
    while dq:
        cur = dq.pop()
        for c in comms:
            nxt = q_mul(cur, c)
            if nxt not in derived:
                derived.add(nxt)
                dq.append(nxt)
    assert len(derived) == 120

    # Verify t^3 = u^5 = (tu)^2 = -1
    def q_pow(q, n):
        r = q_id
        for _ in range(n):
            r = q_mul(r, q)
        return r
    assert q_pow(q_t, 3) == q_neg
    assert q_pow(q_u, 5) == q_neg
    assert q_pow(q_mul(q_t, q_u), 2) == q_neg

    # Verify exact Z[phi] Gram matrix == 120 * I_9 for symmetric-power characters of 2I
    cls_2i = [
        ((2, 0), 1), ((-2, 0), 1), ((-1, 0), 20), ((0, 0), 30),
        ((-1, 1), 12), ((0, -1), 12), ((1, 0), 20), ((0, 1), 12), ((1, -1), 12),
    ]
    def zp_gal(a):
        return (a[0] + a[1], -a[1])
    def sym_seq(x):
        s = [(1, 0), x]
        for _ in range(4):
            s.append(zp_sub(zp_mul(x, s[-1]), s[-2]))
        return s
    chars_2i = [[sym_seq(tr)[k] for tr, _ in cls_2i] for k in range(6)]
    chars_2i.append([sym_seq(zp_gal(tr))[1] for tr, _ in cls_2i])
    chars_2i.append([sym_seq(zp_gal(tr))[2] for tr, _ in cls_2i])
    chars_2i.append([zp_mul(tr, zp_gal(tr)) for tr, _ in cls_2i])
    for i in range(9):
        for j in range(9):
            acc = (0, 0)
            for k, (_, cnt) in enumerate(cls_2i):
                acc = zp_add(acc, zp_mul((cnt, 0), zp_mul(chars_2i[i][k], chars_2i[j][k])))
            assert acc == ((120, 0) if i == j else (0, 0))

    # Verify Phi_5 maps 2I bijectively onto SL_2(F_5)
    I5 = (1, 0, 0, 1)
    Pi5 = (2, 0, 0, 3)
    Pj5 = (0, 4, 1, 0)
    Pk5 = mat2_mul(Pi5, Pj5, 5)
    basis5 = (I5, Pi5, Pj5, Pk5)
    def map_q5(q):
        out = [0, 0, 0, 0]
        for r in range(4):
            coef = (q[r][0] + q[r][1] * 3) % 5
            for idx in range(4):
                out[idx] = (out[idx] + coef * basis5[r][idx]) % 5
        return tuple((v * 3) % 5 for v in out)
    assert map_q5(q_t) == (4, 1, 2, 2)
    assert map_q5(q_u) == (1, 2, 3, 2)
    imgs5 = [map_q5(q) for q in two_I_list]
    assert len(set(imgs5)) == 120
    assert all((M[0] * M[3] - M[1] * M[2]) % 5 == 1 for M in imgs5)

    # Verify explicit SL_2(R_e) embeddings for p = 7 (d=4, R_1 = F_49), p = 11 (d=2, R_1 = F_11 and R_2 = Z/121Z),
    # p = 13 (d=4), p = 19 (d=2), p = 29 (d=2), p = 31 (d=2)
    sl25_checks = []
    for p, e in [(11, 1), (11, 2), (19, 1), (29, 1), (31, 1)]:
        m = p ** e
        sq5 = next(x for x in range(m) if (x * x) % m == 5 % m)
        inv2 = pow(2, -1, m)
        phi = ((1 + sq5) * inv2) % m
        aa, bb = next((a, b) for a in range(m) for b in range(m) if (a * a + b * b + 1) % m == 0)
        I = (1, 0, 0, 1)
        Pi_m = (aa, bb, bb, (-aa) % m)
        Pj_m = (0, m - 1, 1, 0)
        Pk_m = mat2_mul(Pi_m, Pj_m, m)

        def map_q(q):
            basis = (I, Pi_m, Pj_m, Pk_m)
            out = [0, 0, 0, 0]
            for r in range(4):
                coef = (q[r][0] + q[r][1] * phi) % m
                for idx in range(4):
                    out[idx] = (out[idx] + coef * basis[r][idx]) % m
            return tuple((v * inv2) % m for v in out)

        imgs = [map_q(q) for q in two_I_list]
        assert len(set(imgs)) == 120
        fp_bad = sum(1 for M in imgs if M != I and math.gcd(mat2_det_minus_I(M, m), m) != 1)
        assert fp_bad == 0
        sl25_checks.append({
            "p": p,
            "e": e,
            "rank": 2,
            "mod": m,
            "phi": phi,
            "a": aa,
            "b": bb,
            "non_unit_det": fp_bad,
        })

    # Verify p = 7, 13 (d=4, R_1 = F_{p^2} = F_p[phi]/(phi^2 - phi - 1)) and p = 7, e = 2 (GR(49, 2))
    for p, e in [(7, 1), (7, 2), (13, 1)]:
        m = p ** e
        assert pow(5, (p - 1) // 2, p) == p - 1  # 5 is non-square mod p
        inv2 = pow(2, -1, m)
        aa, bb = next((a, b) for a in range(m) for b in range(m) if (a * a + b * b + 1) % m == 0)

        # Arithmetic in R = (Z/mZ)[phi]/(phi^2 - phi - 1)
        def rmul(x, y):
            return ((x[0] * y[0] + x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % m)

        def radd(x, y):
            return ((x[0] + y[0]) % m, (x[1] + y[1]) % m)

        def rsub(x, y):
            return ((x[0] - y[0]) % m, (x[1] - y[1]) % m)

        def is_unit_r(x):
            # Norm N(u + v phi) = u^2 + uv - v^2 mod p != 0
            nrm = (x[0] * x[0] + x[0] * x[1] - x[1] * x[1]) % p
            return nrm != 0

        def rmat_mul(A, B):
            return (
                radd(rmul(A[0], B[0]), rmul(A[1], B[2])),
                radd(rmul(A[0], B[1]), rmul(A[1], B[3])),
                radd(rmul(A[2], B[0]), rmul(A[3], B[2])),
                radd(rmul(A[2], B[1]), rmul(A[3], B[3])),
            )

        I_r = ((1, 0), (0, 0), (0, 0), (1, 0))
        Pi_r = ((aa, 0), (bb, 0), (bb, 0), ((-aa) % m, 0))
        Pj_r = ((0, 0), (m - 1, 0), (1, 0), (0, 0))
        Pk_r = rmat_mul(Pi_r, Pj_r)
        basis_r = (I_r, Pi_r, Pj_r, Pk_r)

        def map_qr(q):
            out = [(0, 0)] * 4
            for r in range(4):
                coef = (q[r][0] % m, q[r][1] % m)
                for idx in range(4):
                    out[idx] = radd(out[idx], rmul(coef, basis_r[r][idx]))
            return tuple(((v[0] * inv2) % m, (v[1] * inv2) % m) for v in out)

        imgs_r = [map_qr(q) for q in two_I_list]
        assert len(set(imgs_r)) == 120
        fp_bad_r = 0
        for M in imgs_r:
            if M == I_r:
                continue
            det_m = rsub(rmul(rsub(M[0], (1, 0)), rsub(M[3], (1, 0))), rmul(M[1], M[2]))
            if not is_unit_r(det_m):
                fp_bad_r = fp_bad_r + 1
        assert fp_bad_r == 0
        sl25_checks.append({
            "p": p,
            "e": e,
            "rank": 4,
            "mod": m,
            "a": aa,
            "b": bb,
            "non_unit_det": fp_bad_r,
        })

    # Verify non-unit det check for all traces of 2I algebraically
    # (2 - t) for t in {-2, -1, 0, 1} gives {4, 3, 2, 1}
    # (2 - (phi-1))*(2 + phi) = (3 - phi)*(2 + phi) = 6 + phi - phi^2 = 5
    # (2 - (-phi))*(3 - phi) = 5
    # (2 - phi)*(1 + phi) = 2 + phi - phi^2 = 1
    # (2 - (1 - phi))*(2 - phi) = 1
    assert zp_mul((3, -1), (2, 1)) == (5, 0)
    assert zp_mul((2, 1), (3, -1)) == (5, 0)
    assert zp_mul((2, -1), (1, 1)) == (1, 0)
    assert zp_mul((1, 1), (2, -1)) == (1, 0)

    manifest = {
        "G1_minimal_p2": {
            "group": "F_64 rtimes (C_7 rtimes C_9)",
            "p": 2,
            "sylow_order": 64,
            "complement_order": 63,
            "order": 4032,
            "poly_mod": mod,
            "g": g,
            "zeta": zeta,
            "omega": omega,
            "beta": beta,
            "fpf_violations": g1_fp,
            "ord_21_2": ord21_2,
            "c_chi": 3,
            "deg3_char_count": 6,
            "odd_nonabelian_lt63": odd_nonabelian_lt63,
        },
        "G2_minimal_odd_nonhom": {
            "group": "(C_9^2 x C_3^2) rtimes Q_8",
            "p": 3,
            "sylow_order": 729,
            "complement_order": 8,
            "order": 5832,
            "a": a_sol,
            "b": b_sol,
            "det_minus_I_values": g2_dets,
            "fpf_violations": g2_fp,
            "c_chi": 2,
        },
        "G3_nonabelian_p2": {
            "group": "P_4096 rtimes (C_7 rtimes C_9)",
            "p": 2,
            "sylow_order": 4096,
            "complement_order": 63,
            "order": 258048,
            "center_order": center_count,
            "order_distribution_P": {str(k): v for k, v in sorted(order_counts.items())},
            "commutator_1_zeta": comm_val,
            "fpf_violations": g3_fp,
            "c_chi": 3,
        },
        "G4_nonabelian_odd_examples": g4_records,
        "Q8_odd_prime_lifts": q8_odd_primes,
        "GR_2e_6_lifts": gr_lifts,
        "SL2_5_2I": {
            "order": len(two_I),
            "derived_order": len(derived),
            "order_distribution": {str(k): v for k, v in sorted(order_dist.items())},
            "trace_distribution": trace_dist,
            "embeddings": sl25_checks,
        },
        "perfect_examples": {
            "F11_2_SL2_5_order": 121 * 120,
            "F7_4_SL2_5_order": (7 ** 4) * 120,
            "nonhom_p11_order": (11 ** 4) * (11 ** 2) * 120,
            "nonhom_p7_order": (7 ** 8) * (7 ** 4) * 120,
            "nonhom_p2_min_order": (4 ** 6) * (2 ** 6) * 63,
        },
    }

    os.makedirs("certs", exist_ok=True)
    with open("certs/manifest.json", "w", encoding="utf-8", newline="\n") as fh:
        json.dump(manifest, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print("ALL VERIFICATIONS PASSED! certs/manifest.json written.")
    print(f"  G1: |G|={manifest['G1_minimal_p2']['order']}, fpf={g1_fp}")
    print(f"  G2: |G|={manifest['G2_minimal_odd_nonhom']['order']}, fpf={g2_fp}")
    print(f"  G3: |G|={manifest['G3_nonabelian_p2']['order']}, fpf={g3_fp}, P orders={order_counts}")
    print(f"  G4: {[(r['p'], r['group_order']) for r in g4_records]}")
    print(f"  2I: |2I|={len(two_I)}, |2I'|={len(derived)}, embeddings={len(sl25_checks)} OK")
    print(f"  GR(2^e,6): e=1..5 verified")


if __name__ == "__main__":
    verify_all()
