"""High-precision (50-digit) mpmath numerical cross-check of character orthogonality."""
import json
import mpmath as mp

mp.mp.dps = 50


def check_all():
    with open("certs/manifest.json", "r", encoding="utf-8") as fh:
        data = json.load(fh)

    results = []

    # 1. H = C_7 rtimes C_9: 9 linear chars + 6 irreducible chars of degree 3.
    # For each degree-3 char chi = Ind_{<a, b^3>}^H(lambda x mu) with lambda != 1:
    #   chi(1) = 3, chi(b^3) = 3*omega^r, chi(b^6) = 3*omega^{2r}
    #   chi(a^k b^{3s}) = (sum_{j in {1,2,4}} zeta7^{j*k}) * omega^{r*s} (k != 0)
    #   chi(g) = 0 on all 42 elements outside <a, b^3>
    # Check sum |chi(g)|^2 == 63 and sum chi(g) == 0 for r = 0, 1, 2 (and both orbits of k)
    zeta7 = mp.exp(2 * mp.pi * mp.j / 7)
    omega3 = mp.exp(2 * mp.pi * mp.j / 3)
    max_res = mp.mpf(0)
    for r in (0, 1, 2):
        for orb in ((1, 2, 4), (3, 6, 5)):
            norm_sq = mp.mpf(0)
            char_sum = mp.mpc(0)
            for s in (0, 1, 2):
                for k in range(7):
                    val = sum(zeta7 ** (t * k) for t in orb) * (omega3 ** (r * s))
                    norm_sq += abs(val) ** 2
                    char_sum += val
            # Remaining 42 elements have character value 0
            res1 = abs(norm_sq - mp.mpf(63))
            res2 = abs(char_sum)
            max_res = max(max_res, res1, res2)
            assert res1 < mp.mpf("1e-45") and res2 < mp.mpf("1e-45")

    # Cross-check Frobenius group G_1 (|G|=4032), G_3 (|G|=258048), G_4 (p=43):
    # Inflated chi takes value 3 on all of K (hence all p-singular elements!)
    for label, K_sz in [("G1", 64), ("G3", 4096), ("G4_p43", 43 ** 6)]:
        norm_G = mp.mpf(K_sz) * mp.mpf(63)
        res = abs(norm_G - mp.mpf(data["G1_minimal_p2"]["order"] if label == "G1" else (
            data["G3_nonabelian_p2"]["order"] if label == "G3" else data["G4_nonabelian_odd_examples"][0]["group_order"]
        )))
        max_res = max(max_res, res)
        assert res < mp.mpf("1e-45")
    results.append({"family": "C7_rtimes_C9_deg3_inflations", "count": 6, "max_residual_50dps": mp.nstr(max_res, 6)})

    # 2. Q_8 degree-2 character: chi(1)=2, chi(-1)=-2, chi(+-i,+-j,+-k)=0
    q8_norm = mp.mpf(4 + 4 + 6 * 0)
    q8_sum = mp.mpf(2 - 2 + 0)
    assert abs(q8_norm - 8) < mp.mpf("1e-45") and abs(q8_sum) < mp.mpf("1e-45")
    # G_2 inflation: |K| = 729, sum |chi|^2 = 729 * 8 = 5832
    assert abs(mp.mpf(729) * q8_norm - mp.mpf(data["G2_minimal_odd_nonhom"]["order"])) < mp.mpf("1e-45")
    results.append({"family": "Q8_deg2_inflation_G2", "count": 1, "max_residual_50dps": "0"})

    # 3. SL_2(5) character table orthogonality (orders 1:1, 2:1, 3:20, 4:30, 5:24 (12+12), 6:20, 10:24 (12+12))
    phi = (mp.mpf(1) + mp.sqrt(5)) / 2
    phi_bar = (mp.mpf(1) - mp.sqrt(5)) / 2
    sizes = [1, 1, 20, 30, 12, 12, 20, 12, 12]
    assert sum(sizes) == 120
    chars = {
        "chi_1":  [1,  1,  1,  1,  1,        1,        1,  1,         1],
        "chi_2a": [2, -2, -1,  0, -phi,     -phi_bar,  1,  phi,       phi_bar],
        "chi_2b": [2, -2, -1,  0, -phi_bar, -phi,      1,  phi_bar,   phi],
        "chi_3a": [3,  3,  0, -1,  phi,      phi_bar,  0,  phi,       phi_bar],
        "chi_3b": [3,  3,  0, -1,  phi_bar,  phi,      0,  phi_bar,   phi],
        "chi_4a": [4, -4,  1,  0, -1,       -1,       -1,  1,         1],
        "chi_4b": [4,  4,  1,  0, -1,       -1,        1, -1,        -1],
        "chi_5":  [5,  5, -1,  1,  0,        0,       -1,  0,         0],
        "chi_6":  [6, -6,  0,  0,  1,        1,        0, -1,        -1],
    }
    sl_max = mp.mpf(0)
    names = list(chars.keys())
    for i, ni in enumerate(names):
        for j, nj in enumerate(names):
            ip = sum(mp.mpf(sizes[k]) * mp.mpf(chars[ni][k]) * mp.mpf(chars[nj][k]) for k in range(9))
            target = mp.mpf(120) if i == j else mp.mpf(0)
            res = abs(ip - target)
            sl_max = max(sl_max, res)
            assert res < mp.mpf("1e-45"), f"SL2(5) orthogonality fail: {ni}, {nj}, res={res}"
    # Sum of squares of degrees == 120
    assert sum(chars[n][0] ** 2 for n in names) == 120
    results.append({"family": "SL2_5_full_character_table", "count": 9, "max_residual_50dps": mp.nstr(sl_max, 6)})

    print("MPMATH 50-DPS CROSS-CHECK PASSED:")
    for r in results:
        print(" ", r)


if __name__ == "__main__":
    check_all()
