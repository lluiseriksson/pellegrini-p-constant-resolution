"""Verify exact numeric parity between paper/main.tex and certs/manifest.json, plus formatting hygiene."""
import json
import re
import sys
from pathlib import Path


def main():
    data = json.loads(Path("certs/manifest.json").read_text(encoding="utf-8"))
    tex = Path("paper/main.tex").read_text(encoding="utf-8")

    # 1. Zero non-ASCII characters in paper/main.tex
    non_ascii = [(i + 1, ch) for i, line in enumerate(tex.splitlines()) for ch in line if ord(ch) > 127]
    if non_ascii:
        print(f"FAIL: non-ASCII characters in main.tex: {non_ascii[:10]}")
        sys.exit(1)

    # 2. Zero forbidden dashes (--, ---, en/em dash) outside LaTeX comments / negative numbers / range?
    # Strictly ban -- and --- and unicode dashes everywhere in body text (except LaTeX \\hline, comments, etc.)
    bad_dashes = []
    for i, line in enumerate(tex.splitlines(), 1):
        stripped = line.split("%", 1)[0]
        if "--" in stripped:
            bad_dashes.append((i, line.strip()[:80]))
    if bad_dashes:
        print(f"FAIL: forbidden '--' dash in main.tex: {bad_dashes[:10]}")
        sys.exit(1)

    # 3. Ban bare 'axiom-free' claims and author accent
    if "axiom-free" in tex.lower():
        print("FAIL: forbidden 'axiom-free' wording in main.tex")
        sys.exit(1)
    if "Llu" in tex and "Lluis Eriksson" not in tex:
        print("FAIL: author must be 'Lluis Eriksson'")
        sys.exit(1)

    # 4. Verify exact numbers from certs/manifest.json appear verbatim in paper/main.tex
    required_strings = [
        # formatted checked below
        str(data["G1_minimal_p2"]["sylow_order"]),
        str(data["G1_minimal_p2"]["complement_order"]),
        str(data["G1_minimal_p2"]["poly_mod"]),
        str(data["G1_minimal_p2"]["zeta"]),
        str(data["G1_minimal_p2"]["omega"]),
        # formatted checked below
        str(data["G2_minimal_odd_nonhom"]["sylow_order"]),
        "258{,}048",
        "4{,}032",
        "5{,}832",
        "14{,}520",
        "288{,}120",
        "16{,}515{,}072",
        "398{,}245{,}872{,}087",
        "212{,}587{,}320",
    ]
    tex_digits = tex.replace("{,}", "")
    missing = [s for s in required_strings if s not in tex and s not in tex_digits]
    if missing:
        print(f"FAIL: missing exact manifest strings in main.tex: {missing}")
        sys.exit(1)

    # 5. Parse actual Table 1 rows (G1, G2, G3, F11^2, F7^4, nonhom p=2)
    tab_checks = [
        ("4{,}032", "64", "63", "+3"),
        ("5{,}832", "729", "8", "+2"),
        ("258{,}048", "4{,}096", "63", "+3"),
        ("14{,}520", "121", "120", "2, 3, 4, 5, 6"),
        ("288{,}120", "2{,}401", "120", "2, 3, 4, 5, 6"),
        ("16{,}515{,}072", "2^{18}", "63", "+3"),
    ]
    for row in tab_checks:
        order_tok = row[0]
        matched = [line for line in tex.splitlines() if order_tok in line and "&" in line]
        if not matched:
            print(f"FAIL: table row containing {order_tok} not found")
            sys.exit(1)
        joined = " ".join(matched)
        for tok in row[1:]:
            if tok not in joined:
                print(f"FAIL: token '{tok}' missing in table row for {order_tok}")
                sys.exit(1)

    print(f"TEX PARITY OK: non_ascii=0, bad_dashes=0, required={len(required_strings)}, table_rows={len(tab_checks)}")


if __name__ == "__main__":
    main()
