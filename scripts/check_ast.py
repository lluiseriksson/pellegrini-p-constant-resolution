"""Strict zero-float AST audit on src/verify_pconstant.py."""
import ast
import sys

def audit(path):
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    float_lits = 0
    float_calls = 0
    float_imports = 0
    truedivs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("mpmath", "numpy", "scipy", "decimal"):
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module in ("mpmath", "numpy", "scipy", "decimal"):
                float_imports += 1
        elif isinstance(node, ast.Div):
            truedivs += 1
    print(f"AST AUDIT {path}: (float_lits={float_lits}, float_calls={float_calls}, float_imports={float_imports}, truediv={truedivs})")
    if (float_lits, float_calls, float_imports, truedivs) != (0, 0, 0, 0):
        sys.exit(1)

if __name__ == "__main__":
    audit(sys.argv[1] if len(sys.argv) > 1 else "src/verify_pconstant.py")
