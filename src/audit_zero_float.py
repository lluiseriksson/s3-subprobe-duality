#!/usr/bin/env python3
"""AST-based static auditor enforcing ZERO floating-point operations in src/verify_all.py."""
import ast
import os
import sys

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics", "random"}
FORBIDDEN_CALLS = {"float", "complex", "round"}


def audit_file(path):
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    errors = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    errors.append(f"Line {node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                errors.append(f"Line {node.lineno}: forbidden from-import '{node.module}'")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"Line {node.lineno}: floating-point literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            errors.append(f"Line {node.lineno}: true-division '/' operator (use '//' or Fraction)")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"Line {node.lineno}: forbidden call '{node.func.id}()'")
    return errors


def main():
    target = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "verify_all.py")
    errs = audit_file(target)
    if errs:
        for e in errs:
            print("AUDIT FAIL:", e)
        sys.exit(1)
    print(f"AST ZERO-FLOAT AUDIT PASSED: {target} (0 float literals, 0 '/' divisions, 0 float imports)")


if __name__ == "__main__":
    main()
