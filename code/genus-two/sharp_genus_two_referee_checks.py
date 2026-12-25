"""Compatibility entry point for the original referee report.

The integrated paper now uses these checks in sharp_genus_two_checks.py.
"""
from sharp_genus_two_checks import check_examples, check_normals, check_parameters

if __name__ == "__main__":
    check_examples()
    check_normals()
    check_parameters()
