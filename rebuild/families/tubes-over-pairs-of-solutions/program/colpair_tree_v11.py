"""As version 10, with the second form of the cross leaf (crossleaf_v2.py)."""
#!/usr/bin/env python3
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v10 as V10  # noqa: E402
import crossleaf_v2 as XL2  # noqa: E402
V10.XL = XL2
if __name__ == "__main__":
    V10.V9.main()
