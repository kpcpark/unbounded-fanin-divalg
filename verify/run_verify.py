"""Zero-dependency CLI runner for `unbounded_fanin_verify.py`."""
from __future__ import annotations

import json
from pathlib import Path
import sys

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import unbounded_fanin_verify as uv  # noqa: E402


def main() -> int:
    res = uv.run_all_verifications()
    summary = {
        "all_passed": res["all_passed"],
        "optimal_r_plus_3c_passed": res["optimal_r_plus_3c"]["passed"],
        "exact_vs_approx_passed": res["exact_vs_approx"]["passed"],
        "topological_elimination_passed": res["topological_elimination"]["passed"],
        "orbit_classification_6_passed": res["orbit_classification_6"]["passed"],
    }
    print(json.dumps(summary, indent=2, default=str))
    return 0 if res["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
