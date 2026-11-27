#!/usr/bin/env python3
"""Statement fidelity for this package: formal-conjectures' Li, Beurling-Nyman and Weil criteria, verbatim.

Runs controls/fc_verbatim_check.py (rh-lab's checker, unchanged) with this package's file layout:
every block between `-- FC-VERBATIM-BEGIN <name>` and `-- FC-VERBATIM-END` in the files below must occur character
for character in formal-conjectures' `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (lines starting
`@[category` dropped on both sides), and each named statement must be declared inside some block.

    python3 -I controls/fc_criteria_fidelity.py              # against the pinned copy in controls/fc_pin/ (sha256 checked)
    python3 -I controls/fc_criteria_fidelity.py --fc PATH    # against a fresh formal-conjectures checkout's file
    python3 -I controls/fc_criteria_fidelity.py --selftest   # planted mutations must each FAIL
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("fc_verbatim_check", os.path.join(HERE, "fc_verbatim_check.py"))
fc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fc)
fc.PKG = os.path.dirname(HERE)
fc.PIN = os.path.join(HERE, "fc_pin", "RiemannHypothesisEquivalents@9097e2f9.lean")
fc.FILES = ["LeanClassics/FCRHDefs.lean", "LeanClassics/FCNyman.lean", "LeanClassics/FCWeil.lean",
            "LeanClassics/FCLi.lean"]
fc.REQUIRED = fc.REQUIRED - {"robin_criterion"}

if __name__ == "__main__":
    fc.main()
