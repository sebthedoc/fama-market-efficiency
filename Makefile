# One-command local reproduction entry points for "The Price of Being Right".
# Requires: python3 (with mpmath==1.4.1 from verification/requirements.txt for
# interval checks) and elan/lake for Lean 4 builds (lean/lean-toolchain).
# Always invokes Python with -B to avoid writing __pycache__ directories.

PYTHON ?= python3 -B
LEAN_DIR ?= lean

.PHONY: help verify-fast verify-lean-scan verify-lean verify-certs verify-docs verify-all

help:
	@echo "Available targets:"
	@echo "  make verify-fast       Fast checks: claims registry, G3 exact-rational, G5 band, DR6 (< 5 s)"
	@echo "  make verify-lean-scan  Comment-aware scan for sorry/admit/axiom/native_decide (< 1 s)"
	@echo "  make verify-lean       lean-scan + lake exe cache get + lake build (5 to 15 min cold)"
	@echo "  make verify-certs      Tractable interval certificates (~6 to 10 min; excludes 800-tile Cert 5.25)"
	@echo "  make verify-docs       Check docs/*.html relative links and local-path hygiene (< 1 s)"
	@echo "  make verify-all        Run verify-fast, verify-docs, and verify-lean"

verify-fast:
	$(PYTHON) verification/validate_claims_registry.py
	$(PYTHON) verification/validate_claims_v400.py
	$(PYTHON) $(LEAN_DIR)/check_g3_800_lean.py
	$(PYTHON) verification/verify_g5_loc_band_repaired.py --no-write
	$(PYTHON) verification/generators/ch3_dr6/verify_dr6_iv.py

verify-lean-scan:
	$(PYTHON) verification/scan_lean.py

verify-lean: verify-lean-scan
	cd $(LEAN_DIR) && lake exe cache get && lake build

verify-certs:
	@echo "Running tractable interval certificates (~6 to 10 min total)."
	@echo "Note: Certificate 5.25 full 800-tile regeneration is NOT included here."
	$(PYTHON) verification/verify_g5_loc_band_repaired.py --no-write
	$(PYTHON) verification/generators/ch3_dr6/verify_dr6_iv.py
	$(PYTHON) verification/generators/ch3_ratio_bound/verify_ratio_bound.py
	$(PYTHON) verification/generators/ch3_poisson_separation/verify_poisson_separation.py
	$(PYTHON) verification/generators/ob_bond/cert_ob_0073977.py
	$(PYTHON) verification/generators/v370_hidden_poisson/cert_hidden_poisson.py

verify-docs:
	$(PYTHON) verification/check_docs.py

verify-all: verify-fast verify-docs verify-lean
