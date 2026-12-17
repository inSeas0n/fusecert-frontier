"""Sequential Lean 4.37.0 proof hygiene, negative controls, Z3 suite & artifact integrity tests."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"


def _find_lake() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / ("lake.exe" if sys.platform == "win32" else "lake")
    return str(elan_lake) if elan_lake.is_file() else None


def _clean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_z3_symbolic_verification_script() -> None:
    script = REPO_ROOT / "proofs" / "symbolic" / "verify_fusecert_z3.py"
    proc = subprocess.run(
        [sys.executable, str(script)],
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert proc.returncode == 0, f"Z3 script failed:\n{proc.stdout}\n{proc.stderr}"
    payload = json.loads(proc.stdout)
    assert payload["all_passed"] is True
    assert payload["passed_checks"] == payload["total_checks"] == 11


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


def test_lean_source_hygiene_zero_banned_tactics() -> None:
    banned_tokens = (
        "sorry",
        "admit",
        "native_decide",
        "Lean.ofReduceBool",
        "bv_decide",
        "import Mathlib",
    )
    lean_files = list((LEAN_DIR / "FuseCert").glob("*.lean")) + [
        LEAN_DIR / "FuseCert.lean",
        LEAN_DIR / "Challenge.lean",
    ]
    assert len(lean_files) == 8
    for lf in lean_files:
        code = _strip_lean_comments(lf.read_text(encoding="utf-8"))
        for tok in banned_tokens:
            assert tok not in code, f"Banned token {tok!r} found in {lf.name}"
        assert not re.search(r"\bgrind\b", code), f"Banned tactic 'grind' found in {lf.name}"


def test_lean_verify_axioms_and_10_negative_controls_sequential() -> None:
    lake = _find_lake()
    if lake is None:
        pytest.skip("lake / elan not available on PATH")

    env = _clean_env()
    # 1. VerifyAxioms.lean sequentially (must not overlap with lake build)
    ax_proc = subprocess.run(
        [
            lake,
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert ax_proc.returncode == 0, f"VerifyAxioms failed:\n{ax_proc.stdout}\n{ax_proc.stderr}"

    # 2. All 10/10 failing negative controls must fail genuinely on Lean elaboration
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10
    for nf in neg_files:
        proc = subprocess.run(
            [lake, "env", "lean", str(nf)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        assert proc.returncode != 0, f"Negative control {nf.name} unexpectedly passed!"
        combined = proc.stdout + proc.stderr
        assert "unknown module" not in combined.lower(), f"Import failure in {nf.name}: {combined}"


def test_phase1_report_present_and_all_passed() -> None:
    report_path = REPO_ROOT / "artifacts" / "phase1_report.json"
    assert report_path.is_file()
    data = json.loads(report_path.read_text(encoding="utf-8"))
    assert data["all_cohorts_passed"] is True
    assert data["cohort_a"]["all_passed"] is True
    assert data["cohort_b"]["all_passed"] is True
    assert data["cohort_c"]["all_passed"] is True
    assert data["cohort_c"]["attacks_blocked"] == 12
    assert data["platform"]["gpu_bytes_allocated"] == 0
