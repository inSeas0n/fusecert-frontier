"""Command-line interface for FuseCert v1.0.0."""

from __future__ import annotations

import argparse
import dataclasses
import json
import sys
from typing import Any

import z3

from fusecert import __version__
from fusecert.adt_layout import make_dred_pack_rel_col_layout
from fusecert.channel1_audit import audit_dred_egglog_readonly, audit_mathabstract_readonly
from fusecert.fusion import (
    make_exponential_counterexample_pipeline,
    make_gibbons_oliveira_stage,
    make_triple4_pipeline,
)
from fusecert.ir import (
    BitFieldSpec,
    BitLayoutSpec,
    ExplorationConfig,
    FuseCertError,
    LayoutRewriteChain,
    PipelineSpec,
    RetractFoldSpec,
    StageSpec,
)
from fusecert.native_bridge import native_available, native_info
from fusecert.rw_cert import make_bug4_interface, make_sound_hidden_record_interface
from fusecert.shim import (
    certify_adt_layout,
    certify_exploration_budget,
    certify_layout_chain,
    certify_retractable_fold,
    certify_rw_interface,
    certify_traversal_fusion,
    verify_golden_three_way,
)


def _dump_json(obj: Any) -> None:
    if dataclasses.is_dataclass(obj) and not isinstance(obj, type):
        obj = dataclasses.asdict(obj)
    print(json.dumps(obj, indent=2, sort_keys=False))


def _make_demo_disjoint_pipeline() -> PipelineSpec:
    # 4-state Z2 x Z2 disjoint pipeline
    ns1 = tuple(tuple(s ^ x for x in (0, 1)) for s in range(4))
    ns2 = tuple(tuple(s ^ (x << 1) for x in (0, 1)) for s in range(4))
    os_id = tuple((0, 1) for _ in range(4))
    return PipelineSpec(
        "demo_disjoint_klein4",
        (StageSpec("st1", 4, 2, ns1, os_id), StageSpec("st2", 4, 2, ns2, os_id)),
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="fusecert",
        description="FuseCert v1.0.0 — Proof-Carrying Fusion, Retraction, ADT Layout & RW CLI",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("info", help="Print FuseCert runtime, Z3, and AVX-512 DLL telemetry.")

    p_vg = sub.add_parser(
        "verify-golden", help="Run 3-way Lean <-> Python/Z3 <-> C++20 verification."
    )
    p_vg.add_argument("--golden", default=None, help="Path to golden_vectors.json")
    p_vg.add_argument("--dll", default=None, help="Path to fusecert_avx512 shared library")

    p_c1 = sub.add_parser("audit-channel1", help="Run read-only Channel-1 Go/Rust audit.")
    p_c1.add_argument("--dred-dir", default=None, help="Path to dred-egglog repository")
    p_c1.add_argument("--mathabstract-dir", default=None, help="Path to MathAbstract repository")

    p_f = sub.add_parser("certify-fusion", help="Run FC1 traversal fusion certification demo.")
    p_f.add_argument(
        "--demo",
        choices=("disjoint", "gibbons", "triple4", "exp4"),
        default="disjoint",
    )

    p_r = sub.add_parser("certify-retract", help="Run FC2 retractable fold certification demo.")
    p_r.add_argument(
        "--demo",
        choices=("group", "reltag", "naive_max", "float_sum"),
        default="group",
    )

    p_l = sub.add_parser("certify-layout", help="Run FC3 ADT bit-layout certification demo.")
    p_l.add_argument(
        "--demo",
        choices=("relcol16", "relcol32_bug3", "chain_ok", "chain_trunc"),
        default="relcol16",
    )

    p_w = sub.add_parser("certify-rw", help="Run FC4 RW interface / budget certification demo.")
    p_w.add_argument(
        "--demo",
        choices=("sound", "bug4", "budget_ok", "budget_fixed"),
        default="sound",
    )

    args = parser.parse_args(argv)

    try:
        if args.cmd == "info":
            payload: dict[str, Any] = {
                "version": __version__,
                "z3_version": z3.get_version_string(),
                "native": native_info() if native_available() else {"available": False},
            }
            _dump_json(payload)
            return 0

        if args.cmd == "verify-golden":
            res = verify_golden_three_way(golden_path=args.golden, dll_path=args.dll)
            _dump_json(res)
            return 0

        if args.cmd == "audit-channel1":
            dred_res = audit_dred_egglog_readonly(args.dred_dir)
            ma_res = audit_mathabstract_readonly(args.mathabstract_dir)
            _dump_json({"dred_egglog": dred_res, "mathabstract": ma_res})
            ok = bool(dred_res.get("all_passed", False)) and bool(ma_res.get("all_passed", False))
            return 0 if ok else 2

        if args.cmd == "certify-fusion":
            if args.demo == "disjoint":
                pipe = _make_demo_disjoint_pipeline()
            elif args.demo == "gibbons":
                st = make_gibbons_oliveira_stage()
                pipe = PipelineSpec("gibbons_self", (st, st))
            elif args.demo == "triple4":
                pipe = make_triple4_pipeline()
            else:
                pipe = make_exponential_counterexample_pipeline(4)
            rep = certify_traversal_fusion(pipe, raise_on_fail=False)
            _dump_json(rep)
            return 0 if rep.certified else 2

        if args.cmd == "certify-retract":
            sample = [("add", 10), ("add", -3), ("del", -3)]
            if args.demo == "group":
                spec = RetractFoldSpec(
                    "demo_group",
                    "group_sum_count_sq",
                    ("sum", "count", "sum_sq"),
                    True,
                    False,
                    True,
                )
            elif args.demo == "reltag":
                spec = RetractFoldSpec(
                    "demo_reltag", "reltag_overflow", ("only", "count", "valid"), True, True, False
                )
            elif args.demo == "naive_max":
                spec = RetractFoldSpec("demo_naive_max", "naive_max", ("max",), True, False, False)
            else:
                spec = RetractFoldSpec("demo_float_sum", "float_sum", ("f64",), False, False, True)
            rep = certify_retractable_fold(spec, sample_ops=sample, raise_on_fail=False)
            _dump_json(rep)
            return 0 if rep.certified else 2

        if args.cmd == "certify-layout":
            if args.demo == "relcol16":
                rep = certify_adt_layout(make_dred_pack_rel_col_layout(16), raise_on_fail=False)
            elif args.demo == "relcol32_bug3":
                rep = certify_adt_layout(make_dred_pack_rel_col_layout(32), raise_on_fail=False)
            elif args.demo == "chain_ok":
                l0 = make_dred_pack_rel_col_layout(16)
                l1 = BitLayoutSpec(
                    "permuted_relcol",
                    64,
                    (
                        BitFieldSpec("cid", 24, 32, 32),
                        BitFieldSpec("col", 16, 8, 8),
                        BitFieldSpec("rel", 0, 16, 16),
                    ),
                )
                rep = certify_layout_chain(
                    LayoutRewriteChain("demo_ok", (l0, l1)), raise_on_fail=False
                )
            else:
                l0 = make_dred_pack_rel_col_layout(16)
                l1 = BitLayoutSpec(
                    "truncated_relcol",
                    64,
                    (
                        BitFieldSpec("cid", 0, 32, 32),
                        BitFieldSpec("col", 32, 8, 8),
                        BitFieldSpec("rel", 40, 12, 12),
                    ),
                )
                rep = certify_layout_chain(
                    LayoutRewriteChain("demo_trunc", (l0, l1)), raise_on_fail=False
                )
            _dump_json(rep)
            return 0 if rep.certified else 2

        if args.cmd == "certify-rw":
            if args.demo == "sound":
                rep = certify_rw_interface(
                    make_sound_hidden_record_interface(2, 2), raise_on_fail=False
                )
            elif args.demo == "bug4":
                rep = certify_rw_interface(make_bug4_interface(), raise_on_fail=False)
            elif args.demo == "budget_ok":
                rep = certify_exploration_budget(
                    ExplorationConfig(8, 1, 8.0, 0.1, 2000, "worst_case", "geometric"),
                    raise_on_fail=False,
                )
            else:
                rep = certify_exploration_budget(
                    ExplorationConfig(8, 1, 8.0, 0.1, 2000, "worst_case", "fixed"),
                    raise_on_fail=False,
                )
            _dump_json(rep)
            return 0 if rep.certified else 2

    except FuseCertError as exc:
        _dump_json({"certified": False, "error": type(exc).__name__, "message": str(exc)})
        return 2

    return 0


if __name__ == "__main__":
    sys.exit(main())
