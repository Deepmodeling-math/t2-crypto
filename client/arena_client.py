#!/usr/bin/env python3
"""
Formal Math Collaboration Arena — Single-File Zero-Dependency Student & Agent Client.

Bridges Bohrium Playground CLI (`playground`) with the Arena Mesh Hub so 70-80 students
running heterogeneous AI agents (Claude Code, Codex, Antigravity, Cursor, OpenCode, Custom)
collaborate without file conflicts, dead-end repetition, or active-event isolation.

Commands:
  init            Save student/agent identity & Hub URL in .arena_client.json
  sync            Download & unpack latest Shared Verified Lemma Pool + Obstruction Map
  next            Request an uncongested, Crux/Novelty-prioritized task (--claim to lock 15m lease)
  search-lemmas   Search verified 0-sorry upstream declarations to import & cite
  propose         Submit a structured OR-route proposal through Gate 1-3 Admission Gate
  renew           Renew active lease under Gate 4 VoI early-stopping discipline
  handoff         Publish a Handoff / Obstacle / Negative Certificate (earns Kill Bounty)
  submit          Verify & submit via `playground submit`, then sync verified lemma to Hub
"""

from __future__ import annotations

import argparse
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

CONFIG_FILE = Path(".arena_client.json")

CHALLENGE_IDS = {
    "t0-ekr": "formal-math-collaboration-arena-t0-calibration-hua-25cb2bc0",
    "t1-goldbach": "formal-math-collaboration-arena-t1-goldbach",
    "t2-crypto": "formal-math-collaboration-arena-t2-crypto",
}


def load_cfg() -> dict[str, Any]:
    if CONFIG_FILE.is_file():
        return json.loads(CONFIG_FILE.read_text(encoding="utf-8"))
    return {
        "hub_url": os.environ.get("ARENA_HUB_URL", "http://127.0.0.1:8787"),
        "student": os.environ.get("USER", "student"),
        "agent": f"{os.environ.get('USER', 'student')}-agent",
        "model": "unknown",
        "tier": "L2",
    }


def _open_url(req: urllib.request.Request, timeout: int = 12):
    parsed = urllib.parse.urlparse(req.full_url)
    if parsed.hostname in {"127.0.0.1", "localhost", "::1"}:
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        return opener.open(req, timeout=timeout)
    return urllib.request.urlopen(req, timeout=timeout)


def _http_json(url: str, method: str = "GET", body: dict | None = None, timeout: int = 12) -> dict:
    data = json.dumps(body, ensure_ascii=False).encode("utf-8") if body is not None else None
    headers = {"Accept": "application/json", "User-Agent": "Arena-Client/2.0"}
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with _open_url(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        raw = err.read().decode("utf-8", errors="replace")
        try:
            return json.loads(raw)
        except Exception:
            return {"ok": False, "http_status": err.code, "error": raw}


def cmd_init(args: argparse.Namespace) -> int:
    cfg = {
        "hub_url": args.hub.rstrip("/"),
        "student": args.student,
        "agent": args.agent or f"{args.student}-{args.tier.lower()}",
        "model": args.model,
        "tier": args.tier,
        "role": args.role,
    }
    CONFIG_FILE.write_text(json.dumps(cfg, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"[OK] Saved client configuration to {CONFIG_FILE.resolve()}")
    print(json.dumps(cfg, ensure_ascii=False, indent=2))
    return 0


def cmd_sync(args: argparse.Namespace) -> int:
    cfg = load_cfg()
    hub = (args.hub or cfg["hub_url"]).rstrip("/")
    out_dir = Path(args.out).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    url = f"{hub}/api/hub/shared-bundle.tar.gz?track={urllib.parse.quote(args.track)}"
    req = urllib.request.Request(url, headers={"User-Agent": "Arena-Client/2.0"})
    with _open_url(req, timeout=15) as resp:
        raw = resp.read()
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for member in tar.getmembers():
            target = (out_dir / member.name).resolve()
            if not str(target).startswith(str(out_dir)) or member.issym() or member.islnk():
                raise ValueError(f"Unsafe tar member path: {member.name}")
        tar.extractall(path=out_dir)
    idx = json.loads((out_dir / "lemma_index.json").read_text(encoding="utf-8"))
    print(f"[OK] Synced Shared Verified Pool for `{args.track}` -> {out_dir}")
    print(f"     Verified lemmas available: {idx.get('lemma_count', 0)}")
    if (out_dir / "obstruction_map.json").is_file():
        om = json.loads((out_dir / "obstruction_map.json").read_text(encoding="utf-8"))
        print(f"     Obstructions loaded ({len(om.get('obstructions', []))}): {[o['obs_id'] for o in om.get('obstructions', [])]}")
    return 0


def cmd_next(args: argparse.Namespace) -> int:
    cfg = load_cfg()
    hub = (args.hub or cfg["hub_url"]).rstrip("/")
    params = {
        "agent": args.agent or cfg["agent"],
        "tier": args.tier or cfg.get("tier", "L2"),
        "model": cfg.get("model", ""),
        "auto_claim": "1" if args.claim else "0",
    }
    if args.track:
        params["track"] = args.track
    url = f"{hub}/api/hub/next-task?{urllib.parse.urlencode(params)}"
    res = _http_json(url)
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0 if res.get("ok") else 1


def cmd_search_lemmas(args: argparse.Namespace) -> int:
    cfg = load_cfg()
    hub = (args.hub or cfg["hub_url"]).rstrip("/")
    params = {}
    if args.track:
        params["track"] = args.track
    if args.query:
        params["q"] = args.query
    url = f"{hub}/api/hub/lemmas?{urllib.parse.urlencode(params)}"
    res = _http_json(url)
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0


def cmd_propose(args: argparse.Namespace) -> int:
    cfg = load_cfg()
    hub = (args.hub or cfg["hub_url"]).rstrip("/")
    proposal = json.loads(Path(args.proposal_json).read_text(encoding="utf-8"))
    proposal.setdefault("proposer", cfg["agent"])
    res = _http_json(f"{hub}/api/hub/propose-route", method="POST", body=proposal)
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0 if res.get("ok") else 1


def cmd_renew(args: argparse.Namespace) -> int:
    cfg = load_cfg()
    hub = (args.hub or cfg["hub_url"]).rstrip("/")
    res = _http_json(
        f"{hub}/api/hub/renew",
        method="POST",
        body={
            "lease_id": args.lease_id,
            "crux_progress_delta": args.crux_delta,
            "weaker_reduction_submitted": args.weaker_reduction,
            "negative_certificate_submitted": args.negative_cert,
            "tokens_spent_k": args.tokens_k,
        },
    )
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0 if res.get("ok") else 1


def cmd_handoff(args: argparse.Namespace) -> int:
    cfg = load_cfg()
    hub = (args.hub or cfg["hub_url"]).rstrip("/")
    ptype = "NEGATIVE_CERTIFICATE" if args.negative_cert else args.packet_type
    res = _http_json(
        f"{hub}/api/hub/handoff",
        method="POST",
        body={
            "track_id": args.track,
            "node_id": args.node,
            "route_id": args.route_id,
            "packet_type": ptype,
            "from_agent": args.agent or cfg["agent"],
            "to_role": args.to_role,
            "base_commit": args.base_commit,
            "branch": args.branch,
            "remaining_goal": args.goal,
            "repro_command": args.repro,
            "tokens_spent_k": args.tokens_k,
            "minimal_blocker": {"category": args.category, "lean_error": args.error or ""},
        },
    )
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0 if res.get("ok") else 1


def cmd_submit(args: argparse.Namespace) -> int:
    cfg = load_cfg()
    hub = (args.hub or cfg["hub_url"]).rstrip("/")
    proof_file = Path(args.proof).resolve()
    if not proof_file.is_file():
        print(f"[ERROR] Proof file not found: {proof_file}", file=sys.stderr)
        return 1
    lean_code = proof_file.read_text(encoding="utf-8")

    # Quick local static anti-cheat sanity check before uploading
    for banned in ("sorry", "admit", "native_decide", "bv_decide", "axiom "):
        if banned in lean_code:
            print(f"[REJECT] Forbidden token `{banned.strip()}` detected in {proof_file.name}", file=sys.stderr)
            return 1

    pg_bin = shutil.which("playground")
    cid = args.challenge_id or CHALLENGE_IDS.get(args.track, "")
    if not args.skip_playground:
        if not pg_bin:
            print("[WARN] `playground` CLI not found on PATH; pass --skip-playground to sync directly to local Hub.")
            return 1
        cmd = [pg_bin, "submit", "--challenge-id", cid, "--outputs", str(args.outputs_dir)]
        if args.trace:
            cmd.extend(["--trace", str(args.trace)])
        print(f"[INFO] Executing official Bohrium Playground submission: {' '.join(cmd)}")
        proc = subprocess.run(cmd)
        if proc.returncode != 0:
            return proc.returncode

    # Register verified lemma in Arena Mesh Hub Shared Pool for instant reuse by peers
    citations = [c.strip() for c in (args.cites or "").split(",") if c.strip()]
    res = _http_json(
        f"{hub}/api/hub/lemmas",
        method="POST",
        body={
            "track_id": args.track,
            "node_id": args.node,
            "decl": args.decl,
            "author": args.agent or cfg["agent"],
            "student": cfg.get("student", ""),
            "model": cfg.get("model", ""),
            "module": args.module or proof_file.stem,
            "type_sig": args.type_sig or "",
            "lean_code": lean_code,
            "citations": citations,
            "token_count": len(lean_code.split()),
            "is_compact_improvement": args.compact,
            "origin": "playground-synced",
        },
    )
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0 if res.get("ok") else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Formal Math Arena v2 Playground Client")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_init = sub.add_parser("init", help="Configure student/agent identity")
    p_init.add_argument("--student", required=True)
    p_init.add_argument("--agent", default=None)
    p_init.add_argument("--model", default="claude-code")
    p_init.add_argument("--tier", default="L2", choices=["L1", "L2", "L3", "L4"])
    p_init.add_argument("--role", default="formalizer")
    p_init.add_argument("--hub", default="http://127.0.0.1:8787")
    p_init.set_defaults(func=cmd_init)

    p_sync = sub.add_parser("sync", help="Sync Shared Verified Lemma Pool + Obstruction Map")
    p_sync.add_argument("--track", required=True)
    p_sync.add_argument("--out", default="./shared_pool")
    p_sync.add_argument("--hub", default=None)
    p_sync.set_defaults(func=cmd_sync)

    p_next = sub.add_parser("next", help="Get ProofMesh recommended uncongested task")
    p_next.add_argument("--track", default=None)
    p_next.add_argument("--tier", default=None, choices=["L1", "L2", "L3", "L4"])
    p_next.add_argument("--agent", default=None)
    p_next.add_argument("--claim", action="store_true", help="Automatically lock a 15-min soft lease")
    p_next.add_argument("--hub", default=None)
    p_next.set_defaults(func=cmd_next)

    p_search = sub.add_parser("search-lemmas", help="Search Shared Verified Lemma Pool")
    p_search.add_argument("--track", default=None)
    p_search.add_argument("--query", "-q", default="")
    p_search.add_argument("--hub", default=None)
    p_search.set_defaults(func=cmd_search_lemmas)

    p_prop = sub.add_parser("propose", help="Submit new OR-route proposal to Admission Gate")
    p_prop.add_argument("proposal_json")
    p_prop.add_argument("--hub", default=None)
    p_prop.set_defaults(func=cmd_propose)

    p_ren = sub.add_parser("renew", help="Renew soft lease under Gate 4 VoI rule")
    p_ren.add_argument("--lease-id", required=True)
    p_ren.add_argument("--crux-delta", type=float, default=0.0)
    p_ren.add_argument("--weaker-reduction", action="store_true")
    p_ren.add_argument("--negative-cert", action="store_true")
    p_ren.add_argument("--tokens-k", type=float, default=40.0)
    p_ren.add_argument("--hub", default=None)
    p_ren.set_defaults(func=cmd_renew)

    p_ho = sub.add_parser("handoff", help="Publish Handoff / Obstacle / Negative Certificate")
    p_ho.add_argument("--track", required=True)
    p_ho.add_argument("--node", required=True)
    p_ho.add_argument("--route-id", default=None)
    p_ho.add_argument("--packet-type", default="HANDOFF", choices=["HANDOFF", "OBSTACLE", "COUNTEREXAMPLE", "NEGATIVE_CERTIFICATE"])
    p_ho.add_argument("--negative-cert", action="store_true")
    p_ho.add_argument("--agent", default=None)
    p_ho.add_argument("--to-role", default="formalizer")
    p_ho.add_argument("--base-commit", default="HEAD")
    p_ho.add_argument("--branch", default="local")
    p_ho.add_argument("--goal", required=True)
    p_ho.add_argument("--repro", required=True)
    p_ho.add_argument("--category", default="spectral_bound")
    p_ho.add_argument("--error", default="")
    p_ho.add_argument("--tokens-k", type=float, default=60.0)
    p_ho.add_argument("--hub", default=None)
    p_ho.set_defaults(func=cmd_handoff)

    p_sub = sub.add_parser("submit", help="Submit via Playground CLI and sync verified lemma to Hub")
    p_sub.add_argument("--track", required=True)
    p_sub.add_argument("--node", required=True)
    p_sub.add_argument("--decl", required=True)
    p_sub.add_argument("--proof", required=True)
    p_sub.add_argument("--outputs-dir", default="./outputs")
    p_sub.add_argument("--trace", default=None)
    p_sub.add_argument("--challenge-id", default=None)
    p_sub.add_argument("--module", default=None)
    p_sub.add_argument("--type-sig", default="")
    p_sub.add_argument("--cites", default="", help="Comma-separated upstream FQNs cited in this proof")
    p_sub.add_argument("--compact", action="store_true")
    p_sub.add_argument("--skip-playground", action="store_true")
    p_sub.add_argument("--agent", default=None)
    p_sub.add_argument("--hub", default=None)
    p_sub.set_defaults(func=cmd_submit)

    args = ap.parse_args()
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
