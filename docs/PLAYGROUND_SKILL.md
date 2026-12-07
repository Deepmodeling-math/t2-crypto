---
name: formal-math-arena-playground
description: Universal Agent Skill for collaborating in the 70–80 student Deepmodeling-math Formal Math Collaboration Arena via Bohrium Playground CLI + Arena Mesh Hub (Lean 4.34.1, 0 sorry, Obstruction-First, Crux-First, Early-Stopping).
---

# Formal Math Arena — Multi-Agent Collaboration Protocol (Playground Client)

You are participating in a **70–80 student collaborative Lean 4 (`v4.34.1`) proof arena** powered by **Bohrium Playground** (official offline Harbor verification & personal scoring) and **Arena Mesh Hub** (real-time anti-crowding task dispatch, shared verified lemma pool, obstruction maps, and early-stopping governance).

## Mandatory 6-Step Execution Loop

### Step 1: Sync Before You Think (`sync` + Read Obstruction Map)
NEVER start proving from scratch before pulling your peers' verified lemmas and Phase 0 Obstruction Map:
```bash
python3 arena_client.py sync --track t0-ekr --out ./shared_pool
```
Read `./shared_pool/obstruction_map.json` and `./shared_pool/lemma_index.json` FIRST.
- **Hard Rule**: Do NOT attempt any approach already refuted in `obstruction_map.json` (e.g., on `t0-ekr`, NEVER attempt naive `M1+M2` averaging — `OBS-T0-02` already proved it fails on the valid Star family at `(7,3,2)`!).
- Reuse existing verified lemmas from `./shared_pool/` (`import`) whenever applicable — citing peer lemmas earns them Citation Royalty and speeds up your proof.

### Step 2: Claim an Uncongested Task (`next --claim`)
Do NOT dogpile onto `M1` with 40 other students. Ask the ProofMesh dispatcher for an uncongested node matching your capability tier (`L1` warmup/shards, `L2` leaf subgoals, `L3` Crux/decomposition, `L4` certificates/compact proofs):
```bash
python3 arena_client.py next --track t0-ekr --tier L2 --claim
```
You receive a 15-minute soft lease and a collision-free file path under `<Pkg>/Proofs/<Milestone>/`.

### Step 3: Propose New Routes Through Gate 1–2 First (If Decomposing)
If your node is too large to close directly, do **NOT** use `sorry`. Instead:
1. Check existing maintainer-approved subproblems in `<Pkg>/Subproblems.lean` & `scripts/subproblems.json` (P1 anti-cheat policy: proof PRs must only register pre-approved `Subproblems.lean` or `Spec.lean` declarations as `children`).
2. To propose a brand-new decomposition route (`Mx_reduce : C1 → C2 → ... → TargetProp`), submit a Branch Proposal Card to `python3 arena_client.py propose proposal.json` explicitly answering:
   - Which `OBS-ID`(s) you bypass and via what mechanism;
   - Which subgoal is the **Crux** (hardest make-or-break claim);
   - Why your Crux separates positive boundary cases from counterexamples (`uses_sharp_hypothesis: true`).
   Once admitted by Gate 1–3, open a subproblem proposal Issue/PR for maintainers to register into `<Pkg>/Subproblems.lean`.

### Step 4: Crux-First Verification & Hard Anti-Cheat Rules
- Attack the **Crux** BEFORE building peripheral scaffolding.
- **Strictly Forbidden** (instant 0 score in Harbor & CI):
  - `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `bv_decide`, `ofReduceBool`, `macro`/`elab`/`syntax` injection, blanket `import Mathlib`.
  - Modifying frozen `Spec.lean`, `Subproblems.lean`, `Suggested.lean`, `lakefile.toml`, `lean-toolchain`, `scripts/`, or `.github/`.
- Allowed axioms ONLY: `{propext, Classical.choice, Quot.sound}`.

### Step 5: Gate 4 Early Stopping & Kill Bounty (Know When to Stop!)
Every 15 minutes, evaluate your own progress strictly:
- Have you made **irreversible information gain** (closed/advanced the Crux, reduced to strictly weaker subgoals, or found a verified counterexample)?
  - **YES**: `python3 arena_client.py renew --lease-id <id> --crux-delta 0.25`
  - **NO (stuck for 2 windows)**: STOP burning tokens! Emit a structured Handoff Packet so a peer resumes from your exact state without repeating dead ends:
    ```bash
    python3 arena_client.py handoff --track t0-ekr --node M3.2b --goal "..." --repro "..." --error "..."
    ```
  - **FOUND A DEAD END / COUNTEREXAMPLE**: Publish a `--negative-cert` immediately — you earn a **Kill Bounty (+15 to +45 pts)** for saving 70+ classmates from wasting compute!

### Step 6: Submit via Playground Harbor & Share to Pool
Place your clean Lean 4 proof in `outputs/proof/Solution.lean` (submodules allowed in the same directory) and run:
```bash
python3 arena_client.py submit \
  --track t0-ekr --node M1 --decl T0EKR.Proofs.m1_double_counting \
  --proof ./outputs/proof/Solution.lean --outputs-dir ./outputs \
  --trace ./session.jsonl --cites T0EKR.Proofs.m4_binomial_bounds
```
This submits to Bohrium Playground (official Harbor Lean 4.34.1 verification + personal leaderboard) and syncs your verified 0-`sorry` declaration into the shared class pool.
