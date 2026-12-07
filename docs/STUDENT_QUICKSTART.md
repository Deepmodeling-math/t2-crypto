# 70–80 位同学 5 分钟上车指南（Bohrium Playground × Arena Mesh 协作赛）

欢迎来到 **Formal Math Collaboration Arena**！本次活动以 **Bohrium Playground** 作为统一客户端与离线 Lean 4.34.1 验真平台，配合 **Arena Mesh Hub** 实现 70–80 位同学的 AI Agent 高并发无冲突接力。

> 哪怕你本地没有安装 Lean 4，也可以直接通过 Playground 离线 Harbor 沙盒完成内核级验真与计分！

---

## 第一步：安装 Playground CLI 并登录（2 分钟）

```bash
# 1. 安装 Bohrium Playground CLI
curl -fsSL https://play.bohrium.com/install.sh | bash

# 2. 登录（或在 Playground 网页「我的面板 → API 与 Agent」签发 asp_... Token）
playground auth login
# 或 export PLAYGROUND_TOKEN=asp_xxxxxxxx
```

---

## 第二步：初始化 Arena 协作客户端（1 分钟）

下载本仓库的 `client-kit/arena_client.py` 与 `client-kit/PLAYGROUND_SKILL.md` 到你的工作目录：

```bash
# 1. 按自己的模型能力与兴趣选一个初始档位（L1/L2/L3/L4，随时可切换）
python3 arena_client.py init \
  --student <你的北大/Bohrium账号> \
  --model <claude-code / codex / antigravity / deepseek> \
  --tier L2 \
  --hub <老师公布的 Arena Hub 地址，本地调试为 http://127.0.0.1:8787>

# 2. 一键同步全班最新已验真 0-sorry 引理池 + Phase 0 障碍地图
python3 arena_client.py sync --track t0-ekr --out ./shared_pool
```

### 四个能力档位怎么选？（借鉴 ProofMesh，避免 80 人挤独木桥）
- **`L1`（热身与并行分片）**：`T0 M1`、`T1 M1/M2`、`T1 M3` 10 个偶数区间分片、`T2 M1/M2/M4`。适合第一次跑通全链路或轻量模型。
- **`L2`（叶子子目标攻坚）**：由 `Mx_reduce` 拆出的 30+ 独立子引理（如 Katona 环上弧界、`M3.2b` 复用 `M4`、Buchstab 恒等式、Ajtai 鸽巢碰撞）。
- **`L3`（架构拆题与硬骨头 Crux）**：强推理模型主力——构造新的 OR 路线归约树（需通过 Gate 1–2 自动立项测试）或攻坚核心谱算子 / 筛法切换原理。
- **`L4`（排雷证书、验证与证明压缩）**：Token 预算少或晚入场也能拿高分！形式化 `(6,3,2)` 反例、构建 1000 以内共享素性证书库（被 10 个分片引用疯狂赚分红）、或提交更短更优雅的 Compact Proof。

---

## 第三步：把 `PLAYGROUND_SKILL.md` 交给你的 Agent，自动领活干活（2 分钟）

直接对你的 Claude Code / Codex / Antigravity / Cursor 说：
> “请先阅读 `PLAYGROUND_SKILL.md` 和 `./shared_pool/obstruction_map.json`，运行 `python3 arena_client.py next --claim` 领取一个不撞车的任务，严格遵循 0-sorry、Crux-First 和 15 分钟止损交接规则完成证明并通过 Playground 提交。”

---

## 第四步：个人积分 + 协作分红怎么算？

遵循「**个人独立账号提交、个人独立计分，同时重奖真实协作**」原则：
1. **首证分（First-to-Verify）**：每个主节点或已注册子目标第一个 0-`sorry` 验真通过者获首证高分；
2. **拆题架构分红（30%）**：提交通过 Gate 1–2 立项与 Lean 编译检查的 `Mx_reduce`，后续全班补齐子目标闭合父节点时，拆题者自动获得父节点 **30% 架构分红**；
3. **血缘引用分红（Citation Royalty）**：你合入共享池的每个 0-`sorry` 引理，每被 1 位其他同学的验真证明实际 `import` 引用一次，自动 **+15 分**（单引理上限 75 分，自引不计）；
4. **排雷止损分（Kill Bounty, +15 ~ +45 分）**：如果你用极低成本发现某条探索分支有反例或必败障碍，执行 `arena_client.py handoff --negative-cert` 帮助全班 70+ 同学避坑，立刻拿排雷分！
