# 实验环境与工作流

**Summary (English).** How the experiments under [`../experiments/`](../experiments/README.md) are run: a 12-core, 16 GB laptop used for editing and orchestration and a shared 64-core, 503 GB build server that does all compiling since 2026-11-30 (section 8: how the work was moved, one shared package set per toolchain and Mathlib revision), toolchains and sources fetched as verified archives, builds without network access on a pinned block of cores, a four-part gate (frozen statement files, statement fingerprint against the challenge module, axioms, full build), and the scripts that implement each stage. It also records what went wrong while setting up, since most of the setup time went there. The text is in Chinese.

## 1. 判断

1. **环境搭建的时间主要花在“把东西弄到机器上”。** 构建服务器直连只够得到 GitHub 的网页、API 与 Mathlib 的缓存；发布资产连不上，源码包只有约 20 KB/s，从笔记本上传约 9 KB/s。能用的路是镜像与中转站，前提是每个文件都能对上官方的校验值。
2. **“不可信的下载”可以变成可信的，只要校验值来自官方渠道。** 工具链用 GitHub API 给出的发布包 SHA-256；源码用该提交的 git tree 哈希。对不上就不用：有一个二进制（缓存工具要的静态 curl）没有官方校验值，我们放弃它，改为从源码构建那一版 Mathlib。
3. **多文件工程的构建时间由模块个数决定。** 每个模块有几秒到几十秒的固定导入开销；16 GB 的机器上 12 个进程并行会用到 4–7 GB 交换区。单文件的大证明没有这项开销。
4. **闸门必须便宜到每次改动都能跑。** 小对象一分钟内；大对象分两级：改动只重建受影响的部分，阶段末跑全库。

## 2. 机器

| | 笔记本 | 构建服务器 |
|---|---|---|
| 处理器 | Apple arm64，12 核 | 2 × AMD EPYC 7502，64 核 128 线程 |
| 内存 | 16 GB | 503 GB |
| 用途 | 编辑、分析、编排。2026-11-30 起不在上面编译（此前小对象的构建与闸门在这里跑；见第 8 节） | 全部构建、闸门、依赖图、批量试探，以及改写运行的每一次编译 |
| 约束 | 12 个 Lean 进程并行时空闲内存降到 23–32% | 共用机器：先看负载，固定一个 NUMA 节点的 32 个物理核，`nice -n 10`，不用管理员权限，只写自己的目录 |
| 隔离 | `sandbox-exec -p '(version 1)(allow default)(deny network*)'` | `unshare -r -n`（无网络的用户命名空间） |

服务器上所有东西放在一个工作目录下：`toolchains/`、`dl/`、`src/`（源码包）、`packages/<工具链>-mathlib-<提交前十位>/`（依赖包与它们的构建产物，每个组合只有一份）、`repos/`（工作副本的裸仓库）、`work/<项目>/`、`mathlib-cache/`、`logs/`、`results/`、`records/`、`tools/`。

## 3. 取工具链、源码与 Mathlib

脚本在 [`../scripts/refold/server/`](../scripts/refold/server/)。

| 步骤 | 脚本 | 做法 | 校验 |
|---|---|---|---|
| Lean 工具链 | `fetch_toolchain.sh` | 从镜像或中转站取官方的 `lean-<版本>-linux.tar.zst`，解到工作目录；不经 elan，按路径调用 `bin/lake` | 与 `api.github.com/repos/leanprover/lean4/releases/tags/v<版本>` 给出的该资产的 SHA-256 相等才解包 |
| 项目与依赖的源码 | `setup_project.py` | 取项目在指定提交的源码包（项目已在工作目录里时仓库参数写 `-`，只铺依赖）；读它的 `lake-manifest.json`，把每个 git 依赖在 manifest 提交处的源码包解到 `.lake/packages/<名字>`，提交成本地快照，manifest 的 `rev` 改指快照；Lake 此后不联网 | 每棵解出的树的 git tree 哈希与 GitHub API 报告的该提交的 tree 相等；不等时逐文件比对，只接受“源码包里没有子模块指针”这一种差异 |
| Mathlib 的 olean | `cache_get.sh` | 用 Mathlib 自己的缓存工具 | 工具按文件内容算哈希再取对应的包 |
| 依赖包共用 | `share_packages.sh` | 把一个工程的 `.lake/packages` 挪到 `packages/<工具链>-mathlib-<提交前十位>/packages`，原处留符号链接；同一组合的其他工作副本都链到它 | 挪完后在无网络下运行 `lake build --no-build Mathlib`，必须报告“已是最新” |

三处实际遇到的问题：

1. **缓存工具拒绝运行。** 它比较工程 manifest 与 Mathlib manifest 里共同依赖的提交号，不一致就退出；快照的提交号必然不同（内容相同）。做法：先在快照 manifest 下构建工具并用 `lake env printenv` 取环境，再把上游 manifest 换回去、直接运行工具的二进制，结束后换回快照 manifest。
2. **较新的缓存工具要求 curl ≥ 7.84。** 服务器是 7.81，工具会去 GitHub 发布资产下载一个静态 curl；这个资产没有官方校验值，我们没有用。那一版 Mathlib 改为在服务器上从源码构建（见第 5 节的用时）。
3. **源码包与提交的 tree 可以不同。** 一个依赖的某个提交里有子模块指针（gitlink），源码包不含它；逐文件比对后其余 258 个文件一致。

本次共取 3 个工具链、35 个源码包，全部通过校验。

## 4. 构建与度量

| 做什么 | 脚本 | 输出 |
|---|---|---|
| 整库构建（绑核、降优先级、无网络、计时、内存采样） | `server/build_project.sh`、`server/memsample.py` | 墙钟、CPU、每个模块的秒数、同时的 Lean 进程数、内存、构建目录大小 |
| 整库声明依赖图（从环境读，辅助常量归到所属声明） | `lean/ProjectGraph.lean`、`server/project_graph.sh`、`graph_summary.py` | 每个用户声明一行（种类、模块、行范围、用到的声明）；从标题定理出发的可达性；被 0 / 1 / 2+ 处使用的定理数 |
| 特大工程的标题定理闭包（不建环境，逐模块读 `.olean`） | `lean/ClosureFromOleans.lean` | 每个库的定理数、可达数、只用一次的数。两万多个模块系统的模块一次导入要六万多个内存映射，超过内核默认上限（65,530），所以不能用上一行的办法 |
| 单个对象的闸门 | `gate.py`、`lean/GateTools.lean` | G1–G4 的结论与构建用时 |
| 单个对象的度量 | `metrics.py`（源码口径同 `../scripts/profile_lean_trees.py`） | 行、代码行、gzip 字节、定理与定义个数、单次使用的定理数、证明长度分布、策略密度 |
| 候选筛选（不构建） | `candidate_graph.py`、`reference_counts.py` | 导入图的闭包、层数、最长链；按短名估计的引用次数 |

## 5. 闸门

每个阶段的产物都要同时满足四条；小对象每次都跑，大对象阶段内只重建受影响的部分、阶段末跑全库。

| 编号 | 检查 | 做法 |
|---|---|---|
| G1 | 陈述文件与闸门代码未动 | SHA-256 与首次记录一致 |
| G2 | 最终陈述不变 | 对每条标题定理，取它的类型以及类型里出现的全部项目内常量（递归到它们的类型与定义体）的结构哈希；在 Challenge 模块与 Solution 模块里各算一次，逐行相同 |
| G3 | 没有新公理 | 每条标题定理的公理集合 ⊆ {`propext`, `Classical.choice`, `Quot.sound`}；这同时排除 `sorry` 与 `native_decide` |
| G4 | 完整构建 | 删掉对象自己的构建产物后重建，无网络，零错误 |

G2 是 `lake comparator` 在“陈述相等”这一项上的替代，不做独立内核重放。反向测试：把一条标题定理陈述里的 `(k : ℝ)` 改成 `(k : ℝ) + 0` 并证掉，构建与公理都正常，G2 报不一致。

## 6. 阶段与脚本

| 阶段 | 脚本 | 说明 |
|---|---|---|
| 1 机械清理 | `metrics.py` 的依赖图、`lean/GateAnalysis.lean`（类型相同的定理、别名）、Batteries 的 `#lint only unusedArguments` | 闭包外的声明、重复陈述、别名、没用到的参数、linter 提示 |
| 2 展开 | `level_uses.py`（`lean/LevelUses.lean`）、`unroll.py` | 把只被一条定理使用的定理改写成使用者证明开头的 `have`；使用者在两组以上宇宙层级上用到的引理不内联（`--levels`）；每条内联引理的证明先清掉外层上下文（`--clear-context`）；吸收了引理的声明拿各部分心跳上限之和；构建失败时按错误位置撤回对应的内联，超时则把上限翻倍（至多 `--max-factor` 倍，再不行把最重的内联子树挪出去）；可选地把被撤回的逐个重试，或用 `--seed` 从上一次的报告接着跑 |
| 3 化简（自动部分） | `lean/Golf.lean`、`golf_blocks.py` | 给每个证明块加探针，一次编译得出哪些块能被一行自动化替换；替换后重建，失败的撤回 |
| 3–5 化简、再分块、压短（要读数学的部分） | 改写代理，提示词在 `prompts/` | 每个子阶段过一次闸门并提交；代理写日志，按操作类型计数 |

展开脚本处理的情况（每一条都来自一次构建失败）：`Type*` 在证明内的 `have` 里会给外层定理凭空加宇宙参数，改写成 `Type _`；节变量按签名里出现的名字复制成绑定，`omit … in` 排除的实例不复制；使用者在别的命名空间或 `open` 范围时用 `(open … in have …)` 包住；限定名引用改成局部名；源码里提到但证明项没有用到的引用（依赖图里看不到）在构建报“未知标识符”时撤回；心跳上限按整个声明计：起初的做法是超时后逐级加倍，在 3.4 万行的文件上一半的构建轮次都花在这上面，而且最大的声明吸收了约 310 条引理，需要的预算（各部分之和，6,200 万）远高于当时的硬上限；现在一开始就写上各部分之和。

有一种失败不报错，只表现为超时，而且加多少上限都没用：顶层引理是宇宙多态的，使用者可以在两组不同的层级上用它；内联成局部 `have` 后只有一组层级（`Type _` 是一个待定的层级，由第一次使用定下），第二次使用不报错，而是把使用者自己的两个层级并成一个。这个约束沿着内联链往外传，到某个把两种类型放在不同宇宙参数里的声明才冲突，表现为一个失败得极慢的合一（给 100 万心跳，100 秒都没走到上限）。所以要在选候选时就排除：`level_uses.py` 从已构建的环境里读出每个声明在几组层级上用了别的声明，`unroll.py --levels` 据此跳过。定位这类问题的办法见 [`../experiments/medium-nonsofic/README.md`](../experiments/medium-nonsofic/README.md)：把大文件在出问题的声明之前截断、编成一个模块，再把那个声明单独放进导入它的小文件里试，一次十几秒。

`--clear-context`：内联后的证明是在使用者的局部上下文里跑的，上下文里有使用者的全部假设和先前内联进来的引理，而 `aesop`、`simp_all`、`omega`、`linarith`、`positivity`、`assumption` 这类策略会读整个上下文。加上这个选项后，每条内联引理的证明以 `clear * - <它自己的具名绑定>` 开头（实例由 `clear * -` 自己保留；项证明为此改写成 `by clear …; exact 项`），证明就在它原来的上下文里跑。代价是每条内联多一到两行。

### 按块改写的流程

| 步骤 | 脚本 | 说明 |
|---|---|---|
| 找块 | `dominators.py` | 声明图上的支配树；`--show 名字 --block 文件` 写出块文件（契约定理、只为它存在的声明、各文件里的行范围）；`--free-dead-users` 把用到块内声明的不可达声明也划进块 |
| 验收 | `block_gate.py` | 对象的普通闸门 + 契约定理的陈述指纹与改写前相同 + 每处改动都在块的行范围内（空行与注释行除外） |
| 提示词 | `prompts/rewrite-block.md` | 只固定契约，块内全部放开；要求先弄清这一块证的是什么、有没有更直接的路；日志里要写明压不动的原因 |
| 大对象上的往返 | `slice/slice.sh`、`slice/slice_server.sh` | 每个块在服务器上一份工作副本（源码与工程自己的构建产物复制一份，依赖的构建产物共用）；代理在本地编辑块的文件，推送、增量构建、草稿文件检查与块闸门都经一个命令在服务器上跑；一次往返约半分钟 |

同时最多两个改写运行。每个块的结果由我们在主副本（或服务器副本）上重跑块闸门后才记入。

## 7. 整库构建的实测（构建服务器，32 个物理核，上游代码未改，原生工具链）

| 项目 | 模块 | 墙钟 | CPU（用户 + 系统） | 最慢的模块 | 同时的 Lean 进程 | 系统内存增量 | 构建目录 |
|---|---|---|---|---|---|---|---|
| `openai/ten-proofs` @ `94bc0feb`（十个单文件证明，Lean v4.32.0） | 10 | 19.8 分钟 | 4.0 + 0.05 核·时 | 955 秒 | 9 | 约 25 GB（单进程最大 15.6 GB） | 0.7 GB |
| `openai/NavierStokesAndEuler` @ `f9e8bc5b`（Lean v4.34.0-rc2） | 2,657 | 17.9 分钟 | 5.8 + 0.9 核·时 | 157 秒 | 32 | 约 12 GB | 8.7 GB |
| Mathlib `56a00585`（Lean v4.35.0，从源码） | 9,030 | 23.3 分钟 | 9.7 + 1.5 核·时 | 73 秒 | 32 | 约 7 GB | — |
| `AxiomMath/Mordell` @ `82a30cb7` 加上它导入的 `AxiomMath/Stacks` 模块（Lean v4.35.0） | 21,637 | 3 小时 17 分钟 | 88.5 + 7.8 核·时 | 1,284 秒 | 32 以上（同机还有我们别的任务） | 约 78 GB（单进程最大 18.3 GB） | 84 GB |

同一批对象在笔记本上的限时探测（没有建完）见 [`../experiments/README.md`](../experiments/README.md) 的候选一节。

## 8. 构建全部搬到服务器（2026-11-30）

起因：笔记本磁盘 228 GiB 只剩约 5 GiB，内存吃紧。此后笔记本只编辑文件和发命令，所有编译（构建、闸门、探测、改写运行里的每一次检查）都在构建服务器上做，方式与大对象的分块往返相同（第 6 节）。

### 搬了什么，怎么搬

| 内容 | 方式 | 大小 |
|---|---|---|
| 七份本地工作副本的全部历史与阶段标签（主副本、四个块副本、两个早期代理副本） | 合并进一个裸仓库后打成一个 Git bundle 传过去；标签重名的三处按副本名加前缀；逐个提交核对无缺 | 405 KB（7 个分支、53 个标签） |
| 记录文件（闸门日志、度量、依赖图、块文件、提示词、运行日志、脚本） | `rsync`，排除全部 `.lake` 与上游源码树 | 600 个文件，21 MB |
| 依赖包与构建产物（本地约 15 GiB 的两套包、约 4 GiB 的工程构建产物） | 不传。服务器上已有的直接用，缺的在服务器上取一次 | 0 |
| 上游仓库 | 不传，在服务器上按提交取源码包（第 3 节） | — |

另有一台共用的服务器（32 线程、125 GB 内存，同时是其余机器的登录入口，平时负载 10 以上）只存放小文件：同一个 bundle 与记录文件的副本，不装工具链，不放 Mathlib。两台服务器之间不能直接互连，所以把编译放在已经有工具链和三份 Mathlib 构建的那一台，另一台只做存档，这样没有任何东西需要取第二遍。

### 每个组合一份依赖包

| 包集（工具链 – Mathlib 提交） | 大小 | 来源 | 用它的工作副本 |
|---|---|---|---|
| v4.32.0 – `81a5d257c8` | 6.9 GB | 已有 | `openai/ten-proofs` 的上游工程（中等规模实验） |
| v4.33.1 – `0df444a360` | 7.0 GB | 这次取：9 个源码包 27 秒，8,690 个缓存文件约 80 秒 | 两个单文件对象（`small-ramsey`、`small-compactness` 与按块改写）的工作副本 |
| v4.34.0-rc2 – `85e3a25e00` | 7.1 GB | 已有 | 大仓库的主副本与三个块副本 |
| v4.35.0 – `56a005855e` | 94 GB（含一个大依赖库自己的构建产物） | 已有 | 特大工程的闭包统计 |

挪动是同一文件系统内的改名，不触发重建：挪完后 `lake build --no-build Mathlib` 在每一套上都报告已是最新。正在被构建使用的那一套等运行结束后才挪。

### 环境是结果的一部分

为了不取新的 Mathlib，先试了服务器上已有的、上游仓库自己钉的环境（Lean v4.32.0）。同一个提交：

| 对象 | 上游钉的环境（v4.32.0） | 记录结果时的环境（v4.33.1） |
|---|---|---|
| [`small-ramsey`](../experiments/small-ramsey/README.md) 的结果 | 闸门通过，构建 35 秒 | 闸门通过，构建 34 秒 |
| [`block-contracts`](../experiments/block-contracts/README.md) 的最终文件（1.7 万行文件按块改写后） | 构建失败，15 处错误：用到较新 Mathlib 才有的名字（如 `Set.mem_ofPred`），另有几处在旧环境下超出心跳预算 | 闸门通过，构建 76 秒（模块 69 秒） |

上游的原文件在两个环境下都能编译；改写后的证明是对着较新的 Mathlib 写的，往回不兼容。所以结果的环境要和结果一起记录，换机器时取同一套，不能拿手边的版本代替。服务器上重算的度量与本地记录逐项相同（5,649 行、4,866 代码行、165 条定理、128 个定义、不可达 0、最长证明 159 行）。

### 清理

笔记本上删掉了全部工程构建产物（探测工程 3.7 GiB、各工作副本约 0.5 GiB），源码与 Git 历史保留；空闲空间从 4.9 GiB 到 8.9 GiB。两套共用的包集还被别的项目链接着，没有动。
