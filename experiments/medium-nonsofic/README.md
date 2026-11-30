# medium-nonsofic：3.4 万行的单文件证明

**Summary (English).** Experiment on `NonSoficGroup.lean` from `openai/ten-proofs` (model-generated, Apache-2.0, 32,084 code lines, 1,073 theorems, one headline theorem: a finitely presented non-sofic group exists). In progress: the baseline is gated on the build server with the native toolchain; the unroll stage failed twice for reasons in the tool (both fixed) and a third run is under way. Baseline findings: no declaration outside the headline closure, 74% of theorems used exactly once, 14 groups of theorems with identical statements. The text is in Chinese.

状态：**进行中**（2026-11-30）。阶段 0 已过闸门；阶段 2（展开）两次失败，原因都在工具里、已修，第三次在跑；其余未做。

## 对象

- 仓库与提交：[openai/ten-proofs](https://github.com/openai/ten-proofs) `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`，Apache-2.0。
- 文件：`NonSoficGroup.lean`（34,440 行，只导入 Mathlib）。
- 标题定理（上游 `ComparatorChallenges/D_NonSoficGroup.lean` 固定）：`SoficGroups.SourceTopLevelCompressionFinal.exists_finitelyPresented_nonsofic_group`。

## 环境

构建服务器，Lean v4.32.0 与 Mathlib `v4.32.0`（上游钉的版本，代码未改），16 个物理核，无网络。见 [`../../docs/experiment-infra.md`](../../docs/experiment-infra.md)。

## 阶段 0：基线（已过闸门）

| 指标 | 值 |
|---|---|
| 代码行 / 总行 | 32,084 / 34,441 |
| 定理 / 定义 / 全部声明 | 1,073 / 335 / 1,437 |
| 标题定理闭包之外的声明 | 0 |
| 只被一处使用的定理 | 794（74%） |
| 被两处以上使用的定理 | 278 |
| 每个定理的平均行数 / 中位 / 最长 | 27.4 / 17 / 275 |
| 构建 | 113 秒墙钟，597 秒 CPU |
| `.olean` | 39.6 MB |

机械检查的发现（还没有处理）：

| 检查 | 结果 |
|---|---|
| 类型完全相同的定理 | 14 组，共 29 条（可删 15 条，占定理的 1.4%）；多数是同一条引理在两个命名空间里各证了一遍 |
| 别名（证明体只是另一个项目常量作用在自己的绑定变量上） | 31 个，其中多数是实例的转述 |
| 没用到的参数 | 0 |

与两个小对象相比，这个文件有少量重复陈述，仍然没有死代码。

## 阶段 2：展开（进行中，还没有过闸门的结果）

733 条定理是内联候选（只被一条定理使用，且不出现在使用者的陈述里）。基线构建约 2 分钟，但展开后循环里的一轮要 7–25 分钟（合并后的大声明只用一个线程，超时的声明要把预算烧完才报错），所以“构建、按错误撤回、再构建”的每一轮都贵；循环本身的缺陷在两个小对象上看不出来，在这里才暴露。

| 次 | 结果 | 原因 | 修改 |
|---|---|---|---|
| 1 | 失败：到轮次上限，文件不能编译 | 文件里 8 处 `omit … in` 与它修饰的定理之间隔一个空行，脚本只认紧挨着的前缀行；定理被内联后前缀悬空，吃掉了后面的 `end`。另外，心跳到顶且没有内联可撤时仍算作“做了动作”，循环空转到上限 | 前缀行的收集跳过空行；没有动作就停并写出失败报告 |
| 2 | 失败：45 轮上限，内联 658 条，剩 17 处错误 | 心跳上限按整个声明计，脚本却是超时后一轮翻一倍：44 轮里 21 轮只做了这件事。最大的声明吸收了约 310 条引理，各部分预算之和是 6,200 万，硬上限是 640 万，到顶后一轮只撤一条内联。每个顶层声明每轮只处理第一处错误 | 吸收了引理的声明一开始就拿各部分上限之和；不同内联引理里的错误同一轮各自处理；可以从上一次的报告接着跑 |
| 3 | 进行中：第 1 轮 667 条内联、19 处错误，第 2 轮 660 条、5 处错误 | | |

第 3 次每轮约 25 分钟（第 2 次是 7–11 分钟）：最大的声明现在真的在编译那三百多条引理，而一个声明只用一个线程。

## 之后的阶段

未做的不报数字。展开过闸门后更新本页。
