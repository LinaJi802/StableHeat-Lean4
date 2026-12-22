# StableHeat · 稳定分枝随机热方程的 Lean 4 验证

本工程用 Lean 形式化了稳定分枝随机热方程的解、路径唯一性和非唯一性。核心定理见 [Theorem12](checks/Specification.lean#L141)，合并证明见 [Manuscript.checked](checks/Checked.lean#L13)。

## 12 月 22 日修订稿

[Stable1222.lean](Stable1222.lean#L70) 中的 `theorem12_and_remark13` 将路径唯一性、非零初值的分离、零解、临界值唯一性和谱方程合在同一声明中，并证明

$$
1.91668358684080516 < \alpha_c < 1.91668358684080517.
$$

新增证明还包括 [公式 (2.4a) 的加权条件一阶矩](Weighted1222.lean#L324)、[命题 2.14 的端点谱与唯一根](Analytic1222.lean)、[备注 2.15 的归一化](Gaussian1222.lean) 和 [命题 3.1 的一致误差估计](StepUniform1222.lean)。旧稿命题 2.14 的数值证书在本版对应附录 A.1。

在仓库根目录执行 `python3 check1222.py --source` 可检查源码，执行 `python3 check1222.py --jobs 1` 可按原模块边界构建并检查增补证明。两者都可在没有 TeX 的环境中运行。本次验证采用分批构建，具体命令、原稿的可选比对及尚未形式化的部分见 [12 月 22 日版复核说明](README-1222.md)。

## 弱解定义与定理 1.2 的基础证明

[RevisedConsistency.lean](RevisedConsistency.lean) 包含 17 项补充证明。新版要求初值几乎必然成立，使用左极限密度和 Schwartz 测试函数。两版定义在同一概率空间、滤过和噪声下等价，转换时保留原测度过程和可预测密度。

| 核查对象 | Lean 证明 |
| --- | --- |
| 定义 1.1 的双向等价性 | [weak_iff](RevisedConsistency.lean#L138) |
| 定理 1.2 的临界值、路径唯一性、分离及零初值 | [Regimes](RevisedConsistency.lean#L221) · [threshold_unique](RevisedConsistency.lean#L230) · [theorem12](RevisedConsistency.lean#L260) |
| 谱刻画和临界值的有理区间 | [spectral_and_regimes](RevisedConsistency.lean#L245) |
| 命题 2.2 的条件公式和分布唯一性 | [conditional_law](RevisedConsistency.lean#L288) |
| 线性与二次混合积分的系数和截断误差系数 | [mixed_cost](RevisedConsistency.lean#L297) · [distinguish_constants](RevisedConsistency.lean#L305) |
| 弱存在性及命题 3.1 的截断构造与收敛 | [weak_existence](RevisedConsistency.lean#L212) · [regularization](RevisedConsistency.lean#L333) |

[新版命题 3.1 第 3 步](AlphaStableStep3.lean) · [极大估计的陈述](checks/SameDataStatement.lean) · [系数 4 的证明](checks/SameDataUpper.lean) · [系数 1 的反例](checks/SameDataLower.lean)

## 运行基础工程

在 Linux 或 macOS 上安装 Git、Bash、Python 3.10 或更高版本以及 [elan](https://github.com/leanprover/elan)。在仓库根目录执行以下命令。

```bash
bash check-revision.sh
```

[lean-toolchain](lean-toolchain) 固定 Lean 4.37.0，[lake-manifest.json](lake-manifest.json) 固定 mathlib 及其余依赖。首次运行需要联网下载依赖和缓存。完整编译耗时较长，请预留足够磁盘空间。核心库与补充证明的本地构建产物约占 3 GB，工具链和依赖还需额外空间。

[check-revision.sh](check-revision.sh) 在全新工程中先调用 `bash verify-lean.sh` 构建并检查基础工程。已有完整构建时，脚本复用编译结果，重新编译新版补充证明，检查 17 项定理的公理依赖，并用 `leanchecker` 重放该模块。成功时会打印 `REVISED CONSISTENCY CHECK PASSED`。日志保存在 `.lake/verification/` 下。

| 命令 | 用途 |
| --- | --- |
| `bash verify-lean.sh` | 构建核心库，编译 2,783 个补充模块，审计公理和定理类型，并检查命题 3.1 第 3 步。 |
| `bash verify-lean.sh --sources` | 仅用 Python 比对基础版本代码的校验值并检查模块依赖顺序。校验清单不涵盖后加的脚本和新版补充证明。 |
| `bash verify-lean.sh --step3` | 在已构建的工程中重新检查 `AlphaStableStep3.lean` 并重放该模块。 |
| `bash verify-lean.sh --audit` | 复用已编译的核心库和补充模块，重新检查索引、审计和新版局部证明。 |

修改基础 Lean 模块后，先运行 `bash verify-lean.sh` 重新构建，再运行 `bash check-revision.sh` 检查新版证明。单独执行 `lake build` 只构建核心库。

## 证明范围

- [StableHeat](StableHeat/) 包含主要数学证明。[checks](checks/) 包含独立陈述、补充证明和对 94 个证明类型的审计。
- 基础工程对应 `m12.15_lean` 的修正版。旧稿第 2333 行在取时间上确界后缺少系数 4。新版 `alpha_stable_revised` 已包含该系数。
- [AlphaStableStep3.lean](AlphaStableStep3.lean) 进一步验证了新版命题 3.1 证明第 3 步中的首次替换估计。等距公式给出终点二阶矩的上界，Doob 的极大不等式在取上确界时引入系数 4。这里没有断言 4 是最优常数。
- Lean 检查代码中的数学命题和证明。新版论文其余文字与形式化陈述的对应关系仍需单独核对。

## 可选的原稿核对

本仓库不包含 TeX、PDF 或编译缓存。上述 Lean 检查均无需论文。12 月 22 日版的原稿核对见 [可选的手稿比对](README-1222.md#可选的手稿比对)。保留原始 [verify.sh](verify.sh) 和 [sources.sha256](sources.sha256)，方便持有两份早期原文件的人在本地比对公式、段落与表 1。运行早期原稿核对时才需将两份文件放到下列位置。

```text
manuscript/m12.15_lean.tex
manuscript/m12.15_lean_corrected.tex
```

执行 `bash verify.sh` 可运行原稿核对。`manuscript/` 和 `.lake/` 已由 Git 忽略。
