# StableHeat · 稳定分枝随机热方程的 Lean 4 验证

本工程用 Lean 形式化了稳定分枝随机热方程的解、路径唯一性和非唯一性。核心定理见 [Theorem12](checks/Specification.lean#L141)，合并证明见 [Manuscript.checked](checks/Checked.lean#L13)。

[新版命题 3.1 第 3 步](AlphaStableStep3.lean) · [极大估计的陈述](checks/SameDataStatement.lean) · [系数 4 的证明](checks/SameDataUpper.lean) · [系数 1 的反例](checks/SameDataLower.lean)

## 运行

在 Linux 或 macOS 上安装 Git、Bash、Python 3.10 或更高版本以及 [elan](https://github.com/leanprover/elan)。在仓库根目录执行以下命令。

```bash
bash verify-lean.sh
```

[lean-toolchain](lean-toolchain) 固定 Lean 4.37.0，[lake-manifest.json](lake-manifest.json) 固定 mathlib 及其余依赖。首次运行需要联网下载依赖和缓存。完整编译耗时较长，请预留足够磁盘空间。核心库与补充证明的本地构建产物约占 3 GB，工具链和依赖还需额外空间。

脚本先构建核心库，再按依赖顺序编译 2,783 个补充模块，检查声明与公式索引，运行公理及定理类型审计，最后检查新版局部证明并用 `leanchecker` 重放该模块。运行成功时会打印 `Lean checks passed (--build)`。日志保存在 `.lake/verification/` 下。

| 命令 | 用途 |
| --- | --- |
| `bash verify-lean.sh --sources` | 仅用 Python 比对基础版本代码的校验值并检查模块依赖顺序。校验清单不涵盖后加的脚本和新版局部证明。 |
| `bash verify-lean.sh --step3` | 在已构建的工程中重新检查 `AlphaStableStep3.lean` 并重放该模块。 |
| `bash verify-lean.sh --audit` | 复用已编译的核心库和补充模块，重新检查索引、审计和新版局部证明。 |

修改被引用的 Lean 模块后请重新运行 `bash verify-lean.sh`，以免复用旧的编译结果。单独执行 `lake build` 只构建核心库。

## 证明范围

- [StableHeat](StableHeat/) 包含主要数学证明。[checks](checks/) 包含独立陈述、补充证明和对 94 个证明类型的审计。
- 基础工程对应 `m12.15_lean` 的修正版。旧稿第 2333 行在取时间上确界后缺少系数 4。新版 `alpha_stable_revised` 已包含该系数。
- [AlphaStableStep3.lean](AlphaStableStep3.lean) 进一步验证了新版命题 3.1 证明第 3 步中的首次替换估计。等距公式给出终点二阶矩的上界，Doob 的极大不等式在取上确界时引入系数 4。这里没有断言 4 是最优常数。
- Lean 检查代码中的数学命题和证明。新版论文其余文字与形式化陈述的对应关系仍需单独核对。

## 可选的原稿核对

本仓库不包含 TeX、PDF 或编译缓存。以上命令均无需论文。保留原始 [verify.sh](verify.sh) 和 [sources.sha256](sources.sha256)，方便持有两份对应原文件的人在本地比对公式、段落与表 1。只有运行这项额外核对时才需将两份文件放到下列位置。

```text
manuscript/m12.15_lean.tex
manuscript/m12.15_lean_corrected.tex
```

执行 `bash verify.sh` 可运行原稿核对。新版局部证明由 `bash verify-lean.sh` 单独纳入验证。`manuscript/` 和 `.lake/` 已由 Git 忽略。
