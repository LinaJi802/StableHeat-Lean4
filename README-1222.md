# 12 月 22 日版的 Lean 4 复核

本次在 [2bf3de9](https://github.com/LinaJi802/StableHeat-Lean4/tree/2bf3de937b53f708443d8c90a8908af08cd6d947) 的基础上新增 13 个 Lean 文件。定理 1.2 与备注 1.3 的合并声明见 [theorem12_and_remark13](Stable1222.lean#L70)。[same_law_separation](Stable1222.lean#L57) 给出同一噪声驱动下的一对解，其路径分布相同，且在 $[1,3]$ 上的分离概率积分严格为正。

## 验证记录

使用 Lean 4.37.0 与 [lake-manifest.json](lake-manifest.json) 固定的 mathlib 提交 `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`。以下结果来自分批构建。

- 938 个核心源模块、2,783 个补充源模块均已核验。原工程的 94 项独立目标与证明类型全部一致。
- 新增的 13 个文件和已有的 [RevisedConsistency.lean](RevisedConsistency.lean)、[AlphaStableStep3.lean](AlphaStableStep3.lean) 共分 12 批，全部通过 `leanchecker` 重放和公理审计。82 条修订声明的公理报告通过检查。
- `Lean.collectAxioms` 与证明项遍历得到相同的公理集合，仅含 `propext`、`Classical.choice` 和 `Quot.sound`。未发现自设公理、`sorryAx` 或不安全依赖。
- 附录 A.1 的两条 500 步整数证书均由 Lean 核验，`certifiedLower` 和 `certifiedUpper` 仅依赖 `propext`。另用原稿表 1 的输入独立计算，1,002 个检查点的 8,016 个整数端点与源码完全一致。

## 证明与手稿的对应关系

| 位置 | 证明入口 | 范围 |
| --- | --- | --- |
| 定义 1.1、命题 2.2 | [RevisedConsistency](RevisedConsistency.lean) | Schwartz 测试、几乎必然初值、乘积测度几乎处处的左极限密度、条件公式和路径分布。 |
| 定理 1.2、备注 1.3 | [Stable1222](Stable1222.lean) | 同一临界值满足两侧的路径结论、零解结论、谱方程和严格的数值夹逼。 |
| 公式 (2.4a) | [Weighted1222](Weighted1222.lean#L324) | 对有界非负 Borel 测试函数，由差商建立线性积分方程的解及其唯一性，证明加权条件一阶矩与热半群上界。 |
| 命题 2.14 的二次端点 | [剖面](EndpointProfile1222.lean)、[唯一性](EndpointUnique1222.lean)、[谱极限](EndpointSpectrum1222.lean)、[奇特征函数](EndpointOdd1222.lean) | 由射击方程构造正偶剖面，证明高斯界和唯一性，再用变分公式与基态比较证明 $1/2<\Lambda_2<1$。 |
| 命题 2.14 的符号和唯一根 | [Analytic1222](Analytic1222.lean)、[有理系数表](AnalyticTable1222.lean) | 得到左连续性、$\Lambda_{19/10}>1>\Lambda_2$ 和唯一根。另用精确有理数运算核验八项最小系数的次数与下取整值。 |
| 备注 2.15 | [参数极限](Stable1222Limit.lean)、[归一化](Gaussian1222.lean) | 得到两个谱参数与可取区间端点的极限。在指定常微分方程、衰减与正特征函数条件下，证明分枝机制改为 $z^2/2$ 时剖面相差两倍且谱值相同。 |
| 命题 3.1 第 3 步 | [两次替换](Stable1222Step.lean)、[变化初值](StepUniform1222.lean)、[共同时间变换](Grid1222.lean) | 测试类包含 Schwartz 函数与常数 1。首次替换用 Doob 系数 4。第二次替换允许初值和概率空间变化。另证共同时间变换下有限线性组合的一致逼近和时间上的 $L^1$ 收敛。 |
| 附录 A.1 | [临界值](StableHeat/Critical.lean)、[整数证书](StableHeat/Cert/Kernel.lean) | 此项在旧工程中编号为命题 2.14。 |

## 证明范围

- 命题 2.14 在 $19/10$ 处的符号由严格单调性与附录下端点证书推出。这条证明依赖数值证书。正文纯解析路线中的显式次解和实变量比较尚未逐步形式化。
- 备注 2.15 与 Li 和 Sun 文献中的对象及假设仍需单独核对。
- 命题 3.1 中向量 Skorokhod $J_1$ 联合弱收敛的概率论步骤仍有部分未形式化。原项目的 94 项类型检查只针对原有目标。

## 复现分批检查

在仓库根目录运行以下命令。需要 Python 3.10 或以上、Git 和 [elan](https://github.com/leanprover/elan)。如系统中解释器名为 `python`，将命令中的 `python3` 相应替换。首次获取工具链、mathlib 和缓存需要联网。内存有限时可将环境变量 `LEAN_NUM_THREADS` 设为 1。

```sh
python3 check1222.py --source
python3 check1222.py --cache
python3 check1222.py --kernel --jobs 1
lake env python3 verify_batches.py
```

成功时末行是 `Revision audit passed.`。用 `python3 verify_batches.py --plan` 可先查看分批计划。只需检查有理系数表时，可单独运行 `python3 check1222.py --table`。

52 个整数证书模块按原文件编译，其余证明按依赖分批。每批集中导入依赖，每个原文件单独开 section。扩大导入范围后，少数同名常量需要补全命名空间，具体规则见 [batch1222.py](batch1222.py)。分批模式将默认心跳上限调至 1,200,000。原审计中的模块名称和计数按批次调整，保留独立目标类型、证明项遍历和依赖检查。原始模块边界可能影响名称解析和自动化。

日志位于 `.lake/verification/`，批次源码与哈希位于 `.lake/batches1222/`。分批通过后，可执行 `python3 evidence1222.py` 检查哈希、公理与重放记录，并在仓库上一级目录生成 `evidence-lean/`。包含手稿比对时，输出目录为 `evidence/`。

### 按原模块边界运行

```sh
python3 check1222.py --jobs 1
```

该命令从源码构建基础工程，逐文件检查补充证明和审计，再重放修订文件。已经运行过 `bash check-revision.sh` 并保留完整构建时，可执行 `python3 check1222.py --extra`。本次报告的结果来自上面的分批检查。

## 可选的手稿比对

公开工程不含手稿。持有原始 `stable_1222.tex` 的读者可把它放在 `manuscript/stable_1222.tex` 或仓库上一级目录。脚本会核对 SHA-256、生成新旧编号索引，并以 Python 从表 1 重新计算区间。没有手稿时，跳过编号和表格比对，Lean 仍可独立核验整数证书。

```sh
python3 check1222.py --source --tex manuscript/stable_1222.tex
```

手稿 SHA-256 为 `fe2de7c6d217e70aaea309a7084b4fb7b039335d5d5b99fd6d4833149ec542c6`。显式指定的文件缺失或哈希不符时，检查会失败。标签匹配只用于定位，不能判定自然语言论证与形式化证明等价。
