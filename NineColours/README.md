# Nine colours suffice for feasible proper edge colourings avoiding rainbow four-cycles in K₂,₃-free graphs of maximum degree at most four

无 K₂,₃ 子图且最大度至多四的图若存在无彩虹四环的正常边染色，则九色足够

Suppose a finite simple graph has maximum degree at most four, has no K₂,₃ subgraph and admits a proper edge colouring without a rainbow four-cycle. We show that such a colouring exists with at most nine colours. Given a feasible colouring, the construction produces a feasible colouring using at most nine colours in polynomial time. Four-cycles may have chords. The computer-assisted proof uses finite certificates and Lean-checked reductions. We do not claim optimality, a recognition algorithm without a witness or a result allowing arbitrary K₂,₃ subgraphs.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

QingCaiA · [Previous version](https://zenodo.org/records/25749494)

The input is a simple graph without a K₂,₃ subgraph. The geometric reductions and the finite verification must be used together. See the verification notes below for the exact limits of each step.

## 报告与复算

每个目录可单独阅读。进入对应目录后运行表中的命令。软件包保留各阶段的记号，后续章节更新的结论优先。

|专题|正文|核验范围|离线检查|
|---|---|---|---|
|九色压缩|[正文](Compression/研究结论.md)|[核验](Compression/核验说明.md)|`python -B -X utf8 check.py --quick` · `python -B -X utf8 check.py` · `python -B -X utf8 check_roots.py`|

表中命令复算有限数据或检查随附记录。完整 Lean 重编请按核验章节操作。原始报告内的验收次数指研究阶段。此版逐文件核对所附 Lean 源码，未重新执行全部内核重放。原始验收日志中的本机路径已作替换。涉及脚本默认值与日志路径变动时，PublicNormalization.json 给出变更前后的散列。内部审查对话不随包分发。

For Lean drivers that use a JSON configuration, provide lean-config.json with "lean" set to the Lean executable and "packages" set to the list of compiled package paths. Use --config where available or QUARTIC_CONFIG in the nine-colour project. Use the specified Lean version and the exact dependencies in each lock file.

Upstream notices and licences are retained in their respective directories. See also the licence information in the associated Zenodo record.
