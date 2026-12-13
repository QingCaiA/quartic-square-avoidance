# 查新、贡献范围与尚未回答的问题

检索截至北京时间 2026 年 12 月 13 日。比较时区分三种量词。第一种允许用任意有限个标签，要求至少有一份正常规避染色。第二种给定最多可用的标签数。第三种要求恰好用尽指定数量的标签。本文只研究前两种。四环按普通子图计。

## 问题的来历

1. Keevash、Mubayi、Sudakov、Verstraëte，[Rainbow Turán Problems，2007，第 124 页第 4 节第 (2) 项末尾](https://people.maths.ox.ac.uk/keevash/papers/rainbow-turan-journal.pdf#page=16)，问能否总用正常边染色所需的最少色数完成相同的规避。这里的最少色数是宿主边色数。
2. Gilboa、Hefetz，[2015-07-27 预印本](https://arxiv.org/abs/1507.07381)，[2017 年 2 月出版](https://doi.org/10.1016/j.ejc.2016.09.002)。[第 5 节](https://arxiv.org/pdf/1507.07381#page=12)给九点反例，并追问无限多个目标是否各有见证，以及是否有一个整数 $k\ge0$，对所有目标和宿主，只要用至多 $\chi'(G)+k$ 色的正常染色均强迫，就能推出任意正常染色均强迫。[命题 1.5 和 Claim 4.2](https://arxiv.org/pdf/1507.07381#page=8)给出 $AR_d(C_4)=4$，并用删点和局部改色处理次三图。全强迫宿主中最小的最大度，与允许规避的宿主中最坏的有限门槛，是不同的极值。
3. QingCaiA 的 [anti-ramsey-palettes，fb0f174](https://github.com/QingCaiA/anti-ramsey-palettes/tree/fb0f174a97426913fd19260d4b13d502cf90ca82) 已对无限多目标和通用加法常数作答。[square-palette-threshold，528bb91](https://github.com/QingCaiA/square-palette-threshold/tree/528bb918a1a362f15bdf359455253a77ea50c405)把任意大有限门槛的度上限减至五，在至多三度时给五色上界，且明确提出剩余的四度疑问。GitHub 显示后一仓库于北京时间 2026-12-13 07:00 建立。**专门限定最大度四和有限门槛的这一问，不能追溯成 2007 或 2015 年原文已经单列的猜想。** 截至本次检索，最接近的直接上下界仍是这份公开前作。
4. Lane、Morrison，[2024-09-23 公开，2024-10-14 修订](https://arxiv.org/abs/2409.15444)，[第 5.1 节问题 5.4](https://arxiv.org/pdf/2409.15444#page=18)，按普通子图极小性问哪些目标只有有限多个极小强迫图。这一目标为四环、宿主最大度至多五的无穷族已有上述前作。本文仅在指定结构类里分类，没有判定一般四度极小强迫族的有限性。
5. Halfpap、Lidický、Masařík，[2024-03-22 预印本](https://arxiv.org/abs/2403.15602)，[命题 2.1、引理 2.2](https://arxiv.org/pdf/2403.15602#page=4)给出共同邻点及邻域禁图等必要条件。[问题 4.2](https://arxiv.org/pdf/2403.15602#page=20)讨论要求用尽颜色的谱。本文没有由可用标签的单调性推断满射谱连续。

## 逐项比较

| 待评估的主张 | 旧结果、可直接继承的步骤 | 本文增加的步骤和限制 |
|---|---|---|
| 每个四环经过度二点时的充要条件 | $K_{2,4}$ 强迫及三列同色集合已有。Gilboa–Hefetz 在次三图的删点论证中允许引入新颜色，还依赖邻点所剩的度数。 | 在四度下同时确定所有参考列，先锁定大度边，再按列数决定是否用同一个环序。只有一个附加列时可避免三角形两侧把同一标签复制到同一点。两附加列强制双向复制时，四度限制阻止第二对同时占用相同端点。该论证允许有三角形且允许一条边参加多个四环。 |
| 十三色上界 | 对冲突图贪心、保留同色关系作颜色合并和按删边逆序补色都是初等步骤。 | 每个复制匹配同时占用两侧邻域，去掉参考边后最多三条。其小度端的另一条边已在参考边边界内，每份复制至多再添两条冲突边。由此得到十二条边界的统一上界。未证明十三最优。 |
| 第二类图与列表延拓 | Haxell、Szabó、Tardos，[2003 年 7 月，JCTB 88，281–297](https://doi.org/10.1016/S0095-8956%2803%2900031-5)，[引理 2.6 和推论 4.3](https://page.mi.fu-berlin.de/szabo/PDF/bounded.pdf#page=16)，直接保证最大度二的图在两两分组后可取诱导最大度至多一的横截集。本文按边的关联重证此特例。选择引理的结论及主要算法归原作者。 | 对边选择作为横截对象。所选链接很短仍可能合并共端点的边。必须利用第三个四环排除同侧碰撞，用四点路加全邻点这一具体条件排除交叉碰撞。扣除连接边后得到 $1+2(d-1)_++4(d-2)_+$，并给出对短匹配取公共列表的版本。对任意同样大小而交集不足的边列表没有结论。 |
| 负载分界 | 负面例子 $K_{2,4}$ 已知，数出每边三个四环也很直接。 | 新增的是正面保证与该例合在一起的精确分界。固定最大度四且无三角形，若只限制每边所处的四环数量，二足以保证存在，三不再保证。不能据此说负载三会导致任意大的有限门槛。 |
| 删除、延拓和极小障碍 | [Barros、Cavalar、Mota、Parczyk，2020-06-03，§3](https://arxiv.org/pdf/2006.02079#page=10) 在随机图阈值中把四环按共边链组织，并给剩余边新色。限制在单个满足条件的部件内，强迫图含已知强迫子图时取极小是直接推论。 | 延拓证明按整个宿主计算边界，允许旧层任意一份预先给定的合格配色，标签数不随层数增加。一般删除允许混合四环，需给出每个混合四环的指定重复对。这是有证书的充分条件。没有证明所有图都能这样分解或判定最优分解的复杂度。 |
| 七点障碍 | Andrew Owens，[2019-08-03 学位论文，第四章图 4.1](https://holocron.lib.auburn.edu/bitstream/handle/10415/6837/AOwensDissertation.pdf?isAllowed=y&sequence=2#page=40) 已报告七点二部 PRCF 临界坏图。该文禁止所有彩虹圈。此次可读取图题和邻近文字，未能可靠核对图中全部边，故不对两图是否同构作断言。 | 本文直接从两组三列在同一行重叠两列，证明仅禁止彩虹四环即发生矛盾。七点图用于划定判据边界，不主张该小图或该短证的优先权，也没有把它算成用色数很大的有限例子。 |

## 十五点例和相邻问题

* [前作的配对转移](https://github.com/QingCaiA/square-palette-threshold/blob/528bb918a1a362f15bdf359455253a77ea50c405/Sharp/Pair.lean#L445)以去一边的 $K_{3,3}$ 代替底图每条边。对每个底点，入射块的二元组两两不交。四度限制使这里每个底点至多接两块。底图是三角形时，有三对两两不交，得到[恰需六色的十五点图](https://github.com/QingCaiA/square-palette-threshold/blob/528bb918a1a362f15bdf359455253a77ea50c405/Sharp/Pair.lean#L187)。普通四色结论与规避六色结论均为旧结果。本文另从图的边集独立搜索，负载为三，且存在全部点度数至少三的四环，不满足两条直接充分条件。
* [Behague、Hancock、Hyde、Letzter、Morrison，2024-01-12，2025-03-25 修订](https://arxiv.org/pdf/2401.06881#page=11)在引理 3.3 处理 $K_{1,3}$ 单色禁形和四环彩虹禁形。正常边染色对应的单色禁形为两条邻边。他们的定理 1.6 也明确区分四环例外。没有把随机图阈值或有界色类大小转述成本文的最少标签数。
* [Gyárfás、Sárközy，2023](https://doi.org/10.1007/s00373-023-02697-x) 等研究让每个四环都彩虹。PRCF、proper rainbow connection、平面嵌入中禁止彩虹面、颜色数与边数之和强迫一个局部正常副本，也各有不同量词。
* [rainbow-packing-frontier，98f8ebd](https://github.com/QingCaiA/rainbow-packing-frontier/tree/98f8ebda459a9b911dd772827ae39e6306cbeb1d)按点不交打包，允许不同三角形之间重色。该工作中分别计算行和列的思路值得对照。其边色无需正常，不能拿总色数上界证明此处的局部延拓。

## 与逐色配额工作的关系

[Wu–Yan](https://arxiv.org/abs/2309.05606) 对完全宿主逐色指定边数。此处只保留用有限资源协调局部选择的方法。正式论证独立于配额分类，也没有利用任何未经证明的增长阶猜测。

* [环](https://github.com/QingCaiA/rainbow-cycle-budgets)、[蝴蝶](https://github.com/QingCaiA/rainbow-windmill-budgets)、[风车](https://github.com/QingCaiA/rainbow-friendship-order)、[书](https://github.com/QingCaiA/rainbow-book-quotas)、[仙人掌](https://github.com/QingCaiA/rainbow-cactus-order)区分只共点与共边。这里落实为按边划层，跨层共点仍然占用颜色，必须在全图上计数。
* [退化度二分离](https://github.com/QingCaiA/rainbow-degeneracy-two)、[九点障碍](https://github.com/QingCaiA/split-obstructions)、[小型 2-树](https://github.com/QingCaiA/rainbow-triangle-trees)、[进一步分离](https://github.com/QingCaiA/rainbow-quota-separations)、[全邻点](https://github.com/QingCaiA/rainbow-cone-obstruction)及[一般 2-树](https://github.com/QingCaiA/rainbow-two-tree-orders)说明只用退化度或单侧划分不足。本文也没有把删去当前低度点后的诱导图条件替换成反复删点后的空核。
* [书图粘合](https://github.com/QingCaiA/rainbow-book-gluing)、[完全二部图](https://github.com/QingCaiA/rainbow-biclique-quotas)、[不交并](https://github.com/QingCaiA/rainbow-union-transfer)、[列配额](https://github.com/QingCaiA/rainbow-quota-packing)、[矩形](https://github.com/QingCaiA/rainbow-rectangle-forcing)及[多条路径](https://github.com/QingCaiA/rainbow-theta-order)提示共同端点的列不能独立计费。这里每次复制要同时消耗两个邻域位置。决定同一三角形上两份局部表的相容性，仍需单独的环序规则。这是新证明中的迁移步骤，不能由配额定理直接代入参数得到。

## 检索路径与局限

查阅原文后，按结论再查 degree anti-Ramsey、proper rainbow avoidance、chromatic index plus k、bounded palette、rainbow square、rainbow C4-free、K2,4-free、common neighbours、degree two、max degree four、critical PRCF、constrained Ramsey、proper rainbow saturation、minimal forcing、4-cycle chain、edge in at most two squares、paired transversal、bounded components、partial colouring extension、Latin rectangle 等组合及中文近义词。OpenAlex 的 [W2197255203](https://openalex.org/W2197255203) 与 Semantic Scholar 按原论文 DOI 返回的两条被引记录主题为完全分裂图彩虹匹配和带奇偶约束的图分解。

另用 GitHub 官方代码和仓库搜索交叉查 Lean、TeX、Markdown、作者、题名及关键词。读到的 [Lean 命中](https://github.com/RSI-Labs/The-Last-Math-Competition/blob/main/solutions/00000001681/orionsheep_submission_20261003041124/lean4/Main.lean)讨论无彩虹三角形的完全图中彩虹四环的数量。[TeX 命中](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/main/editable-corpus/sources/170919/source0.tex)为超图紧圈的 Turán 密度论文。按已知仓库名检索也曾无法召回前作，关键提交另行直接核对。

在可核材料内未见覆盖十三色禁图判据、扇形与四环负载条件下的列表上界、或其组合延拓结论的同口径证明。检索不穷尽未索引的代码、其他语种、付费全文及同期未公开材料。没有据此主张数学首创、方法首创或首次形式化。Lean 内核重放不评定研究优先权及论文质量，亦未发生独立同行评审。
