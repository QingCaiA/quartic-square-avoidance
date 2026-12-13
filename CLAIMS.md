# 定理、量词与 Lean 源码

[论文](PAPER.md) · [声明打印与公理审计](Audit.lean) · [干净重编和逐模块重放日志](verification/check.txt)

命名空间为 `Quartic`。宿主用顶点类型 `V` 上的二元关系表示。[基础定义](Quartic/Base.lean)中的 `Simple` 要求无自环并且对称。`Proper` 仅在实际的边上要求对称和局部单射。`Safe` 检查四条边和两组对角顶点的不等式。简单性已给出相邻点不同。用色函数在非边上的值不计入任何约束。`Free g q` 以 `Fin q` 作可用标签，不要求满射。`Avoidable` 允许任意颜色类型，`Forces` 对任意颜色类型及每份正常配色量化。`AtMost` 对每个有限邻点集取上界，`Degree` 另要求达到。

## 结论对照

| 论文位置 | 主声明 | 核验范围 |
|---|---|---|
| 定理 1 | [classification](Quartic/Classification.lean#L55) | 任意有限简单图，最大度至多四，所有四环经过小度点。任意规避、十三色规避各自等价于无四个共同邻点。全强迫等价于条件失败。 |
| 条件解释 | [CoreFree、NoFour](Quartic/Poles.lean#L11) · [small_iff](Quartic/Classification.lean#L64) · [four_iff](Quartic/Block.lean#L106) | 小度点以三个邻点不可能互异定义，等价于度至多二。四个共同邻点恰对应普通子图 $K_{2,4}$。 |
| 两列及三列赋色 | [anchors](Quartic/Poles.lean#L61) · [switches](Quartic/Switch.lean#L48) · [raw_proper](Quartic/Labels.lean#L122) · [rect、raw_safe](Quartic/Avoid.lean#L18) | 两个大度极点的参考列取法，单个附加列的环序，双列反向选择，三角形处的相容性。`Separated` 仅用于小度点独立的中间步骤。 |
| 代价与删边 | [petals](Quartic/Count.lean#L72) · [separated_palette](Quartic/Compress.lean#L43) · [put_back](Quartic/Delete.lean#L73) · [core_palette](Quartic/Delete.lean#L123) | 每个复制匹配至多有十二条边界边。删去两个小度点之间的边再补回，得到不带独立性前提的十三色结论。 |
| 定理 2 | [thin_palette、fifteen、triangle_free](Quartic/Thin.lean#L58) · [sharp_load](Quartic/Block.lean#L171) | 任意最大度上限 $d$，每边至多两个四环，无指定扇形时的统一界。最大度四、无三角形是推论。每边上限放宽到三后有六点极小强迫图。 |
| 选择步骤 | [owners](Quartic/Owner.lean) · [plan](Quartic/Select.lean) · [pick](Quartic/Transversal.lean#L34) | Haxell–Szabó–Tardos 旧引理的关联形式。每个宿主边出现至多两次。互换两项的映射为无不动点对合。 |
| 从选择到匹配 | [centre](Quartic/Classes.lean#L72) · [rail](Quartic/Collision.lean#L40) · [independent、match_class](Quartic/Collision.lean#L84) | 用第三个四环排除同侧碰撞，用扇形条件排除交叉碰撞。同一无序对边重复出现时不算冲突。 |
| 列表结论 | [LocalLists](Quartic/Greedy.lean#L7) · [frontier](Quartic/Boundary.lean#L102) · [lists](Quartic/Thin.lean#L51) | 颜色类型非空。至多三条边且有中心的每个可能匹配需要足够大的公共列表。 |
| 定理 3 | [Peel](Quartic/Extension.lean#L15) · [extend、peel_iff](Quartic/Extension.lean#L155) · [layer_extension](Quartic/Layers.lean#L87) | 每份余图上的规避染色均保色延拓。一般步骤只要求正整数标签数及边界代价严格小于它。对无混合四环的两层图给出十五色版本。 |
| 定理 4 | [Reduces、Resolved、absorb](Quartic/Reduction.lean) · [reduction_extension](Quartic/Reduction.lean#L24) · [reduction_iff](Quartic/Reduction.lean#L48) · [resolved_iff](Quartic/Reduction.lean#L57) | 逐步删除的次数没有统一上限。链上每一步要求代价小于十五。到达满足度二点条件的余图后得到十五色充要判据。 |
| 极小性 | [Four.minimal](Quartic/Block.lean#L130) · [minimal_iff](Quartic/Reduction.lean#L72) | 在支撑集上按普通子图取极小。`Minimal` 比较同一环境顶点集上的关系，丢弃孤立点。任何真删边均丧失强迫性。 |
| 七点边界 | [overlap](Quartic/Obstruction.lean#L24) · [Seven.boundary](Quartic/Obstruction.lean#L79) | 两组三列在同一行恰好重叠两列时的强迫结论不依赖度数。七点图无三角形、最大度四、无四个共同邻点，仍然强迫。 |
| 剩余范围 | [necessary](Quartic/Classification.lean#L96) · [extract、residual](Quartic/Critical.lean#L12) | 对有限可规避但给定 $q$ 色失败的图取极小。$q$ 至少为十五时，每个按四环分离的非空边层都含扇形或有一条边位于至少三个四环上。 |

`Frame`、`Choice` 等结构的存在均有构造，不是额外公理。`Resolved` 是有明确证书的充分结构条件，没有声称覆盖所有四度宿主。代码中的有限集使用 `DecidableEq` 时可取经典实例。外部检索、优先权、实验输出不属于形式定理。

## 检查边界

[verify.py](verify.py) 按依赖顺序单线程重编本项目，使用一个原本为空的输出目录。它先核对固定的九份依赖和具名声明清单。每个具名公开定理有类型输出及 `#print axioms`，主要声明另有 `#print`。显示遵循 Lean 的标准打印规则，完整证明以源码和内核项为准。全库审计还覆盖辅助声明和私有声明。[Replay.lean](Replay.lean) 在另一个进程中以外部依赖作基底，拒绝跳过项目声明并重新送交内核。上游 Lean 与已有的依赖缓存不在重建范围内。
