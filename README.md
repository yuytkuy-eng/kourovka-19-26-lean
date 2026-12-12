# Kourovka 19.26 · 任意群中的 Hamidoune 不等式

**中文** · [English](README.en.md) · [中英双语证明 PDF](docs/Kourovka-19-26.pdf) · [TeX 源码](docs/Kourovka-19-26.tex)

**答案是肯定的。** 群 $G$ 可以是无限群，也可以是非交换群。只要求 $A,B$ 是 $G$ 的有限子集且各自至少有两个元素。

## 原题与形式化

令 $D=A\cdot_2 B$ 表示能写成 $ab$ 的乘积中，至少有两个不同有序对 $(a,b)\in A\times B$ 给出相同结果的那些元素。令 $k(D)$ 为 $2$ 和所有完全包含于 $D$ 的左陪集大小中的最大值。所证不等式为

$$
|A|+|B|-\frac{|AB|}{2}-\frac{|D|}{2}\le k(D).
$$

[主文件](Hamidoune.lean) 中的 `K1926.hamidoune` 在有理数上表述不等式。整数版 `K1926.kourovka_19_26` 先将两边乘以 2，消去分母。

```lean
theorem hamidoune (A B : Finset G) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    (A.card : ℚ) + B.card - (products A B).card / 2 - (doubles A B).card / 2
      ≤ (cap (doubles A B) : ℚ)
```

- `products` 枚举所有乘积，`Twice` 明确要求两个有序对不同，`doubles` 取满足这一条件的乘积集合。
- [Coset.lean](Hamidoune/Coset.lean) 中的 `IsLeftCoset` 以 $x\in C\iff g^{-1}x\in H$ 表达 $C=gH$。`sizes` 检查 $D$ 的所有子集并纳入数字 2，`cap` 取最大值。即使 $D$ 为空也有定义。

## 证明的关键

用 $P=A$ 和 $Q=B^{-1}$ 构造表格，在 $(p,q)$ 处填入 $pq^{-1}$。把落在 $D$ 外的位置数记为 $E$。本题中这些位置的标号互不相同，因此 $E=|AB|-|D|$。只要证明 $F=2(|P|+|Q|)-E\le 2(|D|+k(D))$ 即可。

| 步骤 | 对应文件 |
|---|---|
| 先允许不同位置有相同的缺失标号。取分数最大的表，用平移及并交运算证明较小的一侧是陪集。 | [Rectangle](Hamidoune/Rectangle.lean) · [Extremal](Hamidoune/Extremal.lean) · [Stability](Hamidoune/Stability.lean) |
| 如果超过目标界，必有一个大陪集恰好只缺一个元素。 | [Near](Hamidoune/Near.lean) |
| 回到原表。缺失元素至多出现一次，借此限制内部矩形的大小。 | [Slice](Hamidoune/Slice.lean) |
| 两块交叉区域都非空时将两块的界相加。若有一块为空，单独数两行或两列。 | [Sharp](Hamidoune/Sharp.lean) |

## 复核

安装 elan 后，在仓库根目录运行以下命令。项目锁定 Lean 4.19.0 与 mathlib v4.19.0，首次获取依赖需要联网。

```sh
lake exe cache get
lake build
lake env lean --run Audit.lean
```

[Audit.lean](Audit.lean) 在只载入外部依赖的环境中重放项目声明，并核对两个主定理的公理依赖。本次用本机已缓存的 mathlib 在空的项目构建目录复编。Lean 内核重放通过 9 个模块中的 198 个声明，按重放规则排除了 36 个编译辅助声明。两个定理都只使用 `propext`、`Classical.choice` 和 `Quot.sound`。可用 `lake env lean Hamidoune.lean` 查看原始的公理报告。

## 题源

原题见 [《Kourovka Notebook》v46，第 135 页](https://arxiv.org/pdf/1401.0300v46#page=135)。[编辑部 2026 年 12 月版，第 144 页](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=144) 仍列出第 19.26 题，并注明交换群情形已证。背景见 [Dicks 和 Serra，2013](https://doi.org/10.1016/j.ejc.2013.05.015)。

Lean 检查了上面的形式命题。原题到形式化定义的转换仍值得独立核对。本文不主张文献优先权。
