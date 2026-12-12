# Kourovka 19.26 · Hamidoune's inequality for arbitrary groups

[中文](README.md) · **English** · [Bilingual proof, English on pages 5–8](docs/Kourovka-19-26.pdf) · [TeX source](docs/Kourovka-19-26.tex)

**The answer is yes.** The ambient group $G$ may be infinite and nonabelian. The sets $A,B\subseteq G$ are finite and have at least two elements each.

## Statement

Write $D=A\cdot_2 B$ for the set of products admitting at least two different representations by ordered pairs in $A\times B$. Let $k(D)$ be the maximum of 2 and the sizes of all left cosets contained in $D$. Then

$$
|A|+|B|-\frac{|AB|}{2}-\frac{|D|}{2}\le k(D).
$$

The theorem `K1926.hamidoune` in [Hamidoune.lean](Hamidoune.lean) states this inequality over the rationals. Its integer counterpart `K1926.kourovka_19_26` clears both denominators by multiplying by two.

```lean
theorem hamidoune (A B : Finset G) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    (A.card : ℚ) + B.card - (products A B).card / 2 - (doubles A B).card / 2
      ≤ (cap (doubles A B) : ℚ)
```

- `products` collects all products. The predicate `Twice` requires distinct ordered pairs. The set `doubles` consists of the products satisfying this predicate.
- In [Coset.lean](Hamidoune/Coset.lean), `IsLeftCoset` expresses $C=gH$ by $x\in C\iff g^{-1}x\in H$. The set `sizes` considers all subsets of $D$ and includes 2. Its maximum `cap` is defined even for empty $D$.

## How the proof works

Take $P=A$ and $Q=B^{-1}$. Put $pq^{-1}$ at position $(p,q)$ of a table and let $E$ count the positions whose labels lie outside $D$. These positions carry distinct labels in the original table, so $E=|AB|-|D|$. It suffices to bound the score $F=2(|P|+|Q|)-E$ by $2(|D|+k(D))$.

| Argument | Lean modules |
|---|---|
| Temporarily allow repeated labels among misses. Optimize the score, translate the table and use unions and intersections to show that the smaller side of an optimal table is a coset. | [Rectangle](Hamidoune/Rectangle.lean) · [Extremal](Hamidoune/Extremal.lean) · [Stability](Hamidoune/Stability.lean) |
| An excess over the desired bound produces a large coset with exactly one element outside $D$. | [Near](Hamidoune/Near.lean) |
| Return to the original table. The exceptional element occurs at most once, which bounds the size of the inner rectangle. | [Slice](Hamidoune/Slice.lean) |
| Add the estimates on the two off-diagonal rectangles when both are nonempty. When one is empty, count misses in two rows or two columns. | [Sharp](Hamidoune/Sharp.lean) |

## Verification

With elan installed, run the following commands from the repository root. The project pins Lean 4.19.0 and mathlib v4.19.0. Fetching missing dependencies requires network access.

```sh
lake exe cache get
lake build
lake env lean --run Audit.lean
```

[Audit.lean](Audit.lean) replays the project declarations in an environment initialized with external dependencies alone and checks the axioms of both main theorems. The local verification used a fresh project build directory with cached mathlib dependencies. The kernel replayed 198 declarations from 9 modules. Lean's replay rules excluded 36 compiler helpers. Each theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. Run `lake env lean Hamidoune.lean` to see the original axiom reports.

## Sources

See [The Kourovka Notebook v46, page 135](https://arxiv.org/pdf/1401.0300v46#page=135). The [December 2026 edition, page 144](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=144) still lists Problem 19.26 and records the abelian case. For background see [Dicks and Serra, 2013](https://doi.org/10.1016/j.ejc.2013.05.015).

Lean verifies the formal statement above. The correspondence between the published question and these definitions merits independent review. This repository makes no claim of publication priority.
