# The minimum size of sets with no unique sums

[Download the paper on Zenodo](https://zenodo.org/records/25440649) · **DOI** [10.5281/zenodo.25440649](https://doi.org/10.5281/zenodo.25440649)

**Zecheng Li**<br>
China University of Geosciences (Beijing)<br>
[li_zecheng@email.cugb.edu.cn](mailto:li_zecheng@email.cugb.edu.cn)

This repository contains the Lean 4 formalization of the paper's solution to **Green's Problem 27**. It covers Theorem 1.1, Theorem 8.1, and Corollary 8.2.

[Reproduce the verification](#reproduce-the-verification) · [Main theorems](Green27/Main.lean) · [Lean entry point](Green27.lean) · [Axiom audit](Audit.lean)

## Main result

A set $A$ has **no unique sums** if every element of $A+A$ has at least two distinct unordered representations as a sum of two elements of $A$. Repeated summands are allowed. Two representations that differ only in the order of the summands count as one.

For an odd prime $p$, let $m(p)$ be the minimum size of such a set in $\mathbb{F}_p$ with at least two elements. Theorem 1.1 gives absolute constants $c,C>0$ such that, for every odd prime $p$,

$$
c(\log p)^2 \le m(p) \le C(\log p)^2.
$$

More generally, if $G$ is a nontrivial finite abelian group of odd order and $P$ is the least prime divisor of its order, then $m(G)=\Theta((\log P)^2)$. The constants are uniform over all such groups. The optimal leading constant for general sets remains open.

## Reproduce the verification

The project uses **Lean v4.35.0** and **Mathlib v4.35.0**. The [toolchain file](lean-toolchain) selects Lean, the [Lake configuration](lakefile.toml) specifies the Mathlib release, and the [manifest](lake-manifest.json) pins the dependency revisions.

### 1. Set up the project

Install Git and [Lean](https://lean-lang.org/install/) with the `elan` toolchain manager. For a fresh checkout, run

```sh
git clone https://github.com/lang1lang1/Green-Problem-27.git
cd Green-Problem-27
lean --version
lake exe cache get
```

The Lean version should be `4.35.0`. The optional `lake exe cache get` command fetches precompiled Mathlib files to reduce build time. If you already have the checkout and its compiled dependencies, skip this step and run the commands below from the repository root, where `lakefile.toml` is located.

### 2. Build the proofs and inspect the axioms

```sh
lake --no-cache build
lake --no-cache env lean Audit.lean
```

The build checks the modules imported by [`Green27.lean`](Green27.lean) and should finish with `Build completed successfully`. [`Audit.lean`](Audit.lean) prints the definitions, theorem statements, and axiom dependencies. Two lines to look for are

```text
Green27.green_27 : realMinimum =Θ[primesAtTop] fun p => Real.log ↑p ^ 2
'Green27.green_27' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All 12 declarations audited with `#print axioms` depend only on `propext`, `Classical.choice`, and `Quot.sound`. An occurrence of `sorryAx` would indicate an incomplete proof.

### 3. Replay the main declarations in the Lean kernel

```sh
lake --no-cache env leanchecker --verbose Green27.Main Green27.Order Green27.Equivalence Green27.SeedTheorem
```

`leanchecker` loads each module's imports and replays the declarations of the four named modules. A successful run lists the modules and exits with status `0`.

## Theorems and definitions

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.1 | [`Green27.prime_order`](Green27/Main.lean) | Two-sided bounds for every odd prime |
| Theorem 1.1 | [`Green27.group_order`](Green27/Main.lean) | Uniform bounds for nontrivial finite abelian groups of odd order |
| Order of growth | [`Green27.green_27`](Green27/Order.lean) | The $\Theta$ statement along the primes |
| Theorem 8.1 | [`Green27.seed_theorem`](Green27/SeedTheorem.lean) | Bounds for the minimum seed size and sumset size for $b\ge 2$ and primes $p>\max(3,b)$ |
| Corollary 8.2 | [`Green27.ternary_corollary`](Green27/SeedTheorem.lean) | An upper bound for odd primes and a matching leading term within the ternary construction for $p>3$ |
| Smallest odd prime | [`Green27.prime_three`](Green27/Equivalence.lean) | $m(3)=M_3(3)=3$ |

[`NoUniqueSums`](Green27/Basic.lean) expresses the unordered-pair condition directly. [`minimum`](Green27/Extremal.lean) takes the infimum of the admissible cardinalities in the natural numbers. The lemmas `group_spec` and `prime_spec` show that the minima are attained. [`realMinimum_eq`](Green27/Order.lean) identifies the real infimum with the same minimum for every odd prime.

[`Equivalence.lean`](Green27/Equivalence.lean) counts ordered representations by functions `Fin b → A`. For nonempty $A$, the quantity $\nu_b(A)$ is the minimum number of ordered representations of a sum in $bA$. In a finite abelian group of odd order, `noUniqueSums_iff_nu` proves that $A$ has no unique sums exactly when $\nu_2(A)\ge 3$. For a nonempty set $B\subseteq\mathbb{F}_p$, the seed condition is $\nu_b(B)\ge 2$. Among sets satisfying this condition, $s_b(p)$ minimizes $|B|$ and $M_b(p)$ minimizes $|B+B|$. The declarations `minimum_eq_ordered`, `seedMin_eq_ordered`, and `sumsetMin_eq_ordered` identify the corresponding minima.

For $T=\log_3 p$, the formal version of Corollary 8.2 gives the explicit bound

$$
m(p)\le M_3(p)\le \tfrac12 T^2+2T\sqrt{T}+2000T.
$$

For $p>3$, every nonempty weakly ternary-balanced set $B\subseteq\mathbb{F}_p$ satisfies $|B+B|\ge (T+1)(T+2)/2$. Together these bounds determine the leading term of $M_3(p)$.

## Guide to the proof

[`hasTraces`](Green27/Main.lean) constructs the data used in the lower bound. [`group_order_of_traces`](Green27/Bridge.lean) converts those data into bounds for the minimum. [Theorem 1.1](Green27/Main.lean) then follows for groups and primes.

| Section | Main steps |
| --- | --- |
| 2 | [Canonical representations](Green27/Canonical.lean), [reduction to sumset growth](Green27/Reduction.lean), [choice of length](Green27/Scale.lean), [rectangles](Green27/Rectangle.lean), and [table preparation](Green27/FirstList.lean) |
| 3 | [Stationary walks](Green27/Walk.lean), [iterated covering](Green27/Plant.lean), and [frequent differences](Green27/Frequency.lean) |
| 4 | [Conditional mutual information](Green27/EntropyOutput.lean), [partner paths](Green27/EntropyExperiment.lean), [signed sumsets](Green27/EntropySigned.lean), and [entropy estimates](Green27/EntropyStage.lean) |
| 5 | [Initial grouping](Green27/Connection.lean), [simultaneous sampling](Green27/GroupingSample.lean), [mixed outputs](Green27/GroupingMixed.lean), and [the resulting partition](Green27/GroupingBuild.lean) |
| 6 | [One elimination round](Green27/DeferredUpdate.lean), [six phases and descending levels](Green27/DeferredAll.lean), [final representations](Green27/DeferredTrace.lean), and [coefficient bounds](Green27/Lengths.lean) |
| 7 | [Substitution across levels](Green27/Summation.lean), [finite sums](Green27/Ledger.lean), [dyadic tails](Green27/Dyadic.lean), and [the lower bound](Green27/Complete.lean) |
| 8 | [Progressions](Green27/Progressions.lean), [ternary transfer](Green27/Ternary.lean), [weighted clique counts](Green27/Clique.lean), and [explicit bounds](Green27/SeedTheorem.lean) |

### Details of the formalization

Write $n=|A|$ and $K=\lceil\sqrt n\rceil$. The paper invokes Lev's rectification theorem when $\log P>2K$. The [Lean proof of the rectangle lemma](Green27/Rectangle.lean) uses cyclic coordinates, the pigeonhole principle, and repeated maximization when $\log P>4K$. In the complementary range, $\log P\le 4K\le 8\sqrt n$ gives the required estimate directly.

The paper bounds coefficient growth in one round by a factor of five. Lean uses the weaker factor of nine, which still yields a polynomial degree independent of the frequency cutoff. The formal sampling probability is $1/\lceil n^{0.15}\rceil$. In the dense case the proof retains a fixed number of partners in each common neighborhood. See [`Parameters.lean`](Green27/Parameters.lean) and [`RoundBudget.lean`](Green27/RoundBudget.lean) for the estimates.

## Comparison with earlier work

[`Comparison.lean`](Green27/Comparison.lean) relates the unordered-pair definition to the two-element multiset formulation used by Xinjie He and checks the earlier lower bound of order $(\log p/\log\log p)^2$. The main proof is independent of this module. To build it separately, run

```sh
lake --no-cache build Green27.Comparison
```

The adapted `NUSLean` sources are distributed under the Apache License 2.0. The [notice](NUSLean/NOTICE) identifies the upstream revision and the changes for Lean v4.35.0. See the [license](NUSLean/LICENSE) for the terms.
