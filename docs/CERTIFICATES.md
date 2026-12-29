# Using the certificates

## Make a decision

Run the following from the repository root. Prices are exact. Quoting keeps the JSON array together in a shell.

```sh
python3 -B code/play.py data/b4-D6.json 1 1 '["0","1/2"]' 3 6 fill 1
```

The third offer is exactly half the chosen quintic root. State 2 accepts at equality and moves to state 4. The next price of 3 is too low.

```text
decision state stock
take 1 3
take 2 2
take 4 1
pass 4 1
take 6 0
fill 8 1
pass 8 1
```

[play.py](../code/play.py) loads a checked immutable `Program`. Start at index zero. Given a state and an event, `step` returns the decision and next index. Only the latter needs to persist. Use `fill` for **one** unit, including surplus refills. Use one event per input line to stream prices. A command-line list is just a convenient test driver. The separate diagnostic `Policy` class in [certificate.py](../code/certificate.py) can track revenue and cache arithmetic. It is not used as a physical five-bit implementation.

## Read a file

* `B` is the positive integer capacity, `D` the upper price and `a` the guaranteed factor. The starting stock is `B` for both players.
* Rational values are integers or rational strings. For algebraic tables, `field.polynomial` lists coefficients **from constant to leading**. The open `field.interval` isolates a sign-changing real root $u$. A value array `[c0,c1,...]` means $\sum c_i u^i$. The empty array denotes zero. In the distributed inverse examples `target` names the intended factor and `a` is the generator. Use fractional strings instead of binary floating-point numbers.
* `nodes` is an array indexed from zero. At state `i`, `n` is stock, `t` the threshold, `up` the refill destination and `down` the purchase destination at positive stock. Empty states refuse all offers. With stock, accept exactly when $p\ge t$. Every refusal keeps the index. No comparator action is an input.
* `P` is a proof row of length $B+1$, indexed by comparator stock. The verifier checks nonnegativity, differences and the existence of common successors as in paper (4). The row is dispensable at execution time. All seven files use the original price units with minimum 1, including the five-unit table printed in integer units in the paper.

## Check performance

```sh
python3 -B code/certificate.py data/b4-D6.json data/b5-a5.json
python3 -B code/reverse.py data/b4-D6.json data/b5-a5.json
python3 -B code/adversary.py --check trials/b2-D6.json
```

The reverse verifier also runs as a single copied script with named files. It accepts the supplied reduced representations. Its nonlinear branch checks positivity of shifted nonconstant coefficients up to zeros, brackets the named factor, and refines 160 times with rational bisection. A vector reduced to zero proves equality. If interval bounds do not certify the sign of another vector, it refuses to certify. The more general first checker uses root counts and gcds. A positive performance check alone cannot exclude better policies. See [verification scope](VERIFICATION.md).

| Input table | States | Reachable state and comparator pairs | How the file is regenerated |
|---|---:|---:|---|
| [B=2, D=5](../data/b2-D5.json) | 4 | 11 | Inverse search |
| [B=3, D=3](../data/b3-D3.json) | 6 | 20 | Inverse search |
| [B=3, D=5](../data/b3-D5.json) | 8 | 29 | Inverse search |
| [B=4, D=6](../data/b4-D6.json) | 14 | 63 | Inverse search and two simplified row entries |
| [B=4, a=3/2](../data/b4-a3over2.json) | 5 | 15 | Explicit greedy certificate |
| [B=4, a=4](../data/b4-a4.json) | 12 | 55 | Earlier fixed policy, recomputed continuation rows and three selected slack coordinates |
| [B=5, a=5](../data/b5-a5.json) | 22 | 125 | Integer feasibility search on the sufficient template in [compact.py](../code/compact.py) |

[regenerate.py](../code/regenerate.py) can run without any existing data files. The template and display conventions explain why byte reproduction is a stricter test than reaching the same endpoint. The unrestricted necessary relaxations are exercised separately. In particular a larger verified table for factor 5 does not contradict the supplied 22-state upper bound. Failure of a sufficient template gives no lower bound.

The negative file [trials/b2-D6.json](../trials/b2-D6.json) is a decision tree for capacity two, factor four, span six. A bid has one branch per legal online action. A fill has one continuation. Each stop admits a complete legal comparator plan with a strictly positive excess. This finite tree has six leaves, maximum depth eight and minimum gap $1/4$.
