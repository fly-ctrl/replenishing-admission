# Lean 4 proof map

Start with the [chronological definition](Admission/Protocol.lean) and its equivalence with [Model.lean](Admission/Model.lean). [Admission.lean](Admission.lean) imports every proof. Names below are in `Admission.Game` unless otherwise indicated. [Audit.lean](Audit.lean) prints the main statements and enumerates dependencies. See the [manuscript](../output/pdf/admission.pdf) and [verification scope](../docs/VERIFICATION.md).

## Rebuild

The reference run uses Lean **4.33.1**, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The version and revision are pinned by [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). No compiled Lean files are distributed.

With the pinned distribution, `leanchecker` on `PATH` and the corresponding compiled Mathlib and package directories on `LEAN_PATH`, run from this directory.

```sh
python3 -B ../code/verify_lean.py --fresh --audit ../tmp/dependencies.txt
```

Alternatively, with Lake, elan and access to the public dependencies, use the [pinned manifest](lake-manifest.json). Provisioning and a first build can download packages and caches.

```sh
lake exe cache get
lake build Admission
lake env python3 -B ../code/verify_lean.py --fresh --audit ../tmp/dependencies.txt
```

The reference tests used local copies of pinned dependencies. The verifier itself needs no network. It checks the Lean version. For manually supplied libraries check the Mathlib revision separately. It removes paths containing prior `Admission` objects, builds in an empty temporary directory with warnings as errors, checks import coverage, audits declarations and runs `leanchecker -v Admission`. With `--fresh` it also runs `leanchecker -v --fresh Admission` to replay the import closure. The latter can take several minutes. `--compile-only` is a development option. Ordinary Lake builds omit the separate declaration audit and replays.

## Match to the physical model

* `Game` contains a positive natural capacity and real span and factor at least 1. `Event` exposes only offers and fills. `Step` annotates each offer with one comparator bit. The bit may depend on the whole stream. A request to spend at stock zero has no effect. Both revenue functions process lists in chronological order.
* `Policy` takes a public past, most recent event first, and the current price. `after` prepends a fixed public decision context to the future computation by appending its event to the reverse history. No hidden bit is copied. For deterministic rules own past choices and balance can be reconstructed from this input.
* `Competitive` quantifies over **all finite lists** with legal prices. Both stocks start at capacity and saturate separately. There is no division or additive constant. `Achievable` puts the existential policy outside this quantifier. The auxiliary `Bounds` quantifies over all possible comparator stocks inside the scope of the same policy.
* `Row` is a function on naturals, used only on columns 0 through the capacity. `Live` intersects the finite-depth tests `Ok`. `Root` tests a zero row at full stock. The refill operation `topup P x = P (x-1)` uses natural subtraction. Necessity uses comparator monotonicity at zero, while soundness requires increasing certificate rows for the overflow column.
* `Machine` has one cut per state, equality accepted at positive stock, a single purchase destination, a refill destination and stationary refusals. `ProofRows` includes the physical tests and common destination inequalities. `Device` permits arbitrary real-price decisions and transitions even after refusal. `Lawful` requires the change in the stock label to be physical. `Fits k` counts the entire state, including stock, with at most $2^k$ possibilities. No external clock or free balance is provided.

## Theorems and routes through the files

| Result | Formal entry points | Source and scope |
|---|---|---|
| Chronological public history and separate comparator bits | `Admission.Protocol.paper_iff`, `paper_to_machine`, `paper_to_table` in that namespace | [Protocol](Admission/Protocol.lean). Every annotated list splits into a public list and one bit per offer. Reversing the history changes representation only. |
| Closed finite-horizon tests and normalization | `horizon_iff`, `Live.normalize` | [Safety](Admission/Safety.lean), [Necessity](Admission/Necessity.lean), [Edges](Admission/Edges.lean), [Flood](Admission/Flood.lean), [Threshold](Admission/Threshold.lean). The Lean proof uses a positive uniform coordinate slack to express closure. |
| Least costs and restart rows | `Root.attain`, `Root.anchor_live`, `Live.dominates` | [Cost](Admission/Cost.lean), [Anchor](Admission/Anchor.lean). The low-price chain is separate. |
| Contraction and scale | `Normal.contract`, `Root.no_refill`, `Root.scale_bound` | [Contraction](Admission/Contraction.lean), [Scale](Admission/Scale.lean). Includes the degenerate price interval. |
| Monotone prices, discrete convexity and common purchases | `Root.mark_mono_step`, `Root.convex`, `Root.spine_buy` | [Monotone](Admission/Monotone.lean), [Spine](Admission/Spine.lean). |
| Explicit bound, all prefix earnings, both directions | `finite_thresholds`, `finite_table_iff`, `history_to_finite` | [Rank](Admission/Rank.lean), [Budget](Admission/Budget.lean), [Table](Admission/Table.lean), [Assemble](Admission/Assemble.lean), [Machine](Admission/Machine.lean), [Equivalence](Admission/Equivalence.lean). The formal expansion can normalize a root again. The separate spine theorem supports the direct links used in the implementation. |
| Finite rational attack and two limits | `obstruction`, `budget_iff`, `supply_tests`, `supply_limits` | [Obstruction](Admission/Obstruction.lean), [Budgets](Admission/Budgets.lean). A tree follows the actual online decision. The auxiliary witness may start at any smaller comparator stock. `offline_mono` then gives the full-stock inequality. The count is total unit events or maximal nonempty runs. |
| Existence and frontier estimates | `optimum_isLeast`, `endpoint_isGreatest`, `factor_iff`, `span_iff`, `factor_le`, `endpoint_ge`, `optimal_at_endpoint`, `optimal_finite` | [Transfer](Admission/Transfer.lean), [Optimal](Admission/Optimal.lean), [Frontier](Admission/Frontier.lean). Uses finite-depth error transfer. |
| Rational spans, algebraic optima and coefficients | `rational_span`, `algebraic_optimum`, `Achievable.field_table` | [Sensitivity](Admission/Sensitivity.lean), [Regular](Admission/Regular.lean), [Atoms](Admission/Atoms.lean), [Adjust](Admission/Adjust.lean), [Arithmetic](Admission/Arithmetic.lean), [Field](Admission/Field.lean). A pivot proof handles a simultaneous weak order of all relevant entries and sums. |
| Finite rational pieces | `finite_tests`, `piecewise_rational` | [Eliminate](Admission/Eliminate.lean), [Region](Admission/Region.lean), [Cells](Admission/Cells.lean), [Piecewise](Admission/Piecewise.lean). One quotient with nonzero denominator works on an entire realized sign pattern of finitely many rational polynomials, including equalities. Intervals can be cut at their real roots as in the paper. |
| Degree and exact threshold dimension | `ProofRows.degree_of_span`, `degree_bound`, `exact_price_rank` | [PriceSpan](Admission/PriceSpan.lean), [DegreeBound](Admission/DegreeBound.lean), [PriceRank](Admission/PriceRank.lean). The lower bound applies to every finite optimal certificate even if the number of states is unrestricted. The formal proof clears the determinant in the linear deformation. The reverse direction takes a basis of the simple field extension. |
| Actual dimension of the price span | `ProofRows.degree_le_dimension`, `attained_dimension` | [Dimension](Admission/Dimension.lean). Uses `Module.finrank` directly. The attaining table is within the capacity bound. |
| Four-unit quintic | `Four.Solution.witness`, `Four.four_exact`, `Four.degree_five` | [Turnover](Admission/Turnover.lean), [QuinticBound](Admission/QuinticBound.lean), [QuinticRoot](Admission/QuinticRoot.lean), [QuinticRing](Admission/QuinticRing.lean), [QuinticCheck](Admission/QuinticCheck.lean), [QuinticTable](Admission/QuinticTable.lean), [QuinticExact](Admission/QuinticExact.lean), [QuinticDegree](Admission/QuinticDegree.lean). All 30 monic linear and quadratic divisors are excluded modulo 5. |
| Five-unit endpoint | `five_witness`, `five_iff`, `five_price_iff` | [Turnover](Admission/Turnover.lean), [FiveBound](Admission/FiveBound.lean), [IntegerTable](Admission/IntegerTable.lean), [FiveTable](Admission/FiveTable.lean), [FiveExact](Admission/FiveExact.lean). Exact integer table scaled by 70577. |
| Bit-tight memory | `five_states`, `five_device`, `five_bits` | [Device](Admission/Device.lean), [Compact](Admission/Compact.lean), [Cuts](Admission/Cuts.lean), [FiveForced](Admission/FiveForced.lean), [FiveLoop](Admission/FiveLoop.lean), [FiveNodes](Admission/FiveNodes.lean), [FiveBits](Admission/FiveBits.lean). Lower bound 17, physical upper bound 22. |

## Trust and limits

The reference build covers **58 modules, 5,629 source lines, 1,649 module entries and 1,644 distinct declaration names**. Totals include generated declarations and exclude the diagnostic [Audit.lean](Audit.lean), imported by no theorem. Five equation lemma names occur in two sibling modules each. The verifier checks the corresponding module entries again in separate import environments. Transitive axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. Kernel replay uses the same Lean distribution. Trust remains in the definitions, Lean kernel and toolchain, and interpretation of Mathlib. No solver or native decision procedure supplies a proof. Python regenerates the two Lean table files for a separate byte comparison.

The formalization proves existence and arithmetic properties. It does not extract an executable optimizer, verify Python or the cost of root isolation, certify the bit-operation analysis, verify literature claims or mechanize the older asymptotic and single-batch papers. Memory bits measure information retained across events. Exact real comparison, machine encoding and storage of constants are separate issues.
