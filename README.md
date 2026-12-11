# Niskanen's Bureau in Lean 4

This repository contains a machine-checked formalization of the model in William A. Niskanen, "The Peculiar Economics of Bureaucracy," *American Economic Review* 58(2), 1968, pp. 293–305. It accompanies the paper "Peculiar, and Mostly Right: A Machine-Checked Reading of Niskanen's Bureau" by Asem Abdelfattah.

The formalization is one file, [`MathEcon/Niskanen.lean`](MathEcon/Niskanen.lean). It has 114 theorems in about 1,900 lines. Lean checks every step of every proof. Each theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`), so no proof contains an unproved step.

## What the file proves

- A budget-maximizing bureau that can afford the efficient output produces at least that output. The result assumes nothing about the shape of the value function.
- In the linear model, the exact outputs of a competitive industry, a monopoly, and a bureau, and the conditions under which the bureau produces more than, and at most twice, the competitive output.
- All fifty figures in Table 1 of the article. One printed figure differs from the exact value in the last digit.
- Twelve of the article's statements about the bureau, most of them on how its output and budget respond to changes in demand and cost (Table 3 of the paper). Nine hold in the case for which the article makes them.
- Three statements that need a condition the article does not give:
  - A bureau leaves less total surplus than a monopoly only if its output is more than one and a half times the competitive output.
  - The output of a budget-constrained bureau grows by more than a shift in demand only if demand falls more than twice as steeply as the factor supply price rises (`2d < b`).
  - A budget-constrained bureau produces at most twice the competitive output only if unit cost does not fall.

The comment at the top of the file describes its seven parts. Page numbers in the file refer to the 1968 article.

## Where the paper's results are proved

All theorem names are in the namespace `Niskanen`.

| In the paper | Theorems in the file |
|---|---|
| Proposition 1 | `efficient_le_niskanen_of_affordable` |
| Proposition 2 | `efficient_iff`, `bureau_budget_constrained_iff`, `bureau_demand_constrained_iff`, `bureau_ratio`, `bureau_oversupply` |
| Proposition 3 | `surplus_loss_eq`, `surplus_lt_iff_farther` |
| Proposition 4 | `monopoly_half_competitive`, `surplus_lt_monopoly_iff`, `bureau_surplus_lt_monopoly_iff`, `bureau_surplus_eq_monopoly_iff`, `monopoly_surplus_lt_bureau_iff`, `bureau_surplus_lt_monopoly_demand_iff` |
| Proposition 5 | `allOrNothing_monopoly_iff`, `allOrNothing_between`, `monopoly_surplus_lt_allOrNothing`, `bureau_twice_allOrNothing`, `bureau_surplus_lt_allOrNothing_iff`, `bureau_surplus_eq_allOrNothing_iff`, `allOrNothing_surplus_lt_bureau_iff`, `bureau_surplus_lt_allOrNothing_demand` |
| Proposition 6 | `demand_shift_exceeds_iff` |
| Proposition 7 | `bureau_oversupply`, `bureau_more_than_twice_of_falling_cost` |
| Table 1 | the eleven theorems whose names begin with `table1_` |
| Table 2 | `steepCost_example` |
| Section 6, the article's Figure 5 | `figure5_bureau_beats_monopoly`, `figure5_steep_example` |
| Section 6, slack used up | `wastedSlack_example`, `bureau_wasted_slack_lt_monopoly` |
| Section 9, the discretionary budget | `allOrNothing_lt_competitive` |
| Table 3 | the theorems named in its third column |

## Checking the proofs yourself

You need [elan](https://github.com/leanprover/elan), which installs the version of Lean that this project names. Then, from the top folder of the repository:

```bash
lake exe cache get
```

```bash
lake build
```

```bash
lake env lean scripts/CheckAxioms.lean
```

The first command downloads a compiled copy of Mathlib, Lean's mathematical library, so that you do not have to compile it yourself. The second checks every proof in the file. The third confirms that every theorem uses only the three standard axioms; it reports the number of theorems it checked and stops with an error if any theorem uses another axiom.

The project uses Lean 4 version 4.37.0-rc2, a release candidate, and Mathlib at tag v4.37.0-rc2 (commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`). `lean-toolchain` and `lake-manifest.json` pin both, so the commands above use exactly these versions.

## How the file was written

The author wrote the formalization with an AI assistant, Claude (Anthropic), which drafted most of the proofs under the author's direction. Lean rejects an invalid proof whatever its source, so the validity of the proofs does not depend on who drafted them. The definitions and theorem statements, which decide what the theorems say about Niskanen's model, are the author's responsibility.

## Citing

The formalization is archived at Zenodo. Version 1.0.0, the version the paper cites, has the DOI [10.5281/zenodo.25098818](https://doi.org/10.5281/zenodo.25098818); the DOI [10.5281/zenodo.25098817](https://doi.org/10.5281/zenodo.25098817) always resolves to the latest version.

To cite the formalization, use the details in [`CITATION.cff`](CITATION.cff). To cite the results, cite the paper.

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
