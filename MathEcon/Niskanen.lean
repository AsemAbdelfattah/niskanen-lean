module

public import Mathlib

/-!
# Niskanen's budget-maximizing bureau

A formalization of the static model in W. A. Niskanen, "The Peculiar Economics of
Bureaucracy", *American Economic Review* 58(2), 1968, pp. 293–305.
Page numbers below refer to that article.

A bureau exchanges a total output `Q` for a total budget, an all-or-nothing offer, so it
can ask for the whole value `B Q` that consumers place on the output (p. 294). It picks
the output that brings the largest budget, subject to the budget covering its minimum
total cost (p. 293).

Two cost functions appear. What the bureau **spends** enters its budget constraint. What
the output **costs in resources** enters the efficiency benchmark. They differ when the
bureau's own demand bids up factor prices: the bureau pays the higher price on every unit,
and the difference is income to factor owners ("factor surplus"), a transfer and not a use
of resources. With constant unit cost the two coincide.

* Part 1 (general): a budget-maximizing bureau never produces less than the efficient
  output, with no assumption on the shape of the value function.
* Part 2 (linear model, pp. 294–298): marginal value `a - b Q`, factor supply price
  `c + d Q`. Exact outputs for a competitive industry, a monopoly and a bureau, each
  either paying a uniform factor price or paying each factor only its supply price; the
  "twice" results; when unit cost does not fall, the bureau's output is always more
  than, and at most twice, the competitive output; and the exact condition under which
  a bureau leaves less total surplus than a monopoly.
* Part 3: every figure in the article's Table 1 (p. 297).
* Part 4 (Section IV, pp. 298–303): how output and budget respond to shifts in demand
  and cost, and to changes in their slopes.
* Part 5: the output curves of Figures 2 to 5, and falling unit cost (`d < 0`).
* Part 6: a check on Table 3 of Miller and Moe (1983), a later article that the
  accompanying paper cites.
* Part 7: the bureau against a monopoly, in more detail. Why the condition of Part 2
  holds, the boundary case, a monopolist with the bureau's own all-or-nothing offer, who
  gains from the substitution, an example of wasted slack, and an example showing that
  the general result of Part 1 needs its affordability assumption.

Three statements in the article hold only under a condition that the proofs make explicit.
A bureau leaves less total surplus than a monopoly only if its output is more than one and
a half times the competitive output (`surplus_lt_monopoly_iff`). For a bureau whose budget
constraint binds, output grows by more than a demand shift only if `2d < b`
(`demand_shift_exceeds_iff`), and output is at most twice the competitive output only if
unit cost does not fall (`bureau_more_than_twice_of_falling_cost`). One printed figure in
Table 1 differs from the exact value in the last digit
(`table1_discriminating_monopoly_figures`).

Not covered: the 1971 book *Bureaucracy and Representative Government*, and Niskanen's
later replacement of budget maximization by maximization of the discretionary budget.
Part 7 gives only the output that the discretionary budget implies
(`allOrNothing_monopoly_iff`), because a monopolist with the all-or-nothing offer solves
the same problem.
-/

@[expose] public section

namespace Niskanen

/-! ## The model -/

/-- `Q` is an **efficient output** for total value `B` and resource cost `S`: among all
nonnegative outputs it gives the largest net value `B - S`. The article calls this the
Pareto-optimal level. -/
def IsEfficient (B S : ℝ → ℝ) (Q : ℝ) : Prop :=
  0 ≤ Q ∧ ∀ Q', 0 ≤ Q' → B Q' - S Q' ≤ B Q - S Q

/-- `Q` is a **Niskanen output** for total value `B` and bureau spending `C`: the budget
is the whole value `B Q`, it covers the bureau's spending `C Q`, and no other output whose
value covers its spending brings a larger budget (p. 293). -/
def IsNiskanenOutput (B C : ℝ → ℝ) (Q : ℝ) : Prop :=
  0 ≤ Q ∧ C Q ≤ B Q ∧ ∀ Q', 0 ≤ Q' → C Q' ≤ B Q' → B Q' ≤ B Q

/-- `Q` is a **monopoly output** for revenue `R` and spending `C`: among all nonnegative
outputs it gives the largest profit `R - C`. -/
def IsMonopolyOutput (R C : ℝ → ℝ) (Q : ℝ) : Prop :=
  0 ≤ Q ∧ ∀ Q', 0 ≤ Q' → R Q' - C Q' ≤ R Q - C Q

/-! ## Part 1: the general result -/

/-- **A budget-maximizing bureau never produces less than the efficient output.**

Assumptions: more output always uses strictly more resources (`hS`), and the bureau could
afford the efficient output (`hafford`). Nothing is assumed about the shape of the value
function `B` or of the bureau's spending `C`. -/
theorem efficient_le_niskanen_of_affordable (B S C : ℝ → ℝ)
    (hS : StrictMonoOn S (Set.Ici 0)) {Qe Qn : ℝ}
    (he : IsEfficient B S Qe) (hn : IsNiskanenOutput B C Qn) (hafford : C Qe ≤ B Qe) :
    Qe ≤ Qn := by
  obtain ⟨he0, heopt⟩ := he
  obtain ⟨hn0, -, hnopt⟩ := hn
  by_contra hlt
  push Not at hlt
  -- The bureau could afford the efficient output, so its budget is at least as large.
  have hB : B Qe ≤ B Qn := hnopt Qe he0 hafford
  -- Producing less uses strictly fewer resources.
  have hSl : S Qn < S Qe := hS hn0 he0 hlt
  -- Then the bureau's output would beat the efficient one on net value: impossible.
  have := heopt Qn hn0
  linarith

/-- The same result when the bureau's spending is the resource cost. Affordability then
follows from producing nothing leaving no deficit (`h0`). -/
theorem efficient_le_niskanen (B C : ℝ → ℝ)
    (hC : StrictMonoOn C (Set.Ici 0)) (h0 : C 0 ≤ B 0)
    {Qe Qn : ℝ} (he : IsEfficient B C Qe) (hn : IsNiskanenOutput B C Qn) :
    Qe ≤ Qn := by
  refine efficient_le_niskanen_of_affordable B C C hC he hn ?_
  have := he.2 0 le_rfl
  linarith

/-! ## Part 2: the linear model -/

/-- Marginal value of output to consumers, `V = a - b Q` (p. 294). -/
def marginalValue (a b : ℝ) (Q : ℝ) : ℝ := a - b * Q

/-- Total value of output `Q`: `B = a Q - (b/2) Q²` (p. 294). This is the budget the
bureau can obtain for `Q`. -/
noncomputable def totalValue (a b : ℝ) (Q : ℝ) : ℝ := a * Q - b * Q ^ 2 / 2

/-- The factors' supply price, `c + d Q`. It is the unit cost to a buyer who pays every
unit the same price, the marginal cost to a buyer who pays each factor only its own supply
price, and the supply function of a competitive industry (p. 294 n. 4, p. 297 n. 5). -/
def supplyPrice (c d : ℝ) (Q : ℝ) : ℝ := c + d * Q

/-- A quadratic cost `c Q + e Q²`. -/
def quadCost (c e : ℝ) (Q : ℝ) : ℝ := c * Q + e * Q ^ 2

/-- What a buyer of factors at a uniform price spends: `TC = c Q + d Q²` (p. 295). -/
def outlay (c d : ℝ) : ℝ → ℝ := quadCost c d

/-- Marginal cost to a buyer of factors at a uniform price, `c + 2 d Q` (p. 294). -/
def marginalOutlay (c d : ℝ) (Q : ℝ) : ℝ := c + 2 * d * Q

/-- The resource cost of output `Q`: the supply price `c + d Q` added up over the units
produced, `c Q + (d/2) Q²`. It is also what a buyer spends who pays each factor only its
own supply price ("discriminates among factor suppliers", p. 297). -/
noncomputable def resourceCost (c d : ℝ) : ℝ → ℝ := quadCost c (d / 2)

/-- Revenue from selling `Q` at one price, the marginal value of the last unit. -/
def revenue (a b : ℝ) (Q : ℝ) : ℝ := marginalValue a b Q * Q

/-- Marginal revenue of a seller at one price, `a - 2 b Q`. -/
def marginalRevenue (a b : ℝ) (Q : ℝ) : ℝ := a - 2 * b * Q

/-! ### The total functions match the marginal functions -/

/-- Marginal value is the rate of change of total value. -/
theorem hasDerivAt_totalValue (a b Q : ℝ) :
    HasDerivAt (totalValue a b) (marginalValue a b Q) Q := by
  have h1 : HasDerivAt (fun x : ℝ => a * x) a Q := by
    simpa using (hasDerivAt_id Q).const_mul a
  have h2 : HasDerivAt (fun x : ℝ => b * x ^ 2 / 2) (b * Q) Q := by
    have h := ((hasDerivAt_pow 2 Q).const_mul b).div_const 2
    convert h using 1
    norm_num
    ring
  exact h1.sub h2

/-- The rate of change of a quadratic cost `c Q + e Q²` is `c + 2 e Q`. -/
theorem hasDerivAt_quadCost (c e Q : ℝ) :
    HasDerivAt (quadCost c e) (c + 2 * e * Q) Q := by
  have h1 : HasDerivAt (fun x : ℝ => c * x) c Q := by
    simpa using (hasDerivAt_id Q).const_mul c
  have h2 : HasDerivAt (fun x : ℝ => e * x ^ 2) (2 * e * Q) Q := by
    have h := (hasDerivAt_pow 2 Q).const_mul e
    convert h using 1
    norm_num
    ring
  exact h1.add h2

/-- `c + 2 d Q` is the marginal cost of a buyer at a uniform factor price (p. 294). -/
theorem hasDerivAt_outlay (c d Q : ℝ) :
    HasDerivAt (outlay c d) (marginalOutlay c d Q) Q :=
  hasDerivAt_quadCost c d Q

/-- The supply price is the rate of change of resource cost. -/
theorem hasDerivAt_resourceCost (c d Q : ℝ) :
    HasDerivAt (resourceCost c d) (supplyPrice c d Q) Q := by
  have h := hasDerivAt_quadCost c (d / 2) Q
  have h2 : c + 2 * (d / 2) * Q = supplyPrice c d Q := by
    simp only [supplyPrice]
    ring
  rw [h2] at h
  exact h

/-- The supply price is the unit cost of a buyer at a uniform factor price. -/
theorem outlay_eq (c d Q : ℝ) : outlay c d Q = supplyPrice c d Q * Q := by
  simp only [outlay, quadCost, supplyPrice]
  ring

/-- Factor surplus: what a buyer at a uniform factor price pays above resource cost. -/
theorem factor_surplus_eq (c d Q : ℝ) :
    outlay c d Q - resourceCost c d Q = d / 2 * Q ^ 2 := by
  simp only [outlay, resourceCost, quadCost]
  ring

/-- Revenue at one price `a Q - b Q²` is a total-value function with twice the slope. -/
theorem revenue_eq_totalValue (a b : ℝ) : revenue a b = totalValue a (2 * b) := by
  funext Q
  simp only [revenue, marginalValue, totalValue]
  ring

/-- Marginal revenue is the rate of change of revenue. -/
theorem hasDerivAt_revenue (a b Q : ℝ) :
    HasDerivAt (revenue a b) (marginalRevenue a b Q) Q := by
  rw [revenue_eq_totalValue]
  exact hasDerivAt_totalValue a (2 * b) Q

/-! ### Algebra used below -/

/-- If `x K` is positive and `K` is positive, so is `x`. -/
theorem pos_of_mul_pos_aux {x K : ℝ} (hK : 0 < K) (h : 0 < x * K) : 0 < x := by
  by_contra hx
  push Not at hx
  nlinarith [mul_nonneg (neg_nonneg.mpr hx) hK.le]

/-- If `x K` is nonnegative and `K` is positive, `x` is nonnegative. -/
theorem nonneg_of_mul_nonneg_aux {x K : ℝ} (hK : 0 < K) (h : 0 ≤ x * K) : 0 ≤ x := by
  by_contra hx
  push Not at hx
  nlinarith [mul_pos (neg_pos.mpr hx) hK]

/-- Completing the square: the gap between the peak of `x Q - k Q² / 2` (at `Q = x / k`)
and its value at any `Q` is `(k / 2) (Q - x / k)²`. -/
theorem quad_gap {x k : ℝ} (hk : 0 < k) (Q : ℝ) :
    (x * (x / k) - k * (x / k) ^ 2 / 2) - (x * Q - k * Q ^ 2 / 2)
      = k / 2 * (Q - x / k) ^ 2 := by
  have hk' : k ≠ 0 := hk.ne'
  field_simp
  ring

/-- For a nonnegative output, value covers a quadratic cost exactly when
`(b + 2e) Q ≤ 2 (a - c)`. -/
theorem affordable_iff {a b c e : ℝ} (hca : c < a) {Q : ℝ} (hQ : 0 ≤ Q) :
    quadCost c e Q ≤ totalValue a b Q ↔ (b + 2 * e) * Q ≤ 2 * (a - c) := by
  simp only [totalValue, quadCost]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hQpos : 0 < Q := by
      rcases hQ.lt_or_eq with h' | h'
      · exact h'
      · subst h'
        linarith
    nlinarith [mul_pos hQpos (sub_pos.mpr hlt)]
  · intro h
    nlinarith [mul_nonneg hQ (sub_nonneg.mpr h)]

/-- Total value rises with output up to the output where marginal value reaches zero. -/
theorem totalValue_lt_of_lt {a b Q₁ Q₂ : ℝ} (hb : 0 < b) (h : Q₁ < Q₂) (h₂ : b * Q₂ ≤ a) :
    totalValue a b Q₁ < totalValue a b Q₂ := by
  simp only [totalValue]
  nlinarith [mul_pos hb (mul_pos (sub_pos.mpr h) (sub_pos.mpr h)),
    mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h₂)]

/-! ### Outputs for a general quadratic cost -/

/-- Net value `totalValue - quadCost` is largest exactly at `(a - c) / (b + 2e)`. -/
theorem quadCost_efficient_iff {a b c e : ℝ} (hk : 0 < b + 2 * e) (hca : c < a) (Q : ℝ) :
    IsEfficient (totalValue a b) (quadCost c e) Q ↔ Q = (a - c) / (b + 2 * e) := by
  have hgap : ∀ Q', (totalValue a b ((a - c) / (b + 2 * e))
      - quadCost c e ((a - c) / (b + 2 * e))) - (totalValue a b Q' - quadCost c e Q')
      = (b + 2 * e) / 2 * (Q' - (a - c) / (b + 2 * e)) ^ 2 := by
    intro Q'
    have := quad_gap (x := a - c) hk Q'
    simp only [totalValue, quadCost]
    linear_combination this
  have hQe0 : 0 ≤ (a - c) / (b + 2 * e) := div_nonneg (by linarith) hk.le
  constructor
  · rintro ⟨-, hopt⟩
    have h1 := hopt ((a - c) / (b + 2 * e)) hQe0
    have h2 := hgap Q
    have h4 : (Q - (a - c) / (b + 2 * e)) ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      by_contra hpos
      push Not at hpos
      have : 0 < (b + 2 * e) / 2 * (Q - (a - c) / (b + 2 * e)) ^ 2 :=
        mul_pos (by linarith) hpos
      linarith
    have h5 : Q - (a - c) / (b + 2 * e) = 0 := (pow_eq_zero_iff two_ne_zero).mp h4
    linarith
  · intro hQ
    rw [hQ]
    refine ⟨hQe0, fun Q' _ => ?_⟩
    have h2 := hgap Q'
    have : 0 ≤ (b + 2 * e) / 2 * (Q' - (a - c) / (b + 2 * e)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Budget-constrained region**: when `a (b - 2e) ≤ 2 b c`, the budget-maximizing output
is where value just covers cost, `2 (a - c) / (b + 2e)`. -/
theorem quadCost_niskanen_budget_iff {a b c e : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * e)
    (hca : c < a) (hbind : a * (b - 2 * e) ≤ 2 * b * c) (Q : ℝ) :
    IsNiskanenOutput (totalValue a b) (quadCost c e) Q ↔ Q = 2 * (a - c) / (b + 2 * e) := by
  set Qb := 2 * (a - c) / (b + 2 * e) with hQbdef
  have hkQb : (b + 2 * e) * Qb = 2 * (a - c) := by
    rw [hQbdef]
    field_simp
  have hQb0 : 0 ≤ Qb := div_nonneg (by linarith) hk.le
  have hQbfeas : quadCost c e Qb ≤ totalValue a b Qb :=
    (affordable_iff hca hQb0).mpr hkQb.le
  -- This output is no larger than the one where marginal value reaches zero.
  have hbQb : b * Qb ≤ a := by
    have h1 : (b * Qb) * (b + 2 * e) = 2 * b * (a - c) := by linear_combination b * hkQb
    have h2 : (b * Qb) * (b + 2 * e) ≤ a * (b + 2 * e) := by
      rw [h1]
      nlinarith
    exact le_of_mul_le_mul_right h2 hk
  have hdiff : ∀ Q', totalValue a b Qb - totalValue a b Q'
      = (Qb - Q') * (a - b * (Qb + Q') / 2) := by
    intro Q'
    simp only [totalValue]
    ring
  constructor
  · rintro ⟨hQ0, hfeas, hopt⟩
    have hle : (b + 2 * e) * Q ≤ (b + 2 * e) * Qb := by
      rw [hkQb]
      exact (affordable_iff hca hQ0).mp hfeas
    have hleQ : Q ≤ Qb := le_of_mul_le_mul_left hle hk
    have h1 := hopt Qb hQb0 hQbfeas
    by_contra hne
    have hlt : Q < Qb := lt_of_le_of_ne hleQ hne
    have hpos : 0 < (Qb - Q) * (a - b * (Qb + Q) / 2) := by
      apply mul_pos (by linarith)
      nlinarith [mul_pos hb (sub_pos.mpr hlt)]
    have := hdiff Q
    linarith
  · intro hQ
    rw [hQ]
    refine ⟨hQb0, hQbfeas, fun Q' hQ'0 hQ'feas => ?_⟩
    have hle : (b + 2 * e) * Q' ≤ (b + 2 * e) * Qb := by
      rw [hkQb]
      exact (affordable_iff hca hQ'0).mp hQ'feas
    have hleQ : Q' ≤ Qb := le_of_mul_le_mul_left hle hk
    have hnn : 0 ≤ (Qb - Q') * (a - b * (Qb + Q') / 2) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hleQ)]
    have := hdiff Q'
    linarith

/-- **Demand-constrained region**: when `2 b c < a (b - 2e)`, the budget-maximizing output
is where marginal value reaches zero, `a / b`, and the budget exceeds cost. -/
theorem quadCost_niskanen_demand_iff {a b c e : ℝ} (hb : 0 < b) (hc : 0 < c) (hca : c < a)
    (h : 2 * b * c < a * (b - 2 * e)) (Q : ℝ) :
    IsNiskanenOutput (totalValue a b) (quadCost c e) Q ↔ Q = a / b := by
  have ha : 0 < a := by linarith
  have hgap : ∀ Q', totalValue a b (a / b) - totalValue a b Q'
      = b / 2 * (Q' - a / b) ^ 2 := by
    intro Q'
    have := quad_gap (x := a) hb Q'
    simp only [totalValue]
    linear_combination this
  have hQd0 : 0 ≤ a / b := div_nonneg ha.le hb.le
  have hQdfeas : quadCost c e (a / b) ≤ totalValue a b (a / b) := by
    rw [affordable_iff hca hQd0]
    have h1 : (b + 2 * e) * (a / b) * b = (b + 2 * e) * a := by field_simp
    have h2 : (b + 2 * e) * (a / b) * b ≤ 2 * (a - c) * b := by
      rw [h1]
      nlinarith
    exact le_of_mul_le_mul_right h2 hb
  constructor
  · rintro ⟨-, -, hopt⟩
    have h1 := hopt (a / b) hQd0 hQdfeas
    have h2 := hgap Q
    have h4 : (Q - a / b) ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      by_contra hpos
      push Not at hpos
      have : 0 < b / 2 * (Q - a / b) ^ 2 := mul_pos (by linarith) hpos
      linarith
    have h5 : Q - a / b = 0 := (pow_eq_zero_iff two_ne_zero).mp h4
    linarith
  · intro hQ
    rw [hQ]
    refine ⟨hQd0, hQdfeas, fun Q' _ _ => ?_⟩
    have h2 := hgap Q'
    have : 0 ≤ b / 2 * (Q' - a / b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- A seller at one price facing a quadratic cost earns the largest profit exactly at
`(a - c) / (2 (b + e))`. -/
theorem quadCost_monopoly_iff {a b c e : ℝ} (hk : 0 < b + e) (hca : c < a) (Q : ℝ) :
    IsMonopolyOutput (revenue a b) (quadCost c e) Q ↔ Q = (a - c) / (2 * (b + e)) := by
  have h := quadCost_efficient_iff (a := a) (b := 2 * b) (c := c) (e := e) (by linarith)
    hca Q
  have h2 : 2 * b + 2 * e = 2 * (b + e) := by ring
  rw [h2] at h
  unfold IsMonopolyOutput
  rw [revenue_eq_totalValue]
  exact h

/-! ### The competitive industry and the efficient output -/

/-- Marginal value equals the factors' supply price exactly at `(a - c) / (b + d)`: the
output of a competitive industry. -/
theorem competitive_iff {a b c d : ℝ} (hbd : 0 < b + d) (Q : ℝ) :
    marginalValue a b Q = supplyPrice c d Q ↔ Q = (a - c) / (b + d) := by
  simp only [marginalValue, supplyPrice]
  rw [eq_div_iff hbd.ne']
  constructor <;> intro h <;> linarith

/-- The efficient output is the competitive output, `(a - c) / (b + d)`. -/
theorem efficient_iff {a b c d : ℝ} (hbd : 0 < b + d) (hca : c < a) (Q : ℝ) :
    IsEfficient (totalValue a b) (resourceCost c d) Q ↔ Q = (a - c) / (b + d) := by
  have h := quadCost_efficient_iff (a := a) (b := b) (c := c) (e := d / 2) (by linarith)
    hca Q
  have h2 : b + 2 * (d / 2) = b + d := by ring
  rw [h2] at h
  exact h

/-- The efficient output satisfies `(b + d) Q = a - c`. -/
theorem efficient_eq {a b c d Qe : ℝ} (hbd : 0 < b + d) (hca : c < a)
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe) : (b + d) * Qe = a - c := by
  rw [efficient_iff hbd hca] at he
  rw [he]
  have hne : b + d ≠ 0 := hbd.ne'
  field_simp

/-- The efficient output is positive. -/
theorem efficient_pos {a b c d Qe : ℝ} (hbd : 0 < b + d) (hca : c < a)
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe) : 0 < Qe := by
  have e := efficient_eq hbd hca he
  exact pos_of_mul_pos_aux hbd (by nlinarith)

/-! ### A bureau that buys factors at a uniform price -/

/-- Budget-constrained (`a (b - 2d) ≤ 2 b c`): output is `2 (a - c) / (b + 2d)` (p. 295). -/
theorem bureau_budget_constrained_iff {a b c d : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) (Q : ℝ) :
    IsNiskanenOutput (totalValue a b) (outlay c d) Q ↔ Q = 2 * (a - c) / (b + 2 * d) :=
  quadCost_niskanen_budget_iff hb hk hca hbind Q

/-- Demand-constrained (`2 b c < a (b - 2d)`): output is `a / b` (p. 295). -/
theorem bureau_demand_constrained_iff {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hca : c < a)
    (h : 2 * b * c < a * (b - 2 * d)) (Q : ℝ) :
    IsNiskanenOutput (totalValue a b) (outlay c d) Q ↔ Q = a / b :=
  quadCost_niskanen_demand_iff hb hc hca h Q

/-- In the budget-constrained region, `(b + 2d) Q = 2 (a - c)`. -/
theorem bureau_budget_eq {a b c d Qn : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d) (hca : c < a)
    (hbind : a * (b - 2 * d) ≤ 2 * b * c)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    (b + 2 * d) * Qn = 2 * (a - c) := by
  rw [bureau_budget_constrained_iff hb hk hca hbind] at hn
  rw [hn]
  have hne : b + 2 * d ≠ 0 := hk.ne'
  field_simp

/-- In the demand-constrained region, `b Q = a`. -/
theorem bureau_demand_eq {a b c d Qn : ℝ} (hb : 0 < b) (hc : 0 < c) (hca : c < a)
    (h : 2 * b * c < a * (b - 2 * d))
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) : b * Qn = a := by
  rw [bureau_demand_constrained_iff hb hc hca h] at hn
  rw [hn]
  have hne : b ≠ 0 := hb.ne'
  field_simp

/-- In the budget-constrained region the budget just covers cost (p. 295), so the budget
per unit of output is the unit cost `c + d Q` (pp. 298–299). -/
theorem bureau_budget_eq_cost {a b c d Qn : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qn = supplyPrice c d Qn * Qn := by
  have e := bureau_budget_eq hb hk hca hbind hn
  simp only [totalValue, supplyPrice]
  linear_combination (-(Qn / 2)) * e

/-- In the budget-constrained region marginal cost exceeds marginal value by exactly
`a - c` (p. 295). -/
theorem bureau_marginal_gap {a b c d Qn : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    marginalOutlay c d Qn - marginalValue a b Qn = a - c := by
  have e := bureau_budget_eq hb hk hca hbind hn
  simp only [marginalOutlay, marginalValue]
  linear_combination e

/-- In the budget-constrained region output does not exceed the output where marginal
value reaches zero. -/
theorem bureau_budget_le_satiation {a b c d Qn : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) : b * Qn ≤ a := by
  have e := bureau_budget_eq hb hk hca hbind hn
  have h1 : (b * Qn) * (b + 2 * d) = 2 * b * (a - c) := by linear_combination b * e
  have h2 : (b * Qn) * (b + 2 * d) ≤ a * (b + 2 * d) := by
    rw [h1]
    nlinarith
  exact le_of_mul_le_mul_right h2 hk

/-- In the demand-constrained region marginal value is zero (p. 295) and the budget per
unit of output is `a / 2` (p. 299). -/
theorem bureau_demand_figures {a b c d Qn : ℝ} (hb : 0 < b) (hc : 0 < c) (hca : c < a)
    (h : 2 * b * c < a * (b - 2 * d))
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    marginalValue a b Qn = 0 ∧ totalValue a b Qn = a / 2 * Qn := by
  have e := bureau_demand_eq hb hc hca h hn
  constructor
  · simp only [marginalValue]
    linear_combination -e
  · simp only [totalValue]
    linear_combination (-(Qn / 2)) * e

/-! ### A bureau that pays each factor only its supply price -/

/-- Budget-constrained (`a (b - d) ≤ 2 b c`): output is `2 (a - c) / (b + d)`. -/
theorem discriminating_budget_constrained_iff {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d)
    (hca : c < a) (hbind : a * (b - d) ≤ 2 * b * c) (Q : ℝ) :
    IsNiskanenOutput (totalValue a b) (resourceCost c d) Q ↔ Q = 2 * (a - c) / (b + d) := by
  have hbind' : a * (b - 2 * (d / 2)) ≤ 2 * b * c := by
    have : b - 2 * (d / 2) = b - d := by ring
    rw [this]
    exact hbind
  have h := quadCost_niskanen_budget_iff (a := a) (b := b) (c := c) (e := d / 2) hb
    (by linarith) hca hbind' Q
  have h2 : b + 2 * (d / 2) = b + d := by ring
  rw [h2] at h
  exact h

/-- Demand-constrained (`2 b c < a (b - d)`): output is `a / b`. -/
theorem discriminating_demand_constrained_iff {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hca : c < a) (h : 2 * b * c < a * (b - d)) (Q : ℝ) :
    IsNiskanenOutput (totalValue a b) (resourceCost c d) Q ↔ Q = a / b := by
  have h' : 2 * b * c < a * (b - 2 * (d / 2)) := by
    have : b - 2 * (d / 2) = b - d := by ring
    rw [this]
    exact h
  exact quadCost_niskanen_demand_iff (e := d / 2) hb hc hca h' Q

/-! ### A monopoly -/

/-- A monopoly that buys factors at a uniform price produces `(a - c) / (2 (b + d))`. -/
theorem monopoly_iff {a b c d : ℝ} (hbd : 0 < b + d) (hca : c < a) (Q : ℝ) :
    IsMonopolyOutput (revenue a b) (outlay c d) Q ↔ Q = (a - c) / (2 * (b + d)) :=
  quadCost_monopoly_iff hbd hca Q

/-- A monopoly that pays each factor only its supply price produces
`(a - c) / (2 b + d)`. -/
theorem discriminating_monopoly_iff {a b c d : ℝ} (hk : 0 < 2 * b + d) (hca : c < a)
    (Q : ℝ) :
    IsMonopolyOutput (revenue a b) (resourceCost c d) Q ↔ Q = (a - c) / (2 * b + d) := by
  have h := quadCost_monopoly_iff (a := a) (b := b) (c := c) (e := d / 2) (by linarith)
    hca Q
  have h2 : 2 * (b + d / 2) = 2 * b + d := by ring
  rw [h2] at h
  exact h

/-- **A monopoly that buys factors at a uniform price produces half the competitive
output.** -/
theorem monopoly_half_competitive {a b c d : ℝ} (hbd : 0 < b + d) (hca : c < a)
    {Qm Qe : ℝ} (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe) :
    Qe = 2 * Qm := by
  have e := efficient_eq hbd hca he
  rw [monopoly_iff hbd hca] at hm
  have hne : b + d ≠ 0 := hbd.ne'
  have em : 2 * (b + d) * Qm = a - c := by
    rw [hm]
    field_simp
  have key : (Qe - 2 * Qm) * (b + d) = 0 := by linear_combination e - em
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · exact absurd h hne

/-! ### The "twice" results -/

/-- **A bureau that pays each factor its supply price produces exactly twice the
competitive output** when its budget constraint binds (p. 298). -/
theorem discriminating_twice {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d) (hca : c < a)
    (hbind : a * (b - d) ≤ 2 * b * c) {Qe Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hn : IsNiskanenOutput (totalValue a b) (resourceCost c d) Qn) :
    Qn = 2 * Qe := by
  rw [efficient_iff hbd hca] at he
  rw [discriminating_budget_constrained_iff hb hbd hca hbind] at hn
  rw [he, hn]
  ring

/-- **With constant unit cost, a budget-constrained bureau produces exactly twice the
competitive output** (p. 303). -/
theorem constant_cost_twice {a b c : ℝ} (hb : 0 < b) (hca : c < a) (hbind : a ≤ 2 * c)
    {Qe Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c 0) Qe)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c 0) Qn) :
    Qn = 2 * Qe := by
  have hbind' : a * (b - 2 * 0) ≤ 2 * b * c := by nlinarith
  have e := efficient_eq (d := 0) (by linarith) hca he
  have n := bureau_budget_eq (d := 0) hb (by linarith) hca hbind' hn
  have key : (Qn - 2 * Qe) * b = 0 := by linear_combination n - 2 * e
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · exact absurd h hb.ne'

/-- With rising factor prices, a budget-constrained bureau that buys factors at a uniform
price produces `2 (b + d) / (b + 2d)` times the competitive output: twice when `d = 0`,
less than twice when `d > 0`. -/
theorem bureau_ratio {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qe Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    (b + 2 * d) * Qn = 2 * (b + d) * Qe := by
  have e := efficient_eq hbd hca he
  have n := bureau_budget_eq hb hk hca hbind hn
  linear_combination n - 2 * e

/-- The bureau's excess over the competitive output is the fraction `b / (b + 2d)` of
it, so it shrinks toward zero as demand becomes flat (p. 300). -/
theorem bureau_excess {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qe Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    (b + 2 * d) * (Qn - Qe) = b * Qe := by
  have r := bureau_ratio hb hbd hk hca hbind he hn
  linear_combination r

/-! ### More than the competitive output, and at most twice -/

/-- Comparison of `a / b` with the competitive output, used in the demand-constrained
region. -/
theorem demand_bounds {a b c d Qe Qn : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hc : 0 < c)
    (hca : c < a) (hQe : (b + d) * Qe = a - c) (hQn : b * Qn = a)
    (h : 2 * b * c < a * (b - d)) :
    Qe < Qn ∧ Qn ≤ 2 * Qe := by
  have ha : 0 < a := by linarith
  have hK : 0 < b * (b + d) := mul_pos hb (by linarith)
  have e1 : (Qn - Qe) * (b * (b + d)) = a * d + b * c := by
    linear_combination (b + d) * hQn - b * hQe
  have e2 : (2 * Qe - Qn) * (b * (b + d)) = a * (b - d) - 2 * b * c := by
    linear_combination 2 * b * hQe - (b + d) * hQn
  constructor
  · have : 0 < Qn - Qe := by
      apply pos_of_mul_pos_aux hK
      rw [e1]
      nlinarith [mul_nonneg ha.le hd, mul_pos hb hc]
    linarith
  · have : 0 ≤ 2 * Qe - Qn := by
      apply nonneg_of_mul_nonneg_aux hK
      rw [e2]
      linarith
    linarith

/-- **A bureau that buys factors at a uniform price produces more than the competitive
output and at most twice as much**, whichever constraint binds (p. 303). -/
theorem bureau_oversupply {a b c d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hc : 0 < c) (hca : c < a)
    {Qe Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    Qe < Qn ∧ Qn ≤ 2 * Qe := by
  have hk1 : 0 < b + d := by linarith
  have hk2 : 0 < b + 2 * d := by linarith
  have hQe := efficient_eq hk1 hca he
  rcases le_or_gt (a * (b - 2 * d)) (2 * b * c) with hbind | h
  · have hQn := bureau_budget_eq hb hk2 hca hbind hn
    have hK : 0 < (b + 2 * d) * (b + d) := mul_pos hk2 hk1
    have e1 : (Qn - Qe) * ((b + 2 * d) * (b + d)) = (a - c) * b := by
      linear_combination (b + d) * hQn - (b + 2 * d) * hQe
    have e2 : (2 * Qe - Qn) * ((b + 2 * d) * (b + d)) = 2 * (a - c) * d := by
      linear_combination 2 * (b + 2 * d) * hQe - (b + d) * hQn
    constructor
    · have : 0 < Qn - Qe := by
        apply pos_of_mul_pos_aux hK
        rw [e1]
        exact mul_pos (by linarith) hb
      linarith
    · have : 0 ≤ 2 * Qe - Qn := by
        apply nonneg_of_mul_nonneg_aux hK
        rw [e2]
        exact mul_nonneg (by linarith) hd
      linarith
  · have hQn := bureau_demand_eq hb hc hca h hn
    have ha : 0 < a := by linarith
    refine demand_bounds hb hd hc hca hQe hQn ?_
    nlinarith [mul_nonneg ha.le hd]

/-- **A bureau that pays each factor its supply price also produces more than the
competitive output and at most twice as much.** -/
theorem discriminating_oversupply {a b c d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hc : 0 < c)
    (hca : c < a) {Qe Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hn : IsNiskanenOutput (totalValue a b) (resourceCost c d) Qn) :
    Qe < Qn ∧ Qn ≤ 2 * Qe := by
  have hk1 : 0 < b + d := by linarith
  have hQe0 := efficient_pos hk1 hca he
  rcases le_or_gt (a * (b - d)) (2 * b * c) with hbind | h
  · have htwice := discriminating_twice hb hk1 hca hbind he hn
    constructor <;> linarith
  · have hQe := efficient_eq hk1 hca he
    rw [discriminating_demand_constrained_iff hb hc hca h] at hn
    have hQn : b * Qn = a := by
      have hne : b ≠ 0 := hb.ne'
      rw [hn]
      field_simp
    exact demand_bounds hb hd hc hca hQe hQn h

/-- With rising factor prices a bureau generates more factor surplus than a competitive
industry would (p. 295). -/
theorem bureau_factor_surplus_larger {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (hca : c < a) {Qe Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    outlay c d Qe - resourceCost c d Qe < outlay c d Qn - resourceCost c d Qn := by
  have hQe0 := efficient_pos (by linarith : 0 < b + d) hca he
  have hlt := (bureau_oversupply hb hd.le hc hca he hn).1
  rw [factor_surplus_eq, factor_surplus_eq]
  nlinarith [mul_pos hd (mul_pos (sub_pos.mpr hlt) (add_pos hQe0 (hQe0.trans hlt)))]

/-! ### Bureau or monopoly: which leaves more total surplus? (p. 298)

Total surplus (profit plus consumer surplus plus factor surplus) is total value less
resource cost. -/

/-- An output above the competitive one leaves less total surplus than the monopoly's
exactly when it is more than one and a half times the competitive output. -/
theorem surplus_lt_monopoly_iff {a b c d Qe Qm Q : ℝ} (hbd : 0 < b + d) (hca : c < a)
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm) (hQ : Qe < Q) :
    totalValue a b Q - resourceCost c d Q < totalValue a b Qm - resourceCost c d Qm
      ↔ 3 * Qe < 2 * Q := by
  have e := efficient_eq hbd hca he
  have hQe0 := efficient_pos hbd hca he
  have hhalf := monopoly_half_competitive hbd hca hm he
  subst hhalf
  have key : (totalValue a b Qm - resourceCost c d Qm)
      - (totalValue a b Q - resourceCost c d Q)
      = (b + d) / 2 * (Q - Qm) * (Q - 3 * Qm) := by
    simp only [totalValue, resourceCost, quadCost]
    linear_combination (Q - Qm) * e
  have hpos : 0 < (b + d) / 2 * (Q - Qm) := mul_pos (by linarith) (by linarith)
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have h3 : 0 ≤ 3 * Qm - Q := by linarith
    nlinarith [mul_nonneg hpos.le h3]
  · intro h
    have : 0 < (b + d) / 2 * (Q - Qm) * (Q - 3 * Qm) := mul_pos hpos (by linarith)
    linarith

/-- **Replacing a monopoly by a budget-constrained bureau lowers total surplus exactly
when `2d < b`**, that is, when demand falls more steeply than the bureau's marginal cost
rises. The article asserts the loss without a condition (p. 298). -/
theorem bureau_surplus_lt_monopoly_iff {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d)
    (hk : 0 < b + 2 * d) (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qe Qm Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qn - resourceCost c d Qn < totalValue a b Qm - resourceCost c d Qm
      ↔ 2 * d < b := by
  have hQe0 := efficient_pos hbd hca he
  have r := bureau_ratio hb hbd hk hca hbind he hn
  have ex := bureau_excess hb hbd hk hca hbind he hn
  have hlt : Qe < Qn := by
    have : 0 < Qn - Qe := pos_of_mul_pos_aux hk (by nlinarith [mul_pos hb hQe0])
    linarith
  have key : (2 * Qn - 3 * Qe) * (b + 2 * d) = (b - 2 * d) * Qe := by
    linear_combination 2 * r
  rw [surplus_lt_monopoly_iff hbd hca he hm hlt]
  constructor
  · intro h
    have h1 : 0 < (b - 2 * d) * Qe := by
      rw [← key]
      exact mul_pos (by linarith) hk
    have := pos_of_mul_pos_aux hQe0 h1
    linarith
  · intro h
    have h1 : 0 < (2 * Qn - 3 * Qe) * (b + 2 * d) := by
      rw [key]
      exact mul_pos (by linarith) hQe0
    have := pos_of_mul_pos_aux hk h1
    linarith

/-- For a demand-constrained bureau the loss occurs exactly when `a (b - 2d) < 3 b c`.
With stronger demand than that, the bureau leaves at least as much total surplus as the
monopoly. -/
theorem bureau_surplus_lt_monopoly_demand_iff {a b c d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hc : 0 < c) (hca : c < a) (h : 2 * b * c < a * (b - 2 * d)) {Qe Qm Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qn - resourceCost c d Qn < totalValue a b Qm - resourceCost c d Qm
      ↔ a * (b - 2 * d) < 3 * b * c := by
  have hbd : 0 < b + d := by linarith
  have eE := efficient_eq hbd hca he
  have eQ := bureau_demand_eq hb hc hca h hn
  have hlt := (bureau_oversupply hb hd hc hca he hn).1
  have hK : 0 < b * (b + d) := mul_pos hb hbd
  have key : (2 * Qn - 3 * Qe) * (b * (b + d)) = 3 * b * c - a * (b - 2 * d) := by
    linear_combination 2 * (b + d) * eQ - 3 * b * eE
  rw [surplus_lt_monopoly_iff hbd hca he hm hlt]
  constructor
  · intro h1
    have h2 : 0 < (2 * Qn - 3 * Qe) * (b * (b + d)) := mul_pos (by linarith) hK
    linarith
  · intro h1
    have h2 : 0 < (2 * Qn - 3 * Qe) * (b * (b + d)) := by
      rw [key]
      linarith
    have := pos_of_mul_pos_aux hK h2
    linarith

/-! ### The general result applies to the linear model -/

/-- Resource cost rises strictly with output. -/
theorem resourceCost_strictMonoOn {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    StrictMonoOn (resourceCost c d) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  simp only [resourceCost, quadCost]
  have hsq : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith
  nlinarith [mul_pos hc (sub_pos.mpr hxy), mul_nonneg hd hsq]

/-- A bureau that buys factors at a uniform price can afford the competitive output. -/
theorem bureau_can_afford_efficient {a b c d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hca : c < a) :
    outlay c d ((a - c) / (b + d)) ≤ totalValue a b ((a - c) / (b + d)) := by
  have hk : 0 < b + d := by linarith
  have hQ0 : 0 ≤ (a - c) / (b + d) := div_nonneg (by linarith) hk.le
  have hQ : (a - c) / (b + d) * (b + d) = a - c := by field_simp
  unfold outlay
  rw [affordable_iff hca hQ0]
  nlinarith [mul_nonneg hQ0 hb.le]

/-! ## Part 3: Table 1 of the article (p. 297)

Marginal value `200 - Q`, factor supply price `75 + 0.25 Q`. The table rounds to one
decimal place; the exact values are fractions. Each theorem lists a column's rows in the
table's order: total, average and marginal revenue; total, average and marginal cost;
profit; consumer surplus; factor surplus. -/

/-- Monopoly buying factors at a uniform price: output 50. -/
theorem table1_monopoly_output :
    IsMonopolyOutput (revenue 200 1) (outlay 75 (1 / 4)) 50 := by
  rw [monopoly_iff (by norm_num) (by norm_num)]
  norm_num

/-- That monopoly: revenue 7,500 (price 150, marginal revenue 100); cost 4,375 (unit cost
87.5, marginal cost 100); profit 3,125; consumer surplus 1,250; factor surplus 312.5. -/
theorem table1_monopoly_figures :
    revenue 200 1 50 = 7500 ∧ marginalValue 200 1 50 = 150 ∧
    marginalRevenue 200 1 50 = 100 ∧
    outlay 75 (1 / 4) 50 = 4375 ∧ supplyPrice 75 (1 / 4) 50 = 175 / 2 ∧
    marginalOutlay 75 (1 / 4) 50 = 100 ∧
    revenue 200 1 50 - outlay 75 (1 / 4) 50 = 3125 ∧
    totalValue 200 1 50 - revenue 200 1 50 = 1250 ∧
    outlay 75 (1 / 4) 50 - resourceCost 75 (1 / 4) 50 = 625 / 2 := by
  simp only [revenue, marginalValue, marginalRevenue, totalValue, outlay, supplyPrice,
    marginalOutlay, resourceCost, quadCost]
  norm_num

/-- Monopoly paying each factor its supply price: output 55.6 (exactly 500/9). -/
theorem table1_discriminating_monopoly_output :
    IsMonopolyOutput (revenue 200 1) (resourceCost 75 (1 / 4)) (500 / 9) := by
  rw [discriminating_monopoly_iff (by norm_num) (by norm_num)]
  norm_num

/-- That monopoly: revenue 8,024.7 (price 144.4, marginal revenue 88.9); cost 4,552.5
(unit cost 81.9, marginal cost 88.9); profit 3,472.2; consumer surplus 1,543.2. The
article prints the last figure as 1,543.3; the exact value is 125000/81 = 1543.21. -/
theorem table1_discriminating_monopoly_figures :
    revenue 200 1 (500 / 9) = 650000 / 81 ∧ marginalValue 200 1 (500 / 9) = 1300 / 9 ∧
    marginalRevenue 200 1 (500 / 9) = 800 / 9 ∧
    resourceCost 75 (1 / 4) (500 / 9) = 368750 / 81 ∧
    resourceCost 75 (1 / 4) (500 / 9) / (500 / 9) = 1475 / 18 ∧
    supplyPrice 75 (1 / 4) (500 / 9) = 800 / 9 ∧
    revenue 200 1 (500 / 9) - resourceCost 75 (1 / 4) (500 / 9) = 31250 / 9 ∧
    totalValue 200 1 (500 / 9) - revenue 200 1 (500 / 9) = 125000 / 81 := by
  simp only [revenue, marginalValue, marginalRevenue, totalValue, supplyPrice,
    resourceCost, quadCost]
  norm_num

/-- Competitive industry: output 100. -/
theorem table1_competitive_output :
    IsEfficient (totalValue 200 1) (resourceCost 75 (1 / 4)) 100 := by
  rw [efficient_iff (by norm_num) (by norm_num)]
  norm_num

/-- Competitive industry: revenue 10,000 (price 100); cost 10,000 (unit cost 100); no
profit; consumer surplus 5,000; factor surplus 1,250. Each firm takes the price of output
and of factors as given, so the industry's average and marginal revenue are both the price,
the marginal value 100, and its average and marginal cost are both the factor supply price,
100. The second and fourth conjuncts therefore cover two rows of the table each. -/
theorem table1_competitive_figures :
    revenue 200 1 100 = 10000 ∧ marginalValue 200 1 100 = 100 ∧
    outlay 75 (1 / 4) 100 = 10000 ∧ supplyPrice 75 (1 / 4) 100 = 100 ∧
    revenue 200 1 100 - outlay 75 (1 / 4) 100 = 0 ∧
    totalValue 200 1 100 - revenue 200 1 100 = 5000 ∧
    outlay 75 (1 / 4) 100 - resourceCost 75 (1 / 4) 100 = 1250 := by
  simp only [revenue, marginalValue, totalValue, outlay, supplyPrice, resourceCost,
    quadCost]
  norm_num

/-- Bureau buying factors at a uniform price: output 166.7 (exactly 500/3). -/
theorem table1_bureau_output :
    IsNiskanenOutput (totalValue 200 1) (outlay 75 (1 / 4)) (500 / 3) := by
  rw [bureau_budget_constrained_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- That bureau: budget 19,444.4 (116.7 per unit, marginal value 33.3); cost 19,444.4
(unit cost 116.7, marginal cost 158.3); so no profit and no consumer surplus; factor
surplus 3,472.2. -/
theorem table1_bureau_figures :
    totalValue 200 1 (500 / 3) = 175000 / 9 ∧
    totalValue 200 1 (500 / 3) / (500 / 3) = 350 / 3 ∧
    marginalValue 200 1 (500 / 3) = 100 / 3 ∧
    outlay 75 (1 / 4) (500 / 3) = 175000 / 9 ∧
    supplyPrice 75 (1 / 4) (500 / 3) = 350 / 3 ∧
    marginalOutlay 75 (1 / 4) (500 / 3) = 475 / 3 ∧
    outlay 75 (1 / 4) (500 / 3) - resourceCost 75 (1 / 4) (500 / 3) = 31250 / 9 := by
  simp only [marginalValue, totalValue, outlay, supplyPrice, marginalOutlay, resourceCost,
    quadCost]
  norm_num

/-- Bureau paying each factor its supply price: output 200, twice the competitive 100. -/
theorem table1_discriminating_output :
    IsNiskanenOutput (totalValue 200 1) (resourceCost 75 (1 / 4)) 200 := by
  rw [discriminating_budget_constrained_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- That bureau: budget 20,000 (100 per unit, marginal value 0); cost 20,000 (unit cost
100, marginal cost 125); no profit, consumer surplus or factor surplus. -/
theorem table1_discriminating_figures :
    totalValue 200 1 200 = 20000 ∧ totalValue 200 1 200 / 200 = 100 ∧
    marginalValue 200 1 200 = 0 ∧
    resourceCost 75 (1 / 4) 200 = 20000 ∧ resourceCost 75 (1 / 4) 200 / 200 = 100 ∧
    supplyPrice 75 (1 / 4) 200 = 125 := by
  simp only [marginalValue, totalValue, supplyPrice, resourceCost, quadCost]
  norm_num

/-- The two surplus comparisons in the text below Table 1: the monopoly's total surplus is
75 percent of the competitive industry's, and the bureau's factor surplus is 5/9 (about
55 percent) of it. -/
theorem table1_surplus_shares :
    totalValue 200 1 50 - resourceCost 75 (1 / 4) 50
      = 3 / 4 * (totalValue 200 1 100 - resourceCost 75 (1 / 4) 100) ∧
    outlay 75 (1 / 4) (500 / 3) - resourceCost 75 (1 / 4) (500 / 3)
      = 5 / 9 * (totalValue 200 1 100 - resourceCost 75 (1 / 4) 100) := by
  simp only [totalValue, outlay, resourceCost, quadCost]
  norm_num

/-! ## Part 4: effects of changes in demand and cost (Section IV, pp. 298–303)

Subscripts `₁` and `₂` mark the situation before and after a change. -/

/-! ### Shifts in demand or cost -/

/-- Budget-constrained region: output moves by `2 / (b + 2d)` times the change in
`a - c`, whether demand or cost shifts. -/
theorem bureau_shift_budget_region {a₁ a₂ b c₁ c₂ d Q₁ Q₂ : ℝ} (hb : 0 < b)
    (hk : 0 < b + 2 * d) (hca₁ : c₁ < a₁) (hca₂ : c₂ < a₂)
    (h₁ : a₁ * (b - 2 * d) ≤ 2 * b * c₁) (h₂ : a₂ * (b - 2 * d) ≤ 2 * b * c₂)
    (hn₁ : IsNiskanenOutput (totalValue a₁ b) (outlay c₁ d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b) (outlay c₂ d) Q₂) :
    (b + 2 * d) * (Q₂ - Q₁) = 2 * ((a₂ - c₂) - (a₁ - c₁)) := by
  have e₁ := bureau_budget_eq hb hk hca₁ h₁ hn₁
  have e₂ := bureau_budget_eq hb hk hca₂ h₂ hn₂
  linear_combination e₂ - e₁

/-- Competitive output moves by `1 / (b + d)` times the change in `a - c`. -/
theorem competitive_shift {a₁ a₂ b c₁ c₂ d E₁ E₂ : ℝ} (hbd : 0 < b + d)
    (hca₁ : c₁ < a₁) (hca₂ : c₂ < a₂)
    (he₁ : IsEfficient (totalValue a₁ b) (resourceCost c₁ d) E₁)
    (he₂ : IsEfficient (totalValue a₂ b) (resourceCost c₂ d) E₂) :
    (b + d) * (E₂ - E₁) = (a₂ - c₂) - (a₁ - c₁) := by
  have e₁ := efficient_eq hbd hca₁ he₁
  have e₂ := efficient_eq hbd hca₂ he₂
  linear_combination e₂ - e₁

/-- **With constant unit cost, a budget-constrained bureau's output changes by twice as
much as a competitive industry's** when demand or cost shifts (pp. 298, 301). -/
theorem shift_twice_constant_cost {a₁ a₂ b c₁ c₂ Q₁ Q₂ E₁ E₂ : ℝ} (hb : 0 < b)
    (hca₁ : c₁ < a₁) (hca₂ : c₂ < a₂) (h₁ : a₁ ≤ 2 * c₁) (h₂ : a₂ ≤ 2 * c₂)
    (hn₁ : IsNiskanenOutput (totalValue a₁ b) (outlay c₁ 0) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b) (outlay c₂ 0) Q₂)
    (he₁ : IsEfficient (totalValue a₁ b) (resourceCost c₁ 0) E₁)
    (he₂ : IsEfficient (totalValue a₂ b) (resourceCost c₂ 0) E₂) :
    Q₂ - Q₁ = 2 * (E₂ - E₁) := by
  have t₁ := constant_cost_twice hb hca₁ h₁ he₁ hn₁
  have t₂ := constant_cost_twice hb hca₂ h₂ he₂ hn₂
  linarith

/-- Budget-constrained region, demand shifts up: the demand curve moves out by
`(a₂ - a₁) / b` at every price. Output grows by more than that exactly when `2d < b`.
The article states this without the condition (p. 298). -/
theorem demand_shift_exceeds_iff {a₁ a₂ b c d Q₁ Q₂ : ℝ} (hb : 0 < b)
    (hk : 0 < b + 2 * d) (hca₁ : c < a₁) (hca₂ : c < a₂)
    (h₁ : a₁ * (b - 2 * d) ≤ 2 * b * c) (h₂ : a₂ * (b - 2 * d) ≤ 2 * b * c)
    (hn₁ : IsNiskanenOutput (totalValue a₁ b) (outlay c d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b) (outlay c d) Q₂) (hlt : a₁ < a₂) :
    a₂ - a₁ < b * (Q₂ - Q₁) ↔ 2 * d < b := by
  have e := bureau_shift_budget_region hb hk hca₁ hca₂ h₁ h₂ hn₁ hn₂
  have hD : 0 < Q₂ - Q₁ := pos_of_mul_pos_aux hk (by nlinarith)
  constructor
  · intro h
    by_contra hle
    push Not at hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hD.le]
  · intro h
    nlinarith [mul_pos (sub_pos.mpr h) hD]

/-- Demand-constrained region: output grows by exactly the shift of the demand curve,
whatever the cost slope (p. 299). -/
theorem demand_shift_demand_region {a₁ a₂ b c d Q₁ Q₂ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hca₁ : c < a₁) (hca₂ : c < a₂)
    (h₁ : 2 * b * c < a₁ * (b - 2 * d)) (h₂ : 2 * b * c < a₂ * (b - 2 * d))
    (hn₁ : IsNiskanenOutput (totalValue a₁ b) (outlay c d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b) (outlay c d) Q₂) :
    b * (Q₂ - Q₁) = a₂ - a₁ := by
  have e₁ := bureau_demand_eq hb hc hca₁ h₁ hn₁
  have e₂ := bureau_demand_eq hb hc hca₂ h₂ hn₂
  linear_combination e₂ - e₁

/-- Demand-constrained region: with rising factor prices the bureau still grows by more
than a competitive industry when demand shifts up (p. 299). -/
theorem demand_shift_demand_region_faster {a₁ a₂ b c d Q₁ Q₂ E₁ E₂ : ℝ} (hb : 0 < b)
    (hd : 0 < d) (hc : 0 < c) (hca₁ : c < a₁) (hca₂ : c < a₂)
    (h₁ : 2 * b * c < a₁ * (b - 2 * d)) (h₂ : 2 * b * c < a₂ * (b - 2 * d))
    (hn₁ : IsNiskanenOutput (totalValue a₁ b) (outlay c d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b) (outlay c d) Q₂)
    (he₁ : IsEfficient (totalValue a₁ b) (resourceCost c d) E₁)
    (he₂ : IsEfficient (totalValue a₂ b) (resourceCost c d) E₂) (hlt : a₁ < a₂) :
    E₂ - E₁ < Q₂ - Q₁ := by
  have hbd : 0 < b + d := by linarith
  have eQ := demand_shift_demand_region hb hc hca₁ hca₂ h₁ h₂ hn₁ hn₂
  have eE := competitive_shift hbd hca₁ hca₂ he₁ he₂
  have hDE : 0 < E₂ - E₁ := pos_of_mul_pos_aux hbd (by nlinarith)
  have key : ((Q₂ - Q₁) - (E₂ - E₁)) * b = d * (E₂ - E₁) := by
    linear_combination eQ - eE
  have : 0 < (Q₂ - Q₁) - (E₂ - E₁) := by
    apply pos_of_mul_pos_aux hb
    rw [key]
    exact mul_pos hd hDE
  linarith

/-- Budget-constrained region: a fall in cost raises both output and budget (p. 301). -/
theorem cost_reduction_budget_region {a b c₁ c₂ d Q₁ Q₂ : ℝ} (hb : 0 < b)
    (hk : 0 < b + 2 * d) (hca₁ : c₁ < a) (hca₂ : c₂ < a)
    (h₁ : a * (b - 2 * d) ≤ 2 * b * c₁) (h₂ : a * (b - 2 * d) ≤ 2 * b * c₂)
    (hn₁ : IsNiskanenOutput (totalValue a b) (outlay c₁ d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a b) (outlay c₂ d) Q₂) (hlt : c₂ < c₁) :
    Q₁ < Q₂ ∧ totalValue a b Q₁ < totalValue a b Q₂ := by
  have e := bureau_shift_budget_region hb hk hca₁ hca₂ h₁ h₂ hn₁ hn₂
  have hQ : Q₁ < Q₂ := by
    have : 0 < Q₂ - Q₁ := pos_of_mul_pos_aux hk (by nlinarith)
    linarith
  exact ⟨hQ, totalValue_lt_of_lt hb hQ (bureau_budget_le_satiation hb hk hca₂ h₂ hn₂)⟩

/-- Demand-constrained region: neither output nor budget depends on the level or the
slope of cost (pp. 301, 303). -/
theorem demand_region_cost_invariant {a b c₁ c₂ d₁ d₂ Q₁ Q₂ : ℝ} (hb : 0 < b)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hca₁ : c₁ < a) (hca₂ : c₂ < a)
    (h₁ : 2 * b * c₁ < a * (b - 2 * d₁)) (h₂ : 2 * b * c₂ < a * (b - 2 * d₂))
    (hn₁ : IsNiskanenOutput (totalValue a b) (outlay c₁ d₁) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a b) (outlay c₂ d₂) Q₂) :
    Q₁ = Q₂ ∧ totalValue a b Q₁ = totalValue a b Q₂ := by
  rw [bureau_demand_constrained_iff hb hc₁ hca₁ h₁] at hn₁
  rw [bureau_demand_constrained_iff hb hc₂ hca₂ h₂] at hn₂
  rw [hn₁, hn₂]
  exact ⟨rfl, rfl⟩

/-- Budget-constrained region, costs not falling: when `a - c` rises, the bureau's output
grows by more than a competitive industry's and by at most twice as much (p. 303). -/
theorem shift_bounds_budget_region {a₁ a₂ b c₁ c₂ d Q₁ Q₂ E₁ E₂ : ℝ} (hb : 0 < b)
    (hd : 0 ≤ d) (hca₁ : c₁ < a₁) (hca₂ : c₂ < a₂)
    (h₁ : a₁ * (b - 2 * d) ≤ 2 * b * c₁) (h₂ : a₂ * (b - 2 * d) ≤ 2 * b * c₂)
    (hn₁ : IsNiskanenOutput (totalValue a₁ b) (outlay c₁ d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b) (outlay c₂ d) Q₂)
    (he₁ : IsEfficient (totalValue a₁ b) (resourceCost c₁ d) E₁)
    (he₂ : IsEfficient (totalValue a₂ b) (resourceCost c₂ d) E₂)
    (hlt : a₁ - c₁ < a₂ - c₂) :
    E₂ - E₁ < Q₂ - Q₁ ∧ Q₂ - Q₁ ≤ 2 * (E₂ - E₁) := by
  have hbd : 0 < b + d := by linarith
  have hk : 0 < b + 2 * d := by linarith
  have eQ := bureau_shift_budget_region hb hk hca₁ hca₂ h₁ h₂ hn₁ hn₂
  have eE := competitive_shift hbd hca₁ hca₂ he₁ he₂
  have hDE : 0 < E₂ - E₁ := pos_of_mul_pos_aux hbd (by nlinarith)
  have key1 : ((Q₂ - Q₁) - (E₂ - E₁)) * (b + 2 * d) = b * (E₂ - E₁) := by
    linear_combination eQ - 2 * eE
  have key2 : (2 * (E₂ - E₁) - (Q₂ - Q₁)) * (b + 2 * d) = 2 * d * (E₂ - E₁) := by
    linear_combination 2 * eE - eQ
  constructor
  · have : 0 < (Q₂ - Q₁) - (E₂ - E₁) := by
      apply pos_of_mul_pos_aux hk
      rw [key1]
      exact mul_pos hb hDE
    linarith
  · have : 0 ≤ 2 * (E₂ - E₁) - (Q₂ - Q₁) := by
      apply nonneg_of_mul_nonneg_aux hk
      rw [key2]
      exact mul_nonneg (mul_nonneg zero_le_two hd) hDE.le
    linarith

/-! ### Changes in slope, holding the competitive output fixed (Figures 3 and 5) -/

/-- Budget-constrained region, rising factor prices: a steeper demand curve through the
same competitive output raises the bureau's output (p. 300). -/
theorem demand_slope_budget_region {a₁ a₂ b₁ b₂ c d E Q₁ Q₂ : ℝ} (hb₁ : 0 < b₁)
    (hd : 0 < d) (hca₁ : c < a₁) (hca₂ : c < a₂)
    (h₁ : a₁ * (b₁ - 2 * d) ≤ 2 * b₁ * c) (h₂ : a₂ * (b₂ - 2 * d) ≤ 2 * b₂ * c)
    (he₁ : IsEfficient (totalValue a₁ b₁) (resourceCost c d) E)
    (he₂ : IsEfficient (totalValue a₂ b₂) (resourceCost c d) E)
    (hn₁ : IsNiskanenOutput (totalValue a₁ b₁) (outlay c d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b₂) (outlay c d) Q₂) (hlt : b₁ < b₂) :
    Q₁ < Q₂ := by
  have hb₂ : 0 < b₂ := by linarith
  have hE := efficient_pos (by linarith : 0 < b₁ + d) hca₁ he₁
  have r₁ := bureau_ratio hb₁ (by linarith) (by linarith) hca₁ h₁ he₁ hn₁
  have r₂ := bureau_ratio hb₂ (by linarith) (by linarith) hca₂ h₂ he₂ hn₂
  have hK : 0 < (b₁ + 2 * d) * (b₂ + 2 * d) := mul_pos (by linarith) (by linarith)
  have key : (Q₂ - Q₁) * ((b₁ + 2 * d) * (b₂ + 2 * d)) = 2 * E * d * (b₂ - b₁) := by
    linear_combination (b₁ + 2 * d) * r₂ - (b₂ + 2 * d) * r₁
  have : 0 < Q₂ - Q₁ := by
    apply pos_of_mul_pos_aux hK
    rw [key]
    exact mul_pos (mul_pos (mul_pos two_pos hE) hd) (sub_pos.mpr hlt)
  linarith

/-- Demand-constrained region: a steeper demand curve through the same competitive output
lowers the bureau's output (p. 300). -/
theorem demand_slope_demand_region {a₁ a₂ b₁ b₂ c d E Q₁ Q₂ : ℝ} (hb₁ : 0 < b₁)
    (hd : 0 ≤ d) (hc : 0 < c) (hca₁ : c < a₁) (hca₂ : c < a₂)
    (h₁ : 2 * b₁ * c < a₁ * (b₁ - 2 * d)) (h₂ : 2 * b₂ * c < a₂ * (b₂ - 2 * d))
    (he₁ : IsEfficient (totalValue a₁ b₁) (resourceCost c d) E)
    (he₂ : IsEfficient (totalValue a₂ b₂) (resourceCost c d) E)
    (hn₁ : IsNiskanenOutput (totalValue a₁ b₁) (outlay c d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b₂) (outlay c d) Q₂) (hlt : b₁ < b₂) :
    Q₂ < Q₁ := by
  have hb₂ : 0 < b₂ := by linarith
  have hE := efficient_pos (by linarith : 0 < b₁ + d) hca₁ he₁
  have eE₁ := efficient_eq (by linarith : 0 < b₁ + d) hca₁ he₁
  have eE₂ := efficient_eq (by linarith : 0 < b₂ + d) hca₂ he₂
  have eQ₁ := bureau_demand_eq hb₁ hc hca₁ h₁ hn₁
  have eQ₂ := bureau_demand_eq hb₂ hc hca₂ h₂ hn₂
  have hK : 0 < b₁ * b₂ := mul_pos hb₁ hb₂
  have key : (Q₁ - Q₂) * (b₁ * b₂) = (c + d * E) * (b₂ - b₁) := by
    linear_combination b₂ * eQ₁ - b₁ * eQ₂ - b₂ * eE₁ + b₁ * eE₂
  have : 0 < Q₁ - Q₂ := by
    apply pos_of_mul_pos_aux hK
    rw [key]
    exact mul_pos (add_pos_of_pos_of_nonneg hc (mul_nonneg hd hE.le)) (sub_pos.mpr hlt)
  linarith

/-- Budget-constrained region: a flatter cost slope through the same competitive output
raises the bureau's output and budget (p. 303). At `d = 0` output reaches twice the
competitive output (`constant_cost_twice`). -/
theorem cost_slope_budget_region {a b c₁ c₂ d₁ d₂ E Q₁ Q₂ : ℝ} (hb : 0 < b)
    (hd₁ : 0 ≤ d₁) (hca₁ : c₁ < a) (hca₂ : c₂ < a)
    (h₁ : a * (b - 2 * d₁) ≤ 2 * b * c₁) (h₂ : a * (b - 2 * d₂) ≤ 2 * b * c₂)
    (he₁ : IsEfficient (totalValue a b) (resourceCost c₁ d₁) E)
    (he₂ : IsEfficient (totalValue a b) (resourceCost c₂ d₂) E)
    (hn₁ : IsNiskanenOutput (totalValue a b) (outlay c₁ d₁) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a b) (outlay c₂ d₂) Q₂) (hlt : d₁ < d₂) :
    Q₂ < Q₁ ∧ totalValue a b Q₂ < totalValue a b Q₁ := by
  have hk₁ : 0 < b + 2 * d₁ := by linarith
  have hk₂ : 0 < b + 2 * d₂ := by linarith
  have hE := efficient_pos (by linarith : 0 < b + d₁) hca₁ he₁
  have r₁ := bureau_ratio hb (by linarith) hk₁ hca₁ h₁ he₁ hn₁
  have r₂ := bureau_ratio hb (by linarith) hk₂ hca₂ h₂ he₂ hn₂
  have hK : 0 < (b + 2 * d₁) * (b + 2 * d₂) := mul_pos hk₁ hk₂
  have key : (Q₁ - Q₂) * ((b + 2 * d₁) * (b + 2 * d₂)) = 2 * E * b * (d₂ - d₁) := by
    linear_combination (b + 2 * d₂) * r₁ - (b + 2 * d₁) * r₂
  have hQ : Q₂ < Q₁ := by
    have : 0 < Q₁ - Q₂ := by
      apply pos_of_mul_pos_aux hK
      rw [key]
      exact mul_pos (mul_pos (mul_pos two_pos hE) hb) (sub_pos.mpr hlt)
    linarith
  exact ⟨hQ, totalValue_lt_of_lt hb hQ (bureau_budget_le_satiation hb hk₁ hca₁ h₁ hn₁)⟩

/-- Budget-constrained region: with the steeper demand curve the total budget and the
budget per unit of output (the unit cost `c + d Q`) are both larger (p. 300). -/
theorem demand_slope_budget_region_budget {a₁ a₂ b₁ b₂ c d E Q₁ Q₂ : ℝ} (hb₁ : 0 < b₁)
    (hd : 0 < d) (hc : 0 ≤ c) (hca₁ : c < a₁) (hca₂ : c < a₂)
    (h₁ : a₁ * (b₁ - 2 * d) ≤ 2 * b₁ * c) (h₂ : a₂ * (b₂ - 2 * d) ≤ 2 * b₂ * c)
    (he₁ : IsEfficient (totalValue a₁ b₁) (resourceCost c d) E)
    (he₂ : IsEfficient (totalValue a₂ b₂) (resourceCost c d) E)
    (hn₁ : IsNiskanenOutput (totalValue a₁ b₁) (outlay c d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b₂) (outlay c d) Q₂) (hlt : b₁ < b₂) :
    totalValue a₁ b₁ Q₁ < totalValue a₂ b₂ Q₂ ∧
    supplyPrice c d Q₁ < supplyPrice c d Q₂ := by
  have hb₂ : 0 < b₂ := by linarith
  have hQ := demand_slope_budget_region hb₁ hd hca₁ hca₂ h₁ h₂ he₁ he₂ hn₁ hn₂ hlt
  have hQ₁0 : 0 ≤ Q₁ := hn₁.1
  rw [bureau_budget_eq_cost hb₁ (by linarith) hca₁ h₁ hn₁,
    bureau_budget_eq_cost hb₂ (by linarith) hca₂ h₂ hn₂]
  simp only [supplyPrice]
  constructor
  · nlinarith [mul_nonneg hc (sub_nonneg.mpr hQ.le),
      mul_pos (mul_pos hd (sub_pos.mpr hQ)) (add_pos_of_nonneg_of_pos hQ₁0 (hQ₁0.trans_lt hQ))]
  · nlinarith [mul_pos hd (sub_pos.mpr hQ)]

/-- Demand-constrained region: with the steeper demand curve the budget per unit of output
(`a / 2`, see `bureau_demand_figures`) and the total budget are both larger (p. 300). -/
theorem demand_slope_demand_region_budget {a₁ a₂ b₁ b₂ c d E Q₁ Q₂ : ℝ} (hb₁ : 0 < b₁)
    (hd : 0 ≤ d) (hc : 0 < c) (hca₁ : c < a₁) (hca₂ : c < a₂)
    (h₁ : 2 * b₁ * c < a₁ * (b₁ - 2 * d)) (h₂ : 2 * b₂ * c < a₂ * (b₂ - 2 * d))
    (he₁ : IsEfficient (totalValue a₁ b₁) (resourceCost c d) E)
    (he₂ : IsEfficient (totalValue a₂ b₂) (resourceCost c d) E)
    (hn₁ : IsNiskanenOutput (totalValue a₁ b₁) (outlay c d) Q₁)
    (hn₂ : IsNiskanenOutput (totalValue a₂ b₂) (outlay c d) Q₂) (hlt : b₁ < b₂) :
    a₁ < a₂ ∧ totalValue a₁ b₁ Q₁ < totalValue a₂ b₂ Q₂ := by
  have hb₂ : 0 < b₂ := by linarith
  have hE := efficient_pos (by linarith : 0 < b₁ + d) hca₁ he₁
  have eE₁ := efficient_eq (by linarith : 0 < b₁ + d) hca₁ he₁
  have eE₂ := efficient_eq (by linarith : 0 < b₂ + d) hca₂ he₂
  have eQ₁ := bureau_demand_eq hb₁ hc hca₁ h₁ hn₁
  have eQ₂ := bureau_demand_eq hb₂ hc hca₂ h₂ hn₂
  -- Write `K` for the competitive price `c + d E`; then `aᵢ = K + bᵢ E`.
  have hK : 0 < c + d * E := add_pos_of_pos_of_nonneg hc (mul_nonneg hd hE.le)
  have hbE : b₁ * E < b₂ * E := mul_lt_mul_of_pos_right hlt hE
  have ha : a₁ < a₂ := by nlinarith
  -- The bureau produces at most twice the competitive output, so `K ≤ b₁ E`.
  have htwice := (bureau_oversupply hb₁ hd hc hca₁ he₁ hn₁).2
  have hK₁ : c + d * E ≤ b₁ * E := by
    nlinarith [mul_le_mul_of_nonneg_left htwice hb₁.le]
  have hsq : (c + d * E) ^ 2 < b₁ * b₂ * E ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hK₁ hK.le,
      mul_lt_mul_of_pos_right (hK₁.trans_lt hbE) (mul_pos hb₁ hE)]
  have key : (a₂ * Q₂ - a₁ * Q₁) * (b₁ * b₂)
      = (b₂ - b₁) * (b₁ * b₂ * E ^ 2 - (c + d * E) ^ 2) := by
    linear_combination a₂ * b₁ * eQ₂ - a₁ * b₂ * eQ₁
      - b₁ * (a₂ + c + d * E + b₂ * E) * eE₂ + b₂ * (a₁ + c + d * E + b₁ * E) * eE₁
  have hprod : 0 < a₂ * Q₂ - a₁ * Q₁ := by
    apply pos_of_mul_pos_aux (mul_pos hb₁ hb₂)
    rw [key]
    exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hsq)
  refine ⟨ha, ?_⟩
  rw [(bureau_demand_figures hb₁ hc hca₁ h₁ hn₁).2,
    (bureau_demand_figures hb₂ hc hca₂ h₂ hn₂).2]
  linarith

/-! ## Part 5: the figures, and falling unit cost -/

/-! ### Figure 2 (p. 299): demand shifts, with `b = 1`, `c = 75`, `d = 0.25` -/

/-- Up to `a = 300` the bureau is budget-constrained and produces `4 (a - 75) / 3`. -/
theorem figure2_budget_region {a : ℝ} (h1 : 75 < a) (h2 : a ≤ 300) :
    IsNiskanenOutput (totalValue a 1) (outlay 75 (1 / 4)) (4 * (a - 75) / 3) := by
  rw [bureau_budget_constrained_iff (by norm_num) (by norm_num) h1 (by linarith)]
  ring

/-- Above `a = 300` it is demand-constrained and produces `a`, with budget `a² / 2`
(80,000 at `a = 400`, the top of the figure's budget axis). -/
theorem figure2_demand_region {a : ℝ} (h : 300 < a) :
    IsNiskanenOutput (totalValue a 1) (outlay 75 (1 / 4)) a ∧
    totalValue a 1 a = a ^ 2 / 2 := by
  constructor
  · rw [bureau_demand_constrained_iff (by norm_num) (by norm_num) (by linarith)
      (by linarith)]
    ring
  · simp only [totalValue]
    ring

/-! ### Figure 3 (p. 300): demand slope, with `c = 75`, `d = 0.25`

The intercept is `a = 100 + 100 b`, which keeps the competitive output at 100. The two
regions meet where `2 b² = 2 b + 1`, at `b = (1 + √3) / 2`, about 1.37. -/

/-- The competitive output is 100 for every demand slope. -/
theorem figure3_competitive {b : ℝ} (hb : 0 < b) :
    IsEfficient (totalValue (100 + 100 * b) b) (resourceCost 75 (1 / 4)) 100 := by
  have hne : b + 1 / 4 ≠ 0 := by
    intro h0
    linarith
  rw [efficient_iff (by linarith) (by linarith), eq_div_iff hne]
  ring

/-- Flatter demand (`2 b² ≤ 2 b + 1`): the bureau is budget-constrained and produces
`(100 + 400 b) / (2 b + 1)`. -/
theorem figure3_budget_region {b : ℝ} (hb : 0 < b) (h : 2 * b ^ 2 ≤ 2 * b + 1) :
    IsNiskanenOutput (totalValue (100 + 100 * b) b) (outlay 75 (1 / 4))
      ((100 + 400 * b) / (2 * b + 1)) := by
  have h1 : 2 * b + 1 ≠ 0 := by
    intro h0
    linarith
  have h2 : b + 2 * (1 / 4) ≠ 0 := by
    intro h0
    linarith
  rw [bureau_budget_constrained_iff hb (by linarith) (by linarith) (by nlinarith),
    div_eq_div_iff h1 h2]
  ring

/-- Steeper demand (`2 b + 1 < 2 b²`): the bureau is demand-constrained and produces
`(100 + 100 b) / b`. -/
theorem figure3_demand_region {b : ℝ} (hb : 0 < b) (h : 2 * b + 1 < 2 * b ^ 2) :
    IsNiskanenOutput (totalValue (100 + 100 * b) b) (outlay 75 (1 / 4))
      ((100 + 100 * b) / b) := by
  rw [bureau_demand_constrained_iff hb (by norm_num) (by linarith) (by nlinarith)]

/-! ### Figure 4 (p. 301): cost shifts, with `a = 200`, `b = 1`, `d = 0.25` -/

/-- From `c = 50` up the bureau is budget-constrained and produces `4 (200 - c) / 3`. -/
theorem figure4_budget_region {c : ℝ} (h1 : 50 ≤ c) (h2 : c < 200) :
    IsNiskanenOutput (totalValue 200 1) (outlay c (1 / 4)) (4 * (200 - c) / 3) := by
  rw [bureau_budget_constrained_iff (by norm_num) (by norm_num) h2 (by linarith)]
  ring

/-- Below `c = 50` it is demand-constrained: output stays at 200 and budget at 20,000. -/
theorem figure4_demand_region {c : ℝ} (h1 : 0 < c) (h2 : c < 50) :
    IsNiskanenOutput (totalValue 200 1) (outlay c (1 / 4)) 200 ∧
    totalValue 200 1 200 = 20000 := by
  constructor
  · rw [bureau_demand_constrained_iff (by norm_num) h1 (by linarith) (by linarith)]
    norm_num
  · simp only [totalValue]
    norm_num

/-! ### Figure 5 (p. 302): cost slope, with `a = 200`, `b = 1`

The intercept is `c = 100 - 100 d`, which keeps the competitive output at 100. The
figure's slope axis runs from `1.0` down to `-1.0`. -/

/-- The competitive output is 100 for every slope above `-1`. -/
theorem figure5_competitive {d : ℝ} (h : -1 < d) :
    IsEfficient (totalValue 200 1) (resourceCost (100 - 100 * d) d) 100 := by
  have hne : (1 : ℝ) + d ≠ 0 := by
    intro h0
    linarith
  rw [efficient_iff (by linarith) (by linarith), eq_div_iff hne]
  ring

/-- Rising or constant unit cost: the bureau is budget-constrained and produces
`200 (1 + d) / (1 + 2d)`, which reaches 200 at `d = 0`. -/
theorem figure5_rising {d : ℝ} (h : 0 ≤ d) :
    IsNiskanenOutput (totalValue 200 1) (outlay (100 - 100 * d) d)
      (200 * (1 + d) / (1 + 2 * d)) := by
  rw [bureau_budget_constrained_iff (by norm_num) (by linarith) (by linarith)
    (by linarith)]
  ring

/-- Falling unit cost: the bureau is demand-constrained and produces 200, exactly twice
the competitive output. -/
theorem figure5_falling {d : ℝ} (h1 : -1 < d) (h2 : d < 0) :
    IsNiskanenOutput (totalValue 200 1) (outlay (100 - 100 * d) d) 200 := by
  rw [bureau_demand_constrained_iff (by norm_num) (by linarith) (by linarith)
    (by linarith)]
  norm_num

/-! ### Falling unit cost in general -/

/-- **With falling unit cost, a budget-constrained bureau produces more than twice the
competitive output.** The "at most twice" bound in `bureau_oversupply` needs unit cost
that does not fall. -/
theorem bureau_more_than_twice_of_falling_cost {a b c d : ℝ} (hb : 0 < b) (hd : d < 0)
    (hk : 0 < b + 2 * d) (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qe Qn : ℝ}
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    2 * Qe < Qn := by
  have hbd : 0 < b + d := by linarith
  have hQe0 := efficient_pos hbd hca he
  have r := bureau_ratio hb hbd hk hca hbind he hn
  have key : (Qn - 2 * Qe) * (b + 2 * d) = -(2 * d) * Qe := by linear_combination r
  have : 0 < Qn - 2 * Qe := by
    apply pos_of_mul_pos_aux hk
    rw [key]
    exact mul_pos (by linarith) hQe0
  linarith

/-! ## Part 6: a check on Miller and Moe (1983), Table 3

G. J. Miller and T. M. Moe, "Bureaucrats, Legislators, and the Size of Government",
*American Political Science Review* 77(2), 1983, pp. 297–322. This part is not about
Niskanen's article. It checks a table in a later article that the accompanying paper cites.

Their notation differs from Parts 2 to 5. Total value is `a Q - b Q²`, which is
`totalValue a (2 * b)` here, and the cost `c Q + d Q²` is both what the supplier spends and
what the output costs society. Under their "demand-revealing oversight" the legislature
pays a price per unit. A budget-maximizing bureau whose budget constraint binds then
produces `(a - c) / (2b + d)`, and a profit-maximizing firm produces
`(a - c) / (2 (2b + d))` (their Table 1, p. 308). -/

/-- Social surplus with the bureau: the entry `b (a - c)² / (2b + d)²` in their Table 3. -/
theorem millerMoe_bureau_surplus {a b c d : ℝ} (hk : 0 < 2 * b + d) :
    totalValue a (2 * b) ((a - c) / (2 * b + d)) - quadCost c d ((a - c) / (2 * b + d))
      = b * (a - c) ^ 2 / (2 * b + d) ^ 2 := by
  unfold totalValue quadCost
  field_simp
  ring

/-- Social surplus with the firm: the entry `(a - c)² (3b + d) / (4 (2b + d)²)` in their
Table 3. -/
theorem millerMoe_firm_surplus {a b c d : ℝ} (hk : 0 < 2 * b + d) :
    totalValue a (2 * b) ((a - c) / (2 * (2 * b + d)))
        - quadCost c d ((a - c) / (2 * (2 * b + d)))
      = (a - c) ^ 2 * (3 * b + d) / (4 * (2 * b + d) ^ 2) := by
  unfold totalValue quadCost
  field_simp
  ring

/-- **By their Table 3, the bureau leaves less social surplus than the firm exactly when
`b < d`**, that is, when marginal cost (slope `2d`) rises more steeply than demand
(slope `2b`) falls. -/
theorem millerMoe_bureau_lt_firm_iff {a b c d : ℝ} (hk : 0 < 2 * b + d) (hca : c < a) :
    totalValue a (2 * b) ((a - c) / (2 * b + d)) - quadCost c d ((a - c) / (2 * b + d))
        < totalValue a (2 * b) ((a - c) / (2 * (2 * b + d)))
          - quadCost c d ((a - c) / (2 * (2 * b + d)))
      ↔ b < d := by
  rw [millerMoe_bureau_surplus hk, millerMoe_firm_surplus hk]
  have hac : 0 < a - c := by linarith
  have key : (a - c) ^ 2 * (3 * b + d) / (4 * (2 * b + d) ^ 2)
        - b * (a - c) ^ 2 / (2 * b + d) ^ 2
      = (a - c) ^ 2 / (4 * (2 * b + d) ^ 2) * (d - b) := by
    field_simp
    ring
  rw [← sub_pos, key, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-! ## Part 7: the bureau against a monopoly, in more detail

Part 2 gives the condition under which a bureau leaves less total surplus than a monopoly.
This part adds the reason for it, the boundary case, a monopolist with the bureau's own
all-or-nothing offer, who gains from the substitution, what wasted slack does to the
comparison, and an example showing that the general theorem of Part 1 needs its
affordability assumption. Total surplus is total value less resource cost, as in Part 2. -/

/-! ### Total surplus and the distance from the competitive output -/

/-- **Total surplus falls with the squared distance from the competitive output**: at any
output `Q` the loss is `(b + d) / 2 * (Q - Qe)²`. -/
theorem surplus_loss_eq {a b c d Qe : ℝ} (hbd : 0 < b + d) (hca : c < a)
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe) (Q : ℝ) :
    (totalValue a b Qe - resourceCost c d Qe) - (totalValue a b Q - resourceCost c d Q)
      = (b + d) / 2 * (Q - Qe) ^ 2 := by
  have e := efficient_eq hbd hca he
  simp only [totalValue, resourceCost, quadCost]
  linear_combination (Q - Qe) * e

/-- Of two outputs, the one farther from the competitive output leaves less total
surplus. -/
theorem surplus_lt_iff_farther {a b c d Qe : ℝ} (hbd : 0 < b + d) (hca : c < a)
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe) (Q₁ Q₂ : ℝ) :
    totalValue a b Q₁ - resourceCost c d Q₁ < totalValue a b Q₂ - resourceCost c d Q₂
      ↔ |Q₂ - Qe| < |Q₁ - Qe| := by
  have h₁ := surplus_loss_eq hbd hca he Q₁
  have h₂ := surplus_loss_eq hbd hca he Q₂
  have hpos : 0 < (b + d) / 2 := by linarith
  rw [← sq_lt_sq]
  constructor
  · intro h
    have h3 : (b + d) / 2 * (Q₂ - Qe) ^ 2 < (b + d) / 2 * (Q₁ - Qe) ^ 2 := by linarith
    exact lt_of_mul_lt_mul_left h3 hpos.le
  · intro h
    have h3 := mul_lt_mul_of_pos_left h hpos
    linarith

/-- If `y - x = K s` with `K` positive, the order of `x` and `y` is the sign of `s`. -/
theorem order_of_gap_aux {x y K s : ℝ} (hK : 0 < K) (h : y - x = K * s) :
    (x < y ↔ 0 < s) ∧ (x = y ↔ s = 0) ∧ (y < x ↔ s < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, h, mul_pos_iff_of_pos_left hK]
  · constructor
    · intro e
      have h0 : K * s = 0 := by rw [← h, e, sub_self]
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hK.ne'
      · exact h1
    · intro e
      rw [e, mul_zero] at h
      linarith
  · constructor
    · intro hlt
      by_contra hs
      push Not at hs
      have := mul_nonneg hK.le hs
      linarith
    · intro hs
      have := mul_pos hK (neg_pos.mpr hs)
      nlinarith

/-! ### The bureau and the monopoly at one price: the boundary

`bureau_surplus_lt_monopoly_iff` in Part 2 says the bureau leaves less total surplus exactly
when `2d < b`. The two theorems here complete the comparison. -/

/-- The surplus gap between a monopoly and a budget-constrained bureau, in closed form. Its
sign is the sign of `b - 2d`. -/
theorem monopoly_sub_bureau_surplus {a b c d : ℝ} (hbd : 0 < b + d) (hk : 0 < b + 2 * d) :
    (totalValue a b ((a - c) / (2 * (b + d))) - resourceCost c d ((a - c) / (2 * (b + d))))
      - (totalValue a b (2 * (a - c) / (b + 2 * d))
        - resourceCost c d (2 * (a - c) / (b + 2 * d)))
      = (a - c) ^ 2 * (3 * b + 2 * d) / (8 * (b + d) * (b + 2 * d) ^ 2) * (b - 2 * d) := by
  unfold totalValue resourceCost quadCost
  field_simp
  ring

/-- How the total surpluses of a budget-constrained bureau and a monopoly compare. -/
theorem bureau_monopoly_order_aux {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d)
    (hk : 0 < b + 2 * d) (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qm Qn : ℝ}
    (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    (totalValue a b Qn - resourceCost c d Qn < totalValue a b Qm - resourceCost c d Qm
        ↔ 0 < b - 2 * d) ∧
      (totalValue a b Qn - resourceCost c d Qn = totalValue a b Qm - resourceCost c d Qm
        ↔ b - 2 * d = 0) ∧
      (totalValue a b Qm - resourceCost c d Qm < totalValue a b Qn - resourceCost c d Qn
        ↔ b - 2 * d < 0) := by
  rw [monopoly_iff hbd hca] at hm
  rw [bureau_budget_constrained_iff hb hk hca hbind] at hn
  subst hm hn
  have hac : 0 < a - c := by linarith
  have hK : 0 < (a - c) ^ 2 * (3 * b + 2 * d) / (8 * (b + d) * (b + 2 * d) ^ 2) :=
    div_pos (mul_pos (pow_pos hac 2) (by linarith))
      (mul_pos (mul_pos (by norm_num) hbd) (pow_pos hk 2))
  exact order_of_gap_aux hK (monopoly_sub_bureau_surplus hbd hk)

/-- A budget-constrained bureau and a monopoly leave the same total surplus exactly when
`2d = b`. -/
theorem bureau_surplus_eq_monopoly_iff {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d)
    (hk : 0 < b + 2 * d) (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qm Qn : ℝ}
    (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qn - resourceCost c d Qn = totalValue a b Qm - resourceCost c d Qm
      ↔ 2 * d = b := by
  rw [(bureau_monopoly_order_aux hb hbd hk hca hbind hm hn).2.1]
  constructor <;> intro h <;> linarith

/-- **Replacing a monopoly by a budget-constrained bureau raises total surplus exactly when
`b < 2d`.** -/
theorem monopoly_surplus_lt_bureau_iff {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d)
    (hk : 0 < b + 2 * d) (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qm Qn : ℝ}
    (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qm - resourceCost c d Qm < totalValue a b Qn - resourceCost c d Qn
      ↔ b < 2 * d := by
  rw [(bureau_monopoly_order_aux hb hbd hk hca hbind hm hn).2.2]
  constructor <;> intro h <;> linarith

/-! ### A monopolist with the bureau's all-or-nothing offer

The article lets the bureau take the whole value of its output from its sponsor but holds
the monopoly to one price for every unit. Conybeare (1984, p. 487, n. 7) notes the
asymmetry. Here the monopolist makes the same all-or-nothing offer, so its revenue is
`totalValue`, and it keeps the excess over its spending as profit. It still buys factors at
a uniform price. A bureau that maximizes its discretionary budget, the excess of the budget
over minimum cost, solves the same problem. -/

/-- A monopolist with the all-or-nothing offer produces `(a - c) / (b + 2d)`. -/
theorem allOrNothing_monopoly_iff {a b c d : ℝ} (hk : 0 < b + 2 * d) (hca : c < a) (Q : ℝ) :
    IsMonopolyOutput (totalValue a b) (outlay c d) Q ↔ Q = (a - c) / (b + 2 * d) :=
  quadCost_efficient_iff hk hca Q

/-- In the budget-constrained region the bureau produces exactly twice as much as that
monopolist. -/
theorem bureau_twice_allOrNothing {a b c d : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qp Qn : ℝ}
    (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) : Qn = 2 * Qp := by
  rw [allOrNothing_monopoly_iff hk hca] at hp
  rw [bureau_budget_constrained_iff hb hk hca hbind] at hn
  rw [hp, hn]
  ring

/-- With unit cost that does not fall, that monopolist produces more than the monopoly at
one price and no more than a competitive industry. -/
theorem allOrNothing_between {a b c d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hca : c < a)
    {Qm Qp Qe : ℝ} (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp)
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe) : Qm < Qp ∧ Qp ≤ Qe := by
  have hbd : 0 < b + d := by linarith
  have hk : 0 < b + 2 * d := by linarith
  have hac : 0 < a - c := by linarith
  rw [monopoly_iff hbd hca] at hm
  rw [allOrNothing_monopoly_iff hk hca] at hp
  rw [efficient_iff hbd hca] at he
  subst hm hp he
  exact ⟨div_lt_div_of_pos_left hac hk (by linarith),
    div_le_div_of_nonneg_left hac.le hbd (by linarith)⟩

/-- So that monopolist leaves more total surplus than the monopoly at one price. -/
theorem monopoly_surplus_lt_allOrNothing {a b c d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hca : c < a) {Qm Qp : ℝ} (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp) :
    totalValue a b Qm - resourceCost c d Qm < totalValue a b Qp - resourceCost c d Qp := by
  have hbd : 0 < b + d := by linarith
  have he : IsEfficient (totalValue a b) (resourceCost c d) ((a - c) / (b + d)) :=
    (efficient_iff hbd hca _).mpr rfl
  obtain ⟨h1, h2⟩ := allOrNothing_between hb hd hca hm hp he
  have e1 : |Qp - (a - c) / (b + d)| = -(Qp - (a - c) / (b + d)) :=
    abs_of_nonpos (by linarith)
  have e2 : |Qm - (a - c) / (b + d)| = -(Qm - (a - c) / (b + d)) :=
    abs_of_nonpos (by linarith)
  rw [surplus_lt_iff_farther hbd hca he, e1, e2]
  linarith

/-- The surplus gap between that monopolist and a budget-constrained bureau, in closed
form. Its sign is the sign of `b - d`. -/
theorem allOrNothing_sub_bureau_surplus {a b c d : ℝ} (hk : 0 < b + 2 * d) :
    (totalValue a b ((a - c) / (b + 2 * d)) - resourceCost c d ((a - c) / (b + 2 * d)))
      - (totalValue a b (2 * (a - c) / (b + 2 * d))
        - resourceCost c d (2 * (a - c) / (b + 2 * d)))
      = (a - c) ^ 2 / (2 * (b + 2 * d) ^ 2) * (b - d) := by
  unfold totalValue resourceCost quadCost
  field_simp
  ring

/-- How the total surpluses of a budget-constrained bureau and that monopolist compare. -/
theorem bureau_allOrNothing_order_aux {a b c d : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qp Qn : ℝ}
    (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    (totalValue a b Qn - resourceCost c d Qn < totalValue a b Qp - resourceCost c d Qp
        ↔ 0 < b - d) ∧
      (totalValue a b Qn - resourceCost c d Qn = totalValue a b Qp - resourceCost c d Qp
        ↔ b - d = 0) ∧
      (totalValue a b Qp - resourceCost c d Qp < totalValue a b Qn - resourceCost c d Qn
        ↔ b - d < 0) := by
  rw [allOrNothing_monopoly_iff hk hca] at hp
  rw [bureau_budget_constrained_iff hb hk hca hbind] at hn
  subst hp hn
  have hac : 0 < a - c := by linarith
  exact order_of_gap_aux
    (div_pos (pow_pos hac 2) (mul_pos (by norm_num) (pow_pos hk 2)))
    (allOrNothing_sub_bureau_surplus hk)

/-- **A budget-constrained bureau leaves less total surplus than a monopolist with the same
all-or-nothing offer exactly when `d < b`.** For `b / 2 < d < b` the bureau therefore beats
the monopoly at one price and loses to this one. -/
theorem bureau_surplus_lt_allOrNothing_iff {a b c d : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qp Qn : ℝ}
    (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qn - resourceCost c d Qn < totalValue a b Qp - resourceCost c d Qp
      ↔ d < b := by
  rw [(bureau_allOrNothing_order_aux hb hk hca hbind hp hn).1]
  constructor <;> intro h <;> linarith

/-- The two leave the same total surplus exactly when `d = b`. -/
theorem bureau_surplus_eq_allOrNothing_iff {a b c d : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qp Qn : ℝ}
    (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qn - resourceCost c d Qn = totalValue a b Qp - resourceCost c d Qp
      ↔ d = b := by
  rw [(bureau_allOrNothing_order_aux hb hk hca hbind hp hn).2.1]
  constructor <;> intro h <;> linarith

/-- The bureau leaves more total surplus than that monopolist exactly when `b < d`. -/
theorem allOrNothing_surplus_lt_bureau_iff {a b c d : ℝ} (hb : 0 < b) (hk : 0 < b + 2 * d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qp Qn : ℝ}
    (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qp - resourceCost c d Qp < totalValue a b Qn - resourceCost c d Qn
      ↔ b < d := by
  rw [(bureau_allOrNothing_order_aux hb hk hca hbind hp hn).2.2]
  constructor <;> intro h <;> linarith

/-- A demand-constrained bureau always leaves less total surplus than that monopolist, when
the bureau's slack is counted as a transfer. -/
theorem bureau_surplus_lt_allOrNothing_demand {a b c d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (hc : 0 < c) (hca : c < a) (h : 2 * b * c < a * (b - 2 * d)) {Qp Qn : ℝ}
    (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    totalValue a b Qn - resourceCost c d Qn < totalValue a b Qp - resourceCost c d Qp := by
  have hk : 0 < b + 2 * d := by linarith
  have ha : 0 < a := by linarith
  rw [allOrNothing_monopoly_iff hk hca] at hp
  rw [bureau_demand_constrained_iff hb hc hca h] at hn
  subst hp hn
  have key : (totalValue a b ((a - c) / (b + 2 * d))
        - resourceCost c d ((a - c) / (b + 2 * d)))
      - (totalValue a b (a / b) - resourceCost c d (a / b))
      = (2 * a * d + b * c) * (2 * a * d ^ 2 + b ^ 2 * c + 3 * b * c * d)
        / (2 * b ^ 2 * (b + 2 * d) ^ 2) := by
    unfold totalValue resourceCost quadCost
    field_simp
    ring
  have hpos : 0 < (2 * a * d + b * c) * (2 * a * d ^ 2 + b ^ 2 * c + 3 * b * c * d)
      / (2 * b ^ 2 * (b + 2 * d) ^ 2) := by positivity
  linarith

/-! ### Who gains when a bureau replaces a monopoly (p. 298)

The article says the substitution lowers total surplus and serves only the owners of
specific factors. The first half needs a condition. The second half holds whenever factor
prices rise: consumers lose their surplus, the monopoly's owners lose their profit, and
factor owners gain, whether or not total surplus falls. -/

/-- With rising factor prices, a larger output leaves factor owners a larger surplus. -/
theorem factor_surplus_lt_of_lt {c d Q₁ Q₂ : ℝ} (hd : 0 < d) (h₁ : 0 ≤ Q₁) (h : Q₁ < Q₂) :
    outlay c d Q₁ - resourceCost c d Q₁ < outlay c d Q₂ - resourceCost c d Q₂ := by
  rw [factor_surplus_eq, factor_surplus_eq]
  nlinarith [mul_pos hd (mul_pos (sub_pos.mpr h) (show 0 < Q₁ + Q₂ by linarith))]

/-- **Replacing a monopoly by a budget-constrained bureau serves only factor owners.**
Under the monopoly consumers keep a surplus and the owners earn a profit. Under the bureau
the budget is the whole value of the output and equals the bureau's spending, so both are
zero. Factor surplus is larger under the bureau. -/
theorem substitution_serves_factor_owners {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hca : c < a) (hbind : a * (b - 2 * d) ≤ 2 * b * c) {Qm Qn : ℝ}
    (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    0 < totalValue a b Qm - revenue a b Qm ∧
      0 < revenue a b Qm - outlay c d Qm ∧
      totalValue a b Qn - outlay c d Qn = 0 ∧
      outlay c d Qm - resourceCost c d Qm < outlay c d Qn - resourceCost c d Qn := by
  have hbd : 0 < b + d := by linarith
  have hk : 0 < b + 2 * d := by linarith
  have hac : 0 < a - c := by linarith
  have en := bureau_budget_eq hb hk hca hbind hn
  rw [monopoly_iff hbd hca] at hm
  have hQm : 0 < Qm := by
    rw [hm]
    exact div_pos hac (by linarith)
  have em : 2 * (b + d) * Qm = a - c := by
    rw [hm]
    field_simp
  have e2 : 2 * (b + d) * Qm * Qm = (a - c) * Qm := by rw [em]
  have hlt : Qm < Qn := by
    have h1 : 0 < (Qn - Qm) * (b + 2 * d) := by nlinarith [mul_pos hb hQm]
    have := pos_of_mul_pos_aux hk h1
    linarith
  refine ⟨?_, ?_, ?_, factor_surplus_lt_of_lt hd hQm.le hlt⟩
  · simp only [totalValue, revenue, marginalValue]
    nlinarith [mul_pos hb (mul_pos hQm hQm)]
  · simp only [revenue, marginalValue, outlay, quadCost]
    nlinarith [mul_pos hQm hac]
  · simp only [totalValue, outlay, quadCost]
    linear_combination (-(Qn / 2)) * en

/-! ### Wasted slack: an example

Part 2 counts a demand-constrained bureau's slack, the excess of its budget over minimum
cost, as a transfer. The article expects such a bureau to let its costs rise until they
exhaust the budget (p. 303). Each unit of slack used up in real resources lowers total
surplus by one unit. -/

/-- With `a = 100`, `b = 1`, `c = 10`, `d = 0.1` the bureau is demand-constrained and
produces 100, with slack 3,000 and total surplus 3,500 if the slack is a transfer. The
monopoly produces 450/11 and leaves 30375/11 (about 2,761.4). The bureau falls behind
exactly when it wastes more than 65/264 of its slack, about 24.6 percent. -/
theorem wastedSlack_example :
    IsNiskanenOutput (totalValue 100 1) (outlay 10 (1 / 10)) 100 ∧
      totalValue 100 1 100 - outlay 10 (1 / 10) 100 = 3000 ∧
      totalValue 100 1 100 - resourceCost 10 (1 / 10) 100 = 3500 ∧
      IsMonopolyOutput (revenue 100 1) (outlay 10 (1 / 10)) (450 / 11) ∧
      totalValue 100 1 (450 / 11) - resourceCost 10 (1 / 10) (450 / 11) = 30375 / 11 ∧
      ∀ lam : ℝ,
        totalValue 100 1 100 - resourceCost 10 (1 / 10) 100
            - lam * (totalValue 100 1 100 - outlay 10 (1 / 10) 100)
          < totalValue 100 1 (450 / 11) - resourceCost 10 (1 / 10) (450 / 11)
        ↔ 65 / 264 < lam := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun lam => ?_⟩
  · rw [bureau_demand_constrained_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  · simp only [totalValue, outlay, quadCost]
    norm_num
  · simp only [totalValue, resourceCost, quadCost]
    norm_num
  · rw [monopoly_iff (by norm_num) (by norm_num)]
    norm_num
  · simp only [totalValue, resourceCost, quadCost]
    norm_num
  · simp only [totalValue, outlay, resourceCost, quadCost]
    constructor <;> intro h <;> linarith

/-! ### An example between the two thresholds -/

/-- **Figure 5 contains slopes at which the bureau beats the monopoly.** The figure's slope
axis reaches `d = 1`, so it includes factor supply prices that rise more than half as
steeply as demand falls (`2 d > b`). For every such slope, a bureau leaves more total
surplus than a monopoly facing the same demand and the same factor supply price. At
`d = 3/4`, for example, the bureau produces 140, the monopoly 50, and the competitive
industry 100. -/
theorem figure5_bureau_beats_monopoly {d Qm : ℝ} (h : 1 / 2 < d)
    (hm : IsMonopolyOutput (revenue 200 1) (outlay (100 - 100 * d) d) Qm) :
    totalValue 200 1 Qm - resourceCost (100 - 100 * d) d Qm <
      totalValue 200 1 (200 * (1 + d) / (1 + 2 * d)) -
        resourceCost (100 - 100 * d) d (200 * (1 + d) / (1 + 2 * d)) :=
  (monopoly_surplus_lt_bureau_iff (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith) hm (figure5_rising (by linarith))).2 (by linarith)

/-- Figure 5 at `d = 3/4`, where the cost intercept is 25: monopoly 50, bureau 140,
competitive industry 100. Total surplus: 6,562.5, 7,350 and 8,750. -/
theorem figure5_steep_example :
    IsMonopolyOutput (revenue 200 1) (outlay 25 (3 / 4)) 50 ∧
      IsNiskanenOutput (totalValue 200 1) (outlay 25 (3 / 4)) 140 ∧
      IsEfficient (totalValue 200 1) (resourceCost 25 (3 / 4)) 100 ∧
      totalValue 200 1 50 - resourceCost 25 (3 / 4) 50 = 13125 / 2 ∧
      totalValue 200 1 140 - resourceCost 25 (3 / 4) 140 = 7350 ∧
      totalValue 200 1 100 - resourceCost 25 (3 / 4) 100 = 8750 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [monopoly_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [bureau_budget_constrained_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  · rw [efficient_iff (by norm_num) (by norm_num)]
    norm_num
  · simp only [totalValue, resourceCost, quadCost]
    norm_num

/-- Table 1's demand and cost intercept with the cost slope raised to `d = 0.75`, so that
`b / 2 < d < b`. Outputs: monopoly 250/7 (about 35.7), bureau 100, all-or-nothing
monopolist 50, competitive industry 500/7 (about 71.4). Total surplus: 46875/14 (about
3,348.2), 3,750, 4,062.5 and 31250/7 (about 4,464.3). The bureau beats the monopoly at one
price and loses to the all-or-nothing monopolist. -/
theorem steepCost_example :
    IsMonopolyOutput (revenue 200 1) (outlay 75 (3 / 4)) (250 / 7) ∧
      IsNiskanenOutput (totalValue 200 1) (outlay 75 (3 / 4)) 100 ∧
      IsMonopolyOutput (totalValue 200 1) (outlay 75 (3 / 4)) 50 ∧
      IsEfficient (totalValue 200 1) (resourceCost 75 (3 / 4)) (500 / 7) ∧
      totalValue 200 1 (250 / 7) - resourceCost 75 (3 / 4) (250 / 7) = 46875 / 14 ∧
      totalValue 200 1 100 - resourceCost 75 (3 / 4) 100 = 3750 ∧
      totalValue 200 1 50 - resourceCost 75 (3 / 4) 50 = 8125 / 2 ∧
      totalValue 200 1 (500 / 7) - resourceCost 75 (3 / 4) (500 / 7) = 31250 / 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [monopoly_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [bureau_budget_constrained_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  · rw [allOrNothing_monopoly_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [efficient_iff (by norm_num) (by norm_num)]
    norm_num
  · simp only [totalValue, resourceCost, quadCost]
    norm_num

/-! ### The general theorem needs its affordability assumption -/

/-- **Without affordability the bureau can undersupply.** Value `2Q - Q²/2`, resource cost
`Q`, and spending `7Q/4`. Resource cost rises strictly and the efficient output is 1, but
its value does not cover what the bureau would spend on it, and the bureau produces 1/2.
Every assumption of `efficient_le_niskanen_of_affordable` holds except affordability. -/
theorem affordability_needed :
    StrictMonoOn (resourceCost 1 0) (Set.Ici 0) ∧
      IsEfficient (totalValue 2 1) (resourceCost 1 0) 1 ∧
      totalValue 2 1 1 < outlay (7 / 4) 0 1 ∧
      IsNiskanenOutput (totalValue 2 1) (outlay (7 / 4) 0) (1 / 2) := by
  refine ⟨resourceCost_strictMonoOn (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [efficient_iff (by norm_num) (by norm_num)]
    norm_num
  · simp only [totalValue, outlay, quadCost]
    norm_num
  · rw [bureau_budget_constrained_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num

/-- **When the slack is used up, a demand-constrained bureau always leaves less total
surplus than the monopoly.** The article expects a bureau's costs to rise until they exhaust
its budget (p. 303). If the whole slack is spent on real resources, total surplus under the
bureau is its spending less the resource cost, `C - S`, which is the factor surplus. For a
demand-constrained bureau this is always below the monopoly's total surplus, with no
condition on the slopes. -/
theorem bureau_wasted_slack_lt_monopoly {a b c d : ℝ} (hb : 0 < b) (hbd : 0 < b + d)
    (hc : 0 < c) (hca : c < a) (h : 2 * b * c < a * (b - 2 * d)) {Qm Qn : ℝ}
    (hm : IsMonopolyOutput (revenue a b) (outlay c d) Qm)
    (hn : IsNiskanenOutput (totalValue a b) (outlay c d) Qn) :
    outlay c d Qn - resourceCost c d Qn < totalValue a b Qm - resourceCost c d Qm := by
  have hn' := (bureau_demand_constrained_iff hb hc hca h Qn).1 hn
  have hm' := (monopoly_iff hbd hca Qm).1 hm
  have hu : b * Qn = a := by rw [hn']; field_simp
  have hv : 2 * (b + d) * Qm = a - c := by rw [hm']; field_simp
  have hv0 : 0 < Qm := by
    rw [hm']
    exact div_pos (by linarith) (by linarith)
  have ha : 0 < a := by linarith
  have hu0 : 0 < Qn := by rw [hn']; exact div_pos ha hb
  have hb2d : 0 < b - 2 * d := by
    by_contra hneg
    have hneg' : b - 2 * d ≤ 0 := not_lt.mp hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (by linarith : b ≤ 2 * d))]
  -- the demand-constrained condition, in terms of the two outputs
  have key : Qn * (b + 2 * d) < 4 * (b + d) * Qm := by
    have h' : 2 * b * (b * Qn - 2 * (b + d) * Qm) < b * Qn * (b - 2 * d) := by
      rw [hu, hv]
      linarith
    nlinarith
  have goal : d * Qn ^ 2 < 3 * (b + d) * Qm ^ 2 := by
    rcases le_or_gt d 0 with hd | hd
    · nlinarith [sq_nonneg Qn, mul_pos hbd (pow_pos hv0 2)]
    · have hk : 0 < b + 2 * d := by linarith
      have sq : (Qn * (b + 2 * d)) ^ 2 < (4 * (b + d) * Qm) ^ 2 := by
        have : 0 < Qn * (b + 2 * d) := mul_pos hu0 hk
        nlinarith
      have fac : 16 * d * (b + d) ≤ 3 * (b + 2 * d) ^ 2 := by
        nlinarith [mul_pos (by linarith : (0:ℝ) < 3 * b + 2 * d) hb2d]
      nlinarith [sq_nonneg Qn, mul_nonneg (sq_nonneg Qn) (sub_nonneg.mpr fac)]
  simp only [outlay, resourceCost, totalValue, quadCost]
  nlinarith [goal, hv]

/-- **With rising factor prices, the all-or-nothing monopolist produces strictly less than
the competitive output.** This is also the output of a bureaucrat who maximizes the
discretionary budget, `B - C`. -/
theorem allOrNothing_lt_competitive {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (hca : c < a)
    {Qp Qe : ℝ} (hp : IsMonopolyOutput (totalValue a b) (outlay c d) Qp)
    (he : IsEfficient (totalValue a b) (resourceCost c d) Qe) : Qp < Qe := by
  rw [allOrNothing_monopoly_iff (by linarith) hca] at hp
  rw [efficient_iff (by linarith) hca] at he
  rw [hp, he]
  exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)

end Niskanen
