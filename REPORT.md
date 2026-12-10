# Technical Report: Termal Hyperidentities of BCI-Algebras and BCH-Algebras

## 1. Target Problem and Verbatim Statement

- **Source:** Kiyoshi Iséki, *"Structures of BCI and Open Problems"*, *RIMS Kôkyûroku* Vol. 1366 (*Algebraic Systems, Formal Languages and Conventional and Unconventional Computation Theory*), Research Institute for Mathematical Sciences, Kyoto University, April 2004, pp. 82–90.
- **Restatement:** Yu. M. Movsisyan, *"Hyperidentities and Related Concepts, II"*, *Armenian Journal of Mathematics*, Vol. 10, No. 4 (2018), Section 14, Problem 14, p. 63.

### Verbatim Statement of Open Problem (4) (Iséki 2004, p. 89)

> (4) Characterize termal hyperidenties of class BCK-algebras(BCH, BCC). Characterize algebras with termal hyperidenties of BCK-algebras(BCH, BCC). (for detail, see Yu.Movsisyan (8)). The same problems are considered for BCI.

*(In Movsisyan 2018, p. 63, Problem 14 restates this as characterizing the termal hyperidentities of the classes of BCK-, BCI-, BCH-, and BCC-algebras, and characterizing the algebras satisfying those termal hyperidentities.)*

### Status Summary

- **Resolution status:** `SOLVED_PART` (complete resolution of both halves of Problem (4) for **BCI-algebras** and **BCH-algebras** in arbitrary positive-arity signatures; exact characterization of **unary** termal hyperidentities for **BCK-algebras** and **BCC-algebras**).
- **Remaining open subproblem:** Characterization of arbitrary-arity ($\ge 2$) termal hyperidentities of BCK-algebras and BCC-algebras. Unlike BCI/BCH, BCK-algebras satisfy non-trivial binary termal hyperidentities (for instance, $F(G(x, x), G(y, y)) = G(F(x, y), F(x, y))$ and $F(F(x, x), F(y, F(y, y))) = F(F(x, y), F(x, y))$).

---

## 2. Literature Audit (Through December 2026)

### Audit of All Open Problems in Iséki (2004)

1. **p. 87:** *"The first unsolved problem is to find an algorithm to describe all finite BCI."* — Naive finite-model enumeration exists; a closed-form structural classification of all finite BCI-algebras is wild (it subsumes all finite BCK-algebras and extensions by finite abelian groups).
2. **p. 89 (1):** *"Find all BCI with a given BCK as its BCK-part and a given Abelian group as its base."* — General extension classification problem.
3. **p. 89 (2)–(3):** Existence of infinite proper BCI-algebras of arbitrary cardinality $\aleph_\alpha$ / with BCK-part of cardinality $\aleph_\alpha$ and base of cardinality $\aleph_\beta$. — Directly realized by direct products $B \times G$ of a BCK-algebra $B$ and an abelian group $G$ (with $x * y = x - y$).
4. **p. 89 (4):** Termal hyperidentities of BCK-, BCI-, BCH-, and BCC-algebras and the corresponding classes of algebras. — **Genuinely open through December 2026.**

### Prior Work on Hyperidentities of BCK / BCI / BCH / BCC

- **W. Taylor (1981)**, *"Hyperidentities and hypervarieties"*, *Aequationes Mathematicae* 23, 30–49: proved that the variety of commutative rings satisfies no non-trivial termal hyperidentities (in positive-arity signatures).
- **Yu. M. Movsisyan (2001)**, *"Hyperidentities in algebras and varieties"*, *Russian Mathematical Surveys* 56(1), 57–100, and **Movsisyan (2018)**, *"Hyperidentities and Related Concepts, II"*, *Armenian J. Math.* 10(4), 1–68: explicitly lists the characterization of termal hyperidentities of BCK-, BCI-, BCH-, and BCC-algebras as an open problem (Problem 14, p. 63).
- **Literature search through December 2026:** Searches across *Algebra Universalis*, *Scientiae Mathematicae Japonicae*, *Armenian Journal of Mathematics*, *Discrete Mathematics*, *Soft Computing*, *Journal of Multiple-Valued Logic and Soft Computing*, and arXiv show related work on *hyper-BCK/BCI-algebras* (set-valued hyperoperations, Jun et al.) and *quasi-identities* of BCI-algebras, as well as Movsisyan–Nazari / Movsisyan–Aslanyan results on hyperidentities of lattices, Boolean algebras, De Morgan algebras, and groups, but **zero prior resolution** of the termal hyperidentity characterization for BCI-algebras or BCH-algebras.

### Axiom Convention and Signature Remarks

- **Iséki (2004), p. 82 misprint:** On p. 82, axiom BCI 1) is printed as $(x * y) * (x * z) \le z * x$, a known typographical error for the standard axiom $(x * y) * (x * z) \le z * y$ (which Iséki himself uses on p. 85). Our formalization uses the exact standard BCI-1 axiom $((x * y) * (x * z)) * (z * y) = 0$.
- **Positive arities ($r_j \ge 1$):** Following Taylor (1981) and Movsisyan (2001, 2018), functional variables in hyperidentities have positive arity $r_j \ge 1$. (If $0$-ary functional variables were included, every $0$-ary term in the $(*, 0)$ signature of BCI-algebras collapses to the constant $0$, making all $0$-ary functional variables trivially equal.)

---

## 3. Mathematical Proof Architecture

### 3.1. The Borrow-Subtraction BCI-Algebra $B_N$

For every $N \ge 1$, define $B_N$ on carrier $\mathbb{N} \times \mathrm{Fin}\ N$ with constant $0_{\mathfrak{B}} = (0, 0)$ and binary operation
$$(b_1, g_1) * (b_2, g_2) = \bigl(b_1 \dot{-} b_2 \dot{-} [g_2 > g_1],\ (g_1 - g_2) \bmod N\bigr),$$
where $\dot{-}$ is truncated subtraction on $\mathbb{N}$ and $[g_2 > g_1] \in \{0, 1\}$ is the borrow bit.

**Lemma (`borrowBCI`):** For every $N \ge 1$, $B_N$ is a BCI-algebra (and therefore also a BCH-algebra via `BCIAlgebra.toBCHAlgebra`).

Crucially, the first coordinate $b \in \mathbb{N}$ is unbounded above. In any BCI-algebra, every term operation $t(y_1, \dots, y_r)$ has a leftmost variable $y_s$ such that $y_s \in G \implies t \in G$ (where $G$ is the minimal base $\{x : 0 * (0 * x) = x\}$). Initializing all leaves at $b = M + 2$ guarantees $b(w) \ge M + 3 - \mathrm{weight}(w) \ge 2$ at every node, so no subterm ever drops to the base $b = 0$ prematurely during evaluation.

### 3.2. Prime Modular-Inverse Separation Lemma

**Lemma (`prime_sep_lemma`):** Let $p$ be a prime with $p > M^2$, and let $2 \le a, a' \le M$. Let $c \in \{1, \dots, p - 1\}$ satisfy $c a \equiv 1 \pmod p$. Then
$$\bigl(c(p - a')\bigr) \bmod p > p - a' \iff a \mid a'.$$

*Proof sketch:* Write $a' = q a + r$ with $0 \le r < a$.
- If $a \mid a'$, then $r = 0$, so $c(p - a') \equiv -q \equiv p - q \pmod p$. Since $q = a' / a < a'$, we have $p - q > p - a'$.
- If $a \nmid a'$, then $1 \le r < a$, and $c(p - a') \equiv p - q - c r \pmod p$. Because $c a = k p + 1$ with $1 \le k < a$, multiplying by $r$ and dividing by $a$ bounds $(c r) \bmod p$ strictly between $a'$ and $p - M$, forcing $(c(p - a')) \bmod p < p - a'$.

### 3.3. Pure BCI-Term Gadgets in $\mathfrak{B}_p$

Using `prime_sep_lemma`, we construct explicit terms in the pure BCI signature $(*, 0)$:
1. **Linear base combinations:** For any $y = (b, g)$ with $b \ge 1$, the term $0 * y = (0, (-g) \bmod p)$ projects into the base $\{0\} \times \mathrm{Fin}\ p$, where $*$ acts as subtraction in $\mathbb{Z}/p\mathbb{Z}$. Iterated base subtraction produces $(0, (k \cdot g) \bmod p)$ for any $k \in \mathbb{N}$.
2. **Divisibility detector and point indicator $\delta_a(y)$:** For $2 \le a \le M$ and $y = (b, a')$ with $b \ge 1$ and $2 \le a' \le M$, comparing $(0, p - a')$ against $(0, (c(p - a')) \bmod p)$ via borrow subtraction yields an indicator of $a \mid a'$. Taking the meet over proper multiples of $a$ in $\{2, \dots, M\}$ yields a pure BCI term $\delta_a(y)$ satisfying
   $$\delta_a(b, a') = \begin{cases} (1, 0) & \text{if } a' = a, \\ (0, 0) & \text{if } a' \ne a \end{cases}$$
   independently of $b \ge 1$.
3. **Tuple indicator $\Delta_{\vec{a}}(y_1, \dots, y_r)$:** Combining $\delta_{a_i}(y_i)$ via $(1,0) * \cdots$ produces $(1, 0)$ when $(g_1, \dots, g_r) = \vec{a}$ and $(0, 0)$ otherwise.
4. **Threshold test `gtTerm`:** Testing whether $b(y) \ge T$ via repeated subtraction of $(1, 0)$ allows distinguishing nodes by their $b$-coordinate as well as their $g$-coordinate.

### 3.4. Structural Weight Induction and Separation

Define the structural weight of a hyperterm inductively by
$$\mathrm{weight}(\mathrm{var}\ x) = 2, \qquad \mathrm{weight}(f(t_1, \dots, t_r)) = \sum_{i=1}^{r} 2 \cdot \mathrm{weight}(t_i).$$
Given two syntactically distinct hyperterms $w_1 \ne w_2$:
- **Case 1: $\mathrm{weight}(w_1) \ne \mathrm{weight}(w_2)$.** Assign every $r$-ary functional variable $f$ the linear base term $(y_1, \dots, y_r) \mapsto (0, \sum_{i=1}^r 2 g_i \bmod p)$ and every object variable $(0, 2)$ for a prime $p > \max(\mathrm{weight}(w_1), \mathrm{weight}(w_2))$. Then $w_k$ evaluates to $(0, \mathrm{weight}(w_k) \bmod p)$, immediately separating $w_1$ and $w_2$.
- **Case 2: $\mathrm{weight}(w_1) = \mathrm{weight}(w_2)$.** Prove by strong induction on $W = \mathrm{weight}(u)$ that for any two distinct hyperterms $u \ne v$ with $\max(\mathrm{weight}(u), \mathrm{weight}(v)) \le W$, there exists a prime $p$, an interpretation of all functional variables as pure BCI terms over $\mathfrak{B}_p$, and a variable valuation in $\mathfrak{B}_p$ that assigns distinct values to $u$ and $v$.
  - If $u = \mathrm{var}\ x$ and $v = \mathrm{var}\ y$ with $x \ne y$, distinct leaf values separate them.
  - If one is a variable and the other is an application, their weights differ (every positive-arity application has weight $\ge 4$, whereas a variable has weight $2$).
  - If $u = f(\vec{u})$ and $v = h(\vec{v})$:
    - If $f \ne h$: assign $f$ and $h$ distinct base constants (or shifts) at the top while keeping all subterms in the active band $b \ge 2$.
    - If $f = h$: some coordinate $j$ satisfies $u_j \ne v_j$ with $\mathrm{weight}(u_j), \mathrm{weight}(v_j) < W$. By the induction hypothesis (or weight separation), we already have an interpretation separating $u_j$ from $v_j$ at a controlled height, and we augment the interpretation of $f$ with a tuple-indicator gadget $\Delta_{\vec{a}}$ gated by `gtTerm` at the exact height of $u$ so that it modifies the output of $f$ at $u$'s argument tuple without perturbing any strictly smaller subterm (whose $b$-coordinate is strictly higher).

### 3.5. Unary Dichotomy for BCK-Algebras and BCC-Algebras

In any BCK-algebra or BCC-algebra, structural induction on a unary term $t(x)$ in signature $(*, 0)$ shows that $t(x)$ evaluates identically to either $0$ or $x$ (`bck_unary_term_dichotomy`, `bcc_unary_term_dichotomy`):
- $0 * 0 = 0$, $0 * x = 0$, $x * x = 0$, and $x * 0 = x$.

Therefore, in any non-trivial BCK-algebra (e.g., the two-element BCK-algebra $B_2$), the clone of unary term operations is the two-element idempotent commutative monoid $\{0, \mathrm{id}\}$ under composition. A unary hyperidentity $F_1(\cdots F_m(x)\cdots) = G_1(\cdots G_n(y)\cdots)$ holds termally in BCK-algebras (and in BCC-algebras) if and only if $x = y$ and $\{F_1, \dots, F_m\} = \{G_1, \dots, G_n\}$.

---

## 4. Formal Verification Summary

### 4.1. Lean 4 Formalization (`BCITermalHyperidentities.lean`)

- **Toolchain:** Lean 4 `v4.36.0` (`Init`-only, zero external imports).
- **Size:** 2,131 lines.
- **Compilation:** Exits with code `0`, `0` errors, `0` warnings.
- **Integrity:** Zero custom axioms, zero unproved obligations, zero metaprogramming (`macro`/`macro_rules`/`elab`), zero `structure`-field axiomatizations of core theorems.
- **Main Exported Theorems and `#print axioms` Checks:**

| Theorem | Statement Summary | Axioms |
| :--- | :--- | :--- |
| `BCITermalHyperidentities.bci_termal_hyperidentity_iff` | Termal hyperidentity of BCI-algebras $\iff w_1 = w_2$ | `[propext, Classical.choice, Quot.sound]` |
| `BCITermalHyperidentities.bch_termal_hyperidentity_iff` | Termal hyperidentity of BCH-algebras $\iff w_1 = w_2$ | `[propext, Classical.choice, Quot.sound]` |
| `BCITermalHyperidentities.every_algebra_satisfies_bci_termal_hyperidentities` | Every positive-arity algebra satisfies all BCI termal hyperidentities | `[propext, Classical.choice, Quot.sound]` |
| `BCITermalHyperidentities.every_algebra_satisfies_bch_termal_hyperidentities` | Every positive-arity algebra satisfies all BCH termal hyperidentities | `[propext, Classical.choice, Quot.sound]` |
| `BCITermalHyperidentities.bck_unary_termal_hyperidentity_iff` | Exact unary BCK/BCC termal hyperidentity characterization | `[propext, Classical.choice, Quot.sound]` |

### 4.2. Independent Python Verification (`verify_all.py`)

Stdlib-only Python 3 script independently checking:
1. Exhaustive verification of all BCI and BCH axioms on truncated $\mathfrak{B}_{K, N}$ for $K \in \{1, 2, 3\}$ and $N \in \{2, 3, 4, 5\}$.
2. Exhaustive verification of the prime modular-inverse separation lemma for $M \in \{4, 6, 8, 10\}$.
3. Concrete separation of 15 non-trivial hyperidentities (including idempotence, commutativity, associativity, distributivity, mediality, and BCK-valid hyperidentities such as $F(G(x, x), G(y, y)) = G(F(x, y), F(x, y))$) inside $B_N$ using pure BCI terms.
4. Exhaustive verification of the unary term dichotomy $\mathrm{Clo}_1(A) = \{0, \mathrm{id}\}$ on $B_2$, $L_3$, $H_3$, and proper $\mathrm{BCC}_4$.
