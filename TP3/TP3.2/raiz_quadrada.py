# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import math
    import z3


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 2: Raiz quadrada inteira
    **Catarina Rodrigues (a111491)**

    **Francisca Cardoso (a112105)**

    ## 1. Introdução e Análise do Programa
    Este trabalho modela e verifica formalmente o algoritmo de cálculo da raiz quadrada inteira $\lfloor\sqrt{n}\rfloor$ por somas de ímpares consecutivos, recorrendo a um *Control Flow Automaton* (CFA), transformadores de predicados (`wp`) e *Constrained Horn Clauses* (CHCs) resolvidas com o motor **Spacer** do Z3 (Capítulo 4, 2.ª e 3.ª partes).

    - **Domínio das variáveis:** inteiros sem sinal de $w$ bits ($w$ par, $w \ge 2$), cujo maior valor representável é $M = 2^w - 1$.
    - **Condição de erro (`error`):** *overflow* na soma $s + t$, isto é, $s + t > M$ em aritmética exata.
    - **Estado inicial (`system`):** representa o ponto antes da inicialização das variáveis auxiliares, onde apenas vale a pré-condição $\mathsf{Pre}(X) \equiv 0 \le n < B$ (com $r, s, t$ arbitrários), ficando a atribuição $r, s, t = 0, 1, 1$ codificada na transição do local `system`.
    - **Semântica dos resultados do Spacer:** `sat` indica existência de modelo indutivo para os predicados desconhecidos (programa seguro e parcialmente correto); `unsat` indica que $\bot$ é derivável (existe contraexemplo que atinge `error` ou viola $\mathsf{Post}$ em `stop`).

    ### 1.1. Rastos de execução à mão
    #### 1.1a. Em aritmética inteira exata (sem limite de bits $M$)
    Apresentam-se os valores de $r, s, t$ no início da iteração $k$ (no local `head`, antes de avaliar a guarda $s \le n$):

    - **Caso $n = 0$:**

    | Iteração $k$ | $r$ | $s$ | $t$ | Guarda $s \le n$ | Ação / Resultado |
    | :---: | :---: | :---: | :---: | :---: | :--- |
    | $0$ | $0$ | $1$ | $1$ | $1 \le 0$ (**Falso**) | Sai do ciclo; `OUTPUT r = 0` |

    - **Caso $n = 10$:**

    | Iteração $k$ | $r$ | $s$ | $t$ | Guarda $s \le n$ | Ação / Resultado |
    | :---: | :---: | :---: | :---: | :---: | :--- |
    | $0$ | $0$ | $1$ | $1$ | $1 \le 10$ (Verd.) | $r \leftarrow 1,\; t \leftarrow 3,\; s \leftarrow 1 + 3 = 4$ |
    | $1$ | $1$ | $4$ | $3$ | $4 \le 10$ (Verd.) | $r \leftarrow 2,\; t \leftarrow 5,\; s \leftarrow 4 + 5 = 9$ |
    | $2$ | $2$ | $9$ | $5$ | $9 \le 10$ (Verd.) | $r \leftarrow 3,\; t \leftarrow 7,\; s \leftarrow 9 + 7 = 16$ |
    | $3$ | $3$ | $16$ | $7$ | $16 \le 10$ (**Falso**) | Sai do ciclo; `OUTPUT r = 3` |

    - **Caso $n = 15$:**

    | Iteração $k$ | $r$ | $s$ | $t$ | Guarda $s \le n$ | Ação / Resultado |
    | :---: | :---: | :---: | :---: | :---: | :--- |
    | $0$ | $0$ | $1$ | $1$ | $1 \le 15$ (Verd.) | $r \leftarrow 1,\; t \leftarrow 3,\; s \leftarrow 4$ |
    | $1$ | $1$ | $4$ | $3$ | $4 \le 15$ (Verd.) | $r \leftarrow 2,\; t \leftarrow 5,\; s \leftarrow 9$ |
    | $2$ | $2$ | $9$ | $5$ | $9 \le 15$ (Verd.) | $r \leftarrow 3,\; t \leftarrow 7,\; s \leftarrow 16$ |
    | $3$ | $3$ | $16$ | $7$ | $16 \le 15$ (**Falso**) | Sai do ciclo; `OUTPUT r = 3` |

    #### 1.1b. Efeito da representação finita de $w$ bits ($w = 4$, $M = 15$)
    Com $w = 4$ bits sem sinal ($M = 15$), as iterações $k = 0$ e $k = 1$ executam sem erro para $n \in \{10, 15\}$, mas na iteração $k = 2$ (onde $s = 9 \le n$ e $t = 5$), a soma $s + t' = 9 + 7 = 16 > 15 = M$ ultrapassa a capacidade de 4 bits e o programa transita para `error`.

    ### 1.2. Invariante do ciclo, lemas auxiliares e condição de saída
    - **Lema L1 (Invariante indutivo):** No início da iteração $k \ge 0$ em `head` (sem *overflow* prévio), vale
      $$r = k, \qquad t = 2k + 1, \qquad s = (k + 1)^2, \qquad r^2 \le n.$$
      *Prova por indução:* Para $k = 0$, após `r, s, t = 0, 1, 1`, tem-se $r = 0$, $t = 1$, $s = 1$ e $0^2 \le n$. Se L1 vale na iteração $k$ e $s = (k + 1)^2 \le n$, então $r' = k + 1$, $t' = (2k + 1) + 2 = 2(k + 1) + 1$, $s' = (k + 1)^2 + (2k + 3) = (k + 2)^2$ e $(r')^2 = (k + 1)^2 \le n$. $\square$
    - **Lema L2:** $t = 2k + 1 \ge 1$ é sempre ímpar e positivo.
    - **Lema L3:** Na cabeça do ciclo, $t = 2k + 1 \le (k + 1)^2 = s$.
    - **Lema L4:** Após `t = t + 2`, vale $t_{\text{novo}} = 2k + 3 < (k + 1)^2 + (2k + 3) = (k + 2)^2 = s + t_{\text{novo}}$ (pois $s = (k + 1)^2 \ge 1$).
    - **Condição de saída:** Quando $s > n$ (`head -> stop`), L1 garante $r^2 \le n < s = (r + 1)^2$, caracterizando univocamente $r = \lfloor\sqrt{n}\rfloor$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ---

    ## 2. Alínea 1 (R1): O CFA parametrizado e o transformador `wp`

    ### 2.1. Estrutura do CFA (5 locais, verificação de *overflow a priori*)
    Seguindo a formalização de CFAs dos apontamentos (Capítulo 4, 2.ª e 3.ª partes) e utilizando a liberdade de estruturação de locais prevista no enunciado, cada local $\ell \in L$ possui uma relação de transição própria $\mathsf{T}_\ell(X, X')$ e cada ramo $(\ell, \ell') \in E$ possui uma guarda $\mathsf{sw}_{\ell,\ell'}(X)$. O teste de *overflow* é colocado **a priori** na saída de `head` (antes de executar `body`), evitando duplicar locais no corpo e mantendo uma única transição $\mathsf{T}_\ell$ por local:

    - `system`: local inicial; $\mathsf{T}_{\mathsf{system}}(X, X') \equiv (r' = 0 \land s' = 1 \land t' = 1 \land n' = n)$.
    - `head`: cabeça do ciclo (`skip`); $\mathsf{T}_{\mathsf{head}}(X, X') \equiv (X' = X)$.
    - `body`: corpo sequencial (`r, t = r + 1, t + 2; s = s + t`); $\mathsf{T}_{\mathsf{body}}(X, X') \equiv (r' = r + 1 \land t' = t + 2 \land s' = s + t + 2 \land n' = n)$.
    - `stop`: saída normal (`skip`); $\mathsf{T}_{\mathsf{stop}}(X, X') \equiv (X' = X)$, onde se exige $\mathsf{Post}(X) \equiv r^2 \le n < (r + 1)^2$.
    - `error`: erro de *overflow* (`skip`); $\mathsf{T}_{\mathsf{error}}(X, X') \equiv (X' = X)$.

    Designando por $\mathsf{no\_ovf}(X)$ a ausência de *overflow* na iteração (`BVAddNoOverflow` em `BitVec` e $t + 2 \le M \land s + t + 2 \le M$ em `Int`):

    | Origem ($\ell$) | Destino ($\ell'$) | Guarda ($\mathsf{sw}_{\ell,\ell'}$) | Transição da origem ($\mathsf{T}_\ell$) |
    | :--- | :--- | :--- | :--- |
    | `system` | `head` | $\mathsf{True}$ | $r' = 0 \land s' = 1 \land t' = 1 \land n' = n$ |
    | `head` | `body` | $s \le n \land \mathsf{no\_ovf}(X)$ | $X' = X$ |
    | `head` | `error` | $s \le n \land \neg\mathsf{no\_ovf}(X)$ | $X' = X$ |
    | `head` | `stop` | $s > n$ | $X' = X$ |
    | `body` | `head` | $\mathsf{True}$ | $r' = r + 1 \land t' = t + 2 \land s' = s + t + 2 \land n' = n$ |

    ### 2.2. Justificação da codificação de *overflow* e equivalência de `error`
    1. **Ordem sequencial das atribuições:** Como `s = s + t` usa o `t` já atualizado na linha anterior, $\mathsf{T}_{\mathsf{body}}$ calcula $t' = t + 2$ e $s' = s + (t + 2)$.
    2. **Lema L5 (Equivalência da condição de erro):** O enunciado define `error` como o *overflow* na soma $s + t$ (isto é, $s + (t + 2) > M$). Em `BitVec`, $\mathsf{no\_ovf}(X)$ verifica também a ausência de *overflow* em $t + 2$ e $r + 1$. Em qualquer estado alcançável de `head` (iteração $k \ge 0$), pelos Lemas L1 e L4 vale:
       $$r + 1 = k + 1 < 2k + 3 = t + 2 < (k + 1)^2 + (2k + 3) = (k + 2)^2 = s + (t + 2).$$
       Logo, $r + 1 > M \implies t + 2 > M \implies s + (t + 2) > M$. Portanto, $\neg\mathsf{no\_ovf}(X)$ é **equivalente** a $s + (t + 2) > M$ em todas as execuções acessíveis: o conjunto de traços que atingem `error` é estritamente idêntico ao especificado, impedindo simultaneamente qualquer *wrap-around* silencioso de $r + 1$ ou $t + 2$ antes do teste.
    3. **Proteção de $r^2$ e $(r + 1)^2$ em $\mathsf{Post}$:** Na pós-condição em `BitVec`, estendem-se $r$ e $n$ com `ZeroExt(w + 1, ...)` para $2w + 1$ bits, garantindo que $(r + 1)^2 \le 2^{2w}$ cabe sem *wrap-around* mesmo no limite $r = 2^w - 1$.

    ### 2.3. Transformador de predicados `wp(l, Q)`
    Para cada local $\ell$, o transformador local $\mathsf{wp}_\ell(Q)$ relativo à transição determinística $\mathsf{T}_\ell(X, X') \equiv (X' = e_\ell(X))$ é $\mathsf{wp}_\ell(Q) \equiv Q[X / e_\ell(X)]$:
    - $\mathsf{wp}_{\mathsf{system}}(Q) = Q[r, s, t := 0, 1, 1]$;
    - $\mathsf{wp}_{\mathsf{head}}(Q) = \mathsf{wp}_{\mathsf{stop}}(Q) = Q$;
    - $\mathsf{wp}_{\mathsf{body}}(Q) = Q[r, t, s := r + 1,\, t + 2,\, s + t + 2]$;
    - $\mathsf{wp}_{\mathsf{error}}(Q) = \mathsf{False}$.

    Quando aplicado a um dicionário $\{Q_{\ell'}\}_{\ell' \in \mathsf{succ}(\ell)}$, calcula $\bigwedge_{(\ell, \ell') \in E} (\mathsf{sw}_{\ell,\ell'} \implies \mathsf{wp}_{\ell'}(Q_{\ell'}))$. Esta função é usada diretamente na geração das cláusulas de `chcs_pre` e `chcs_pos` na Secção 3.
    """)
    return


@app.cell
def _():
    class CFA:
        """
        Control Flow Automaton parametrizado por w (par), B e tipo
        ('BitVec', 'SignedBitVec' ou 'Int').
        """

        def __init__(self, w: int, B: int, kind: str = "BitVec", M_override: int | None = None):
            if w < 2 or w % 2 != 0:
                raise ValueError("w deve ser um inteiro par >= 2.")
            if kind not in ("BitVec", "SignedBitVec", "Int"):
                raise ValueError("kind deve ser 'BitVec', 'SignedBitVec' ou 'Int'.")

            self.w = w
            self.B = B
            self.kind = kind
            if M_override is not None:
                self.M = M_override
            elif kind == "SignedBitVec":
                self.M = (1 << (w - 1)) - 1
            else:
                self.M = (1 << w) - 1

            self.locations = ["system", "head", "body", "stop", "error"]
            self.initial = "system"
            self.terminals = ("stop", "error")
            self.var_names = ("r", "s", "t", "n")

            if kind in ("BitVec", "SignedBitVec"):
                self.sort = z3.BitVecSort(w)
                self.r, self.s, self.t, self.n = z3.BitVecs("r s t n", w)
                self.r_next, self.s_next, self.t_next, self.n_next = z3.BitVecs(
                    "r_next s_next t_next n_next", w
                )
            else:
                self.sort = z3.IntSort()
                self.r, self.s, self.t, self.n = z3.Ints("r s t n")
                self.r_next, self.s_next, self.t_next, self.n_next = z3.Ints(
                    "r_next s_next t_next n_next"
                )

            self.vars = (self.r, self.s, self.t, self.n)
            self.next_vars = (self.r_next, self.s_next, self.t_next, self.n_next)

            if kind == "BitVec":
                if B <= 0:
                    self.Pre = z3.BoolVal(False)
                elif B >= (1 << w):
                    self.Pre = z3.BoolVal(True)
                else:
                    self.Pre = z3.ULT(self.n, self.const(B))
            elif kind == "SignedBitVec":
                if B <= 0:
                    self.Pre = z3.BoolVal(False)
                elif B > self.M:
                    self.Pre = self.n >= self.const(0)
                else:
                    self.Pre = z3.And(self.n >= self.const(0), self.n < self.const(B))
            else:
                self.Pre = z3.And(self.n >= 0, self.n < B)

            if kind == "BitVec":
                r_ext = z3.ZeroExt(w + 1, self.r)
                n_ext = z3.ZeroExt(w + 1, self.n)
                one_ext = z3.BitVecVal(1, 2 * w + 1)
                r1_ext = r_ext + one_ext
                self.Post = z3.And(
                    z3.ULE(r_ext * r_ext, n_ext),
                    z3.ULT(n_ext, r1_ext * r1_ext),
                )
            elif kind == "SignedBitVec":
                r_ext = z3.SignExt(w + 1, self.r)
                n_ext = z3.SignExt(w + 1, self.n)
                one_ext = z3.BitVecVal(1, 2 * w + 1)
                r1_ext = r_ext + one_ext
                self.Post = z3.And(
                    r_ext * r_ext <= n_ext,
                    n_ext < r1_ext * r1_ext,
                )
            else:
                self.Post = z3.And(
                    self.r * self.r <= self.n,
                    self.n < (self.r + 1) * (self.r + 1),
                )

            t_updated = self.t + self.const(2)
            T_id = self._eq_state(self.r, self.s, self.t, self.n)
            T_system = self._eq_state(self.const(0), self.const(1), self.const(1), self.n)
            T_body = self._eq_state(
                self.r + self.const(1), self.s + t_updated, t_updated, self.n
            )

            self.transitions = {
                "system": T_system,
                "head": T_id,
                "body": T_body,
                "stop": T_id,
                "error": T_id,
            }

            if kind == "BitVec":
                self.no_ovf = z3.And(
                    z3.BVAddNoOverflow(self.t, self.const(2), False),
                    z3.BVAddNoOverflow(self.s, t_updated, False),
                    z3.BVAddNoOverflow(self.r, self.const(1), False),
                )
            elif kind == "SignedBitVec":
                self.no_ovf = z3.And(
                    z3.BVAddNoOverflow(self.t, self.const(2), True),
                    z3.BVAddNoUnderflow(self.t, self.const(2)),
                    z3.BVAddNoOverflow(self.s, t_updated, True),
                    z3.BVAddNoUnderflow(self.s, t_updated),
                    z3.BVAddNoOverflow(self.r, self.const(1), True),
                    z3.BVAddNoUnderflow(self.r, self.const(1)),
                )
            else:
                self.no_ovf = z3.And(
                    t_updated <= self.const(self.M),
                    self.s + t_updated <= self.const(self.M),
                )

            g_while = self.le(self.s, self.n)
            g_exit = self.gt(self.s, self.n)

            self.edges = [
                {"src": "system", "dst": "head", "guard": z3.BoolVal(True)},
                {"src": "head", "dst": "body", "guard": z3.And(g_while, self.no_ovf)},
                {"src": "head", "dst": "error", "guard": z3.And(g_while, z3.Not(self.no_ovf))},
                {"src": "head", "dst": "stop", "guard": g_exit},
                {"src": "body", "dst": "head", "guard": z3.BoolVal(True)},
            ]

        def const(self, val: int):
            return (
                z3.BitVecVal(val, self.w)
                if self.kind in ("BitVec", "SignedBitVec")
                else z3.IntVal(val)
            )

        def le(self, a, b):
            return z3.ULE(a, b) if self.kind == "BitVec" else a <= b

        def lt(self, a, b):
            return z3.ULT(a, b) if self.kind == "BitVec" else a < b

        def ge(self, a, b):
            return z3.UGE(a, b) if self.kind == "BitVec" else a >= b

        def gt(self, a, b):
            return z3.UGT(a, b) if self.kind == "BitVec" else a > b

        def _eq_state(self, r_expr, s_expr, t_expr, n_expr):
            return z3.And(
                self.r_next == r_expr,
                self.s_next == s_expr,
                self.t_next == t_expr,
                self.n_next == n_expr,
            )

        def wp(self, loc: str, Q):
            """
            Calcula o transformador de predicados wp_l(Q):
            - Se Q for uma fórmula Z3, devolve o transformador local wp_l(Q) relativo a T_l.
            - Se Q for um dicionário {destino: predicado}, devolve /\\ (sw_{l,l'} => wp_{l'}(Q[l'])).
            """
            if loc not in self.locations:
                raise ValueError(f"Local desconhecido: {loc}")

            if isinstance(Q, dict):
                if loc == "error":
                    return z3.BoolVal(False)
                if loc == "stop":
                    return Q.get("stop", self.Post)
                clauses = []
                for e in self.edges:
                    if e["src"] == loc:
                        dst = e["dst"]
                        q_dst = (
                            z3.BoolVal(False)
                            if dst == "error"
                            else Q.get(dst, self.Post if dst == "stop" else z3.BoolVal(True))
                        )
                        clauses.append(z3.Implies(e["guard"], self.wp(dst, q_dst)))
                return z3.And(clauses) if len(clauses) > 1 else clauses[0]

            if loc == "error":
                return z3.BoolVal(False)
            if loc in ("head", "stop"):
                return Q
            if loc == "system":
                return z3.substitute(
                    Q,
                    (self.r, self.const(0)),
                    (self.s, self.const(1)),
                    (self.t, self.const(1)),
                )
            if loc == "body":
                t_upd = self.t + self.const(2)
                return z3.substitute(
                    Q,
                    (self.r, self.r + self.const(1)),
                    (self.t, t_upd),
                    (self.s, self.s + t_upd),
                )


    def wp(l: str, Q, cfa: CFA):
        """Interface funcional wp(l, Q, cfa) conforme o enunciado."""
        return cfa.wp(l, Q)

    return CFA, wp


@app.cell
def _(CFA, wp):
    def _is_valid(formula):
        _s = z3.Solver()
        _s.add(z3.Not(formula))
        return _s.check() == z3.unsat


    _checks = []
    for _kind in ("BitVec", "Int"):
        _cfa = CFA(w=4, B=9, kind=_kind)

        assert _is_valid(
            wp(
                "system",
                z3.And(_cfa.r == _cfa.const(0), _cfa.s == _cfa.const(1), _cfa.t == _cfa.const(1)),
                _cfa,
            )
        ), f"Falha wp(system) em {_kind}"

        _wp_head = wp("head", {"body": z3.BoolVal(True), "stop": _cfa.Post}, _cfa)
        assert _is_valid(
            z3.Implies(_cfa.gt(_cfa.s, _cfa.n), _wp_head == _cfa.Post)
        ), f"Falha wp(head) em {_kind}"

        for _loc in ("system", "head", "body"):
            _gs = [e["guard"] for e in _cfa.edges if e["src"] == _loc]
            assert _is_valid(z3.Or(_gs)), f"Guardas não exaustivas em {_loc} ({_kind})"
            for _i in range(len(_gs)):
                for _j in range(_i + 1, len(_gs)):
                    assert _is_valid(
                        z3.Not(z3.And(_gs[_i], _gs[_j]))
                    ), f"Guardas sobrepostas em {_loc} ({_kind})"

        if _kind == "BitVec":
            _extreme_post = z3.substitute(
                _cfa.Post,
                (_cfa.r, _cfa.const(15)),
                (_cfa.n, _cfa.const(15)),
            )
            assert _is_valid(z3.Not(_extreme_post)), "Post falhou no extremo r=15, n=15"

            _l5_hyp = z3.And(z3.ULE(_cfa.r, _cfa.t), z3.UGE(_cfa.s, _cfa.const(1)))
            _s_ovf_only = z3.BVAddNoOverflow(_cfa.s, _cfa.t + _cfa.const(2), False)
            assert _is_valid(
                z3.Implies(
                    z3.And(_l5_hyp, z3.BVAddNoOverflow(_cfa.t, _cfa.const(2), False)),
                    _cfa.no_ovf == _s_ovf_only,
                )
            ), "Falha na equivalência do Lema L5"

        _checks.append(f"- `{_kind}` ($w=4, B=9$): testes de sanidade do CFA, `wp` e Lema L5 validados.")

    mo.md("### Verificação de sanidade da Alínea 1\n" + "\n".join(_checks))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ---

    ## 3. Alínea 2 (R2): Sistemas de CHCs e resolução com o Spacer

    Conforme os apontamentos do Capítulo 4 (3.ª parte, *CHCs e Transformadores de Predicados*), quando a transição de cada local $a$ é determinística ($\mathsf{T}_a(X, X') \equiv X' = e_a(X)$), o transformador $\mathsf{wp}_a(\psi) \equiv \psi[X / e_a(X)]$ elimina a necessidade de quantificar sobre os clones $X'$, reduzindo as cláusulas de Horn às variáveis de estado $X = (r, s, t, n)$. Ambos os sistemas são construídos invocando diretamente `cfa.wp`:

    ### 3.1. Sistema orientado às pré-condições (`chcs_pre`, incógnitas $P_\ell$)
    Cada variável de predicado $P_\ell(X)$ sobre-aproxima os estados acessíveis à entrada do local $\ell$:
    1. **Inicialização:** $\forall X.\; \mathsf{Pre}(X) \implies P_{\mathsf{system}}(X)$;
    2. **Ramos $(a, b) \in E$:** $\forall X.\; P_a(X) \land \mathsf{wp}_a(\mathsf{sw}_{a,b}(X)) \implies \mathsf{wp}_a(P_b(X))$;
    3. **Objetivos terminais:** $\forall X.\; P_{\mathsf{stop}}(X) \land \neg\mathsf{Post}(X) \implies \bot$ e $\forall X.\; P_{\mathsf{error}}(X) \implies \bot$.

    ### 3.2. Sistema orientado às pós-condições (`chcs_pos`, incógnitas $Q_\ell$ via dual $U_\ell = \neg Q_\ell$)
    Na orientação para trás, cada predicado $Q_\ell(X)$ representa uma pós-condição garantida à entrada de $\ell$ (com $Q_{\mathsf{stop}} \equiv \mathsf{Post}$ e $Q_{\mathsf{error}} \equiv \mathsf{False}$). Como uma cláusula de Horn exige um único predicado positivo na cabeça, formula-se o sistema com os predicados duais $U_\ell(X) \equiv \neg Q_\ell(X)$ (**estados maus**, a partir dos quais é possível violar $\mathsf{Post}$ ou atingir `error`), recuperando no final $Q_\ell(X) = \neg U_\ell(X)$:
    1. **Estados maus terminais:** $\forall X.\; \mathsf{True} \implies U_{\mathsf{error}}(X)$ e $\forall X.\; \neg\mathsf{Post}(X) \implies U_{\mathsf{stop}}(X)$;
    2. **Propagação para trás nos ramos $(a, b) \in E$:** $\forall X.\; \mathsf{wp}_a\big(\mathsf{sw}_{a,b}(X) \land U_b(X)\big) \implies U_a(X)$;
    3. **Consulta inicial:** $\forall X.\; \mathsf{Pre}(X) \land U_{\mathsf{system}}(X) \implies \bot$ (equivalente a $\mathsf{Pre}(X) \implies Q_{\mathsf{system}}(X)$).

    > **Proteção de memória e portabilidade:** Como o motor Spacer em C++ pode esgotar a memória RAM em instâncias complexas de `BitVec` ($w \ge 6$), a função `spacer(chcs, timeout)` isola a execução num processo filho sempre que `"fork"` consta em `multiprocessing.get_all_start_methods()`: em **Linux/Unix**, `RLIMIT_AS` (`1536 MB`) impõe o limite efetivo de memória; em **macOS**, o ramo `fork` também é selecionado (sujeito às limitações conhecidas de `fork` nessa plataforma e sem `RLIMIT_AS` efetivo). Apenas em sistemas sem `fork` (**Windows**) se recorre ao *fallback* no processo principal sem aplicar `RLIMIT_AS` ao kernel, dependendo apenas do `timeout` do Z3.
    """)
    return


@app.cell
def _(CFA):
    def chcs_pre(cfa: CFA) -> dict:
        """Gera o sistema de CHCs orientado às pré-condições (predicados P_l) usando cfa.wp."""
        sorts = [cfa.sort] * len(cfa.vars) + [z3.BoolSort()]
        preds = {loc: z3.Function(f"P_{loc}", *sorts) for loc in cfa.locations}
        cur = cfa.vars
        clauses = []

        def add_clause(name, body, head):
            clauses.append(
                {
                    "name": name,
                    "vars": list(cur),
                    "body": body,
                    "head": head,
                    "formula": z3.ForAll(list(cur), z3.Implies(body, head)),
                }
            )

        add_clause("init", cfa.Pre, preds["system"](*cur))

        for e in cfa.edges:
            a, b = e["src"], e["dst"]
            body = z3.And(preds[a](*cur), cfa.wp(a, e["guard"]))
            head = cfa.wp(a, preds[b](*cur))
            add_clause(f"{a}->{b}", body, head)

        add_clause("post_stop", z3.And(preds["stop"](*cur), z3.Not(cfa.Post)), z3.BoolVal(False))
        add_clause("no_error", preds["error"](*cur), z3.BoolVal(False))

        return {"cfa": cfa, "orientation": "pre", "preds": preds, "clauses": clauses}


    def chcs_pos(cfa: CFA) -> dict:
        """
        Gera o sistema de CHCs orientado às pós-condições (backward via dual U_l = ~Q_l)
        construído diretamente com cfa.wp.
        """
        sorts = [cfa.sort] * len(cfa.vars) + [z3.BoolSort()]
        preds = {loc: z3.Function(f"U_{loc}", *sorts) for loc in cfa.locations}
        cur = cfa.vars
        clauses = []

        def add_clause(name, body, head):
            clauses.append(
                {
                    "name": name,
                    "vars": list(cur),
                    "body": body,
                    "head": head,
                    "formula": z3.ForAll(list(cur), z3.Implies(body, head)),
                }
            )

        add_clause("bad_error", z3.BoolVal(True), preds["error"](*cur))
        add_clause("bad_stop", z3.Not(cfa.Post), preds["stop"](*cur))

        for e in cfa.edges:
            a, b = e["src"], e["dst"]
            body = cfa.wp(a, z3.And(e["guard"], preds[b](*cur)))
            add_clause(f"{a}<-{b}", body, preds[a](*cur))

        add_clause("query_init", z3.And(cfa.Pre, preds["system"](*cur)), z3.BoolVal(False))

        return {"cfa": cfa, "orientation": "pos", "preds": preds, "clauses": clauses}


    def find_counterexample(cfa: CFA, max_steps: int = 160):
        """Encontra por BMC o menor traço concreto desde 'system' (Pre) até 'error' ou ('stop', ~Post)."""
        loc_to_id = {loc: idx for idx, loc in enumerate(cfa.locations)}
        id_to_loc = {idx: loc for loc, idx in loc_to_id.items()}

        def make_state(step: int):
            if cfa.kind in ("BitVec", "SignedBitVec"):
                vs = z3.BitVecs(f"r_{step} s_{step} t_{step} n_{step}", cfa.w)
            else:
                vs = z3.Ints(f"r_{step} s_{step} t_{step} n_{step}")
            return vs, z3.Int(f"loc_{step}")

        s = z3.Solver()
        states = []
        v0, l0 = make_state(0)
        states.append((v0, l0))
        s.add(l0 == loc_to_id[cfa.initial])
        s.add(z3.substitute(cfa.Pre, *zip(cfa.vars, v0)))

        for step in range(max_steps + 1):
            vs, lv = states[step]
            bad_error = lv == loc_to_id["error"]
            bad_stop = z3.And(
                lv == loc_to_id["stop"],
                z3.Not(z3.substitute(cfa.Post, *zip(cfa.vars, vs))),
            )

            s.push()
            s.add(z3.Or(bad_error, bad_stop))
            if s.check() == z3.sat:
                m = s.model()
                trace = []
                for st_vs, st_lv in states:
                    loc_name = id_to_loc[m.eval(st_lv, model_completion=True).as_long()]
                    vals = {
                        name: (
                            m.eval(var, model_completion=True).as_signed_long()
                            if cfa.kind == "SignedBitVec"
                            else m.eval(var, model_completion=True).as_long()
                        )
                        for name, var in zip(cfa.var_names, st_vs)
                    }
                    trace.append((loc_name, vals))
                s.pop()
                return trace
            s.pop()

            if step == max_steps:
                break

            v_next, l_next = make_state(step + 1)
            states.append((v_next, l_next))
            step_pairs = list(zip(cfa.vars, vs)) + list(zip(cfa.next_vars, v_next))
            disj = [
                z3.And(
                    lv == loc_to_id[e["src"]],
                    l_next == loc_to_id[e["dst"]],
                    z3.substitute(cfa.transitions[e["src"]], *step_pairs),
                    z3.substitute(e["guard"], *zip(cfa.vars, v_next)),
                )
                for e in cfa.edges
            ]
            s.add(z3.Or(disj))

        return None


    def validate_trace(cfa: CFA, trace: list, expect_error: bool = False) -> tuple[bool, str]:
        """Verifica passo a passo se um traço respeita Pre, as transições/guardas do CFA e o destino."""
        if not trace or len(trace) < 2:
            return False, "Traço vazio ou demasiado curto."

        def check_true(formula):
            s = z3.Solver()
            s.add(z3.Not(formula))
            return s.check() == z3.unsat

        def sub_cur(vals):
            return [(var, cfa.const(vals[name])) for name, var in zip(cfa.var_names, cfa.vars)]

        def sub_nxt(vals):
            return [(var, cfa.const(vals[name])) for name, var in zip(cfa.var_names, cfa.next_vars)]

        loc0, vals0 = trace[0]
        if loc0 != cfa.initial:
            return False, f"Local inicial inválido: {loc0}."
        if not check_true(z3.substitute(cfa.Pre, *sub_cur(vals0))):
            return False, f"Estado inicial não satisfaz Pre: {vals0}."

        for i in range(len(trace) - 1):
            src, v_src = trace[i]
            dst, v_dst = trace[i + 1]
            matching = [e for e in cfa.edges if e["src"] == src and e["dst"] == dst]
            if not matching:
                return False, f"Passo {i}: ramo inexistente {src} -> {dst}."
            e = matching[0]
            step_ok = z3.And(
                z3.substitute(cfa.transitions[src], *(sub_cur(v_src) + sub_nxt(v_dst))),
                z3.substitute(e["guard"], *sub_cur(v_dst)),
            )
            if not check_true(step_ok):
                return False, f"Passo {i} ({src} -> {dst}): transição ou guarda violada."

        last_loc, last_vals = trace[-1]
        if expect_error:
            if last_loc != "error":
                return False, f"Traço não termina em error (termina em {last_loc})."
        else:
            if last_loc == "stop":
                if not check_true(z3.Not(z3.substitute(cfa.Post, *sub_cur(last_vals)))):
                    return False, "Traço termina em stop mas satisfaz Post."
            elif last_loc != "error":
                return False, f"Traço termina em local não-violador: {last_loc}."

        return True, f"Traço válido ({len(trace) - 1} passos, termina em {last_loc})."


    def verify_model(chcs: dict, model: dict, timeout: float = 10.0) -> tuple[bool, list]:
        """
        Substitui cada incógnita pela fórmula do modelo (P_l em 'pre'; U_l = ~Q_l em 'pos')
        e confirma no Z3 que todas as CHCs são válidas.
        """
        cfa = chcs["cfa"]
        is_pos = chcs["orientation"] == "pos"

        def sub_pred_apps(expr):
            if not z3.is_app(expr):
                return expr
            decl = expr.decl()
            for loc, pred in chcs["preds"].items():
                if decl == pred:
                    args = [sub_pred_apps(ch) for ch in expr.children()]
                    m_inst = z3.substitute(model[loc], *zip(cfa.vars, args))
                    return z3.Not(m_inst) if is_pos else m_inst
            if expr.num_args() == 0:
                return expr
            return decl(*[sub_pred_apps(ch) for ch in expr.children()])

        failed = []
        for cl in chcs["clauses"]:
            imp = z3.Implies(cl["body"], cl["head"])
            imp_sub = sub_pred_apps(imp)
            s = z3.Then("simplify", "solve-eqs", "smt").solver()
            s.set("timeout", int(timeout * 1000))
            s.add(z3.Not(imp_sub))
            if s.check() != z3.unsat:
                failed.append(cl["name"])

        return len(failed) == 0, failed


    def _spacer_worker(
        chcs: dict, timeout: float, mem_mb: int, queue, apply_mem_limit: bool = True
    ) -> None:
        if apply_mem_limit:
            try:
                import resource as _res

                limit_bytes = mem_mb * 1024 * 1024
                _res.setrlimit(_res.RLIMIT_AS, (limit_bytes, limit_bytes))
            except Exception:
                pass

        try:
            cfa = chcs["cfa"]
            s = z3.SolverFor("HORN")
            s.set("timeout", int(timeout * 1000))
            for cl in chcs["clauses"]:
                s.add(cl["formula"])

            res = s.check()
            if res == z3.sat:
                m = s.model()
                sexprs = {}
                for loc, pred in chcs["preds"].items():
                    if m.get_interp(pred) is None:
                        sexprs[loc] = None
                    else:
                        val = m.eval(pred(*cfa.vars), model_completion=False)
                        sexprs[loc] = val.sexpr()
                queue.put(("sat", sexprs, None))
            elif res == z3.unsat:
                queue.put(("unsat", None, None))
            else:
                queue.put(("unknown", None, s.reason_unknown()))
        except Exception as exc:
            queue.put(("unknown", None, str(exc)))


    def spacer(chcs: dict, timeout: float = 5.0, mem_mb: int = 1536) -> dict:
        """Resolve um sistema de CHCs com o Spacer num processo isolado (quando 'fork' existe)."""
        import multiprocessing as _mp
        import time as _time

        cfa = chcs["cfa"]
        t0 = _time.perf_counter()

        _methods = _mp.get_all_start_methods()
        if "fork" in _methods:
            ctx = _mp.get_context("fork")
            queue = ctx.Queue()
            proc = ctx.Process(target=_spacer_worker, args=(chcs, timeout, mem_mb, queue, True))
            proc.start()
            proc.join(timeout + 1.0)
            dt = _time.perf_counter() - t0

            if proc.is_alive():
                proc.terminate()
                proc.join()
                return {
                    "status": "unknown",
                    "time": dt,
                    "model": None,
                    "counterexample": None,
                    "reason": f"timeout ({timeout:.1f}s)",
                }

            if queue.empty():
                return {
                    "status": "unknown",
                    "time": dt,
                    "model": None,
                    "counterexample": None,
                    "reason": f"limite de memória ({mem_mb} MB) ou falha interna (exitcode={proc.exitcode})",
                }

            status, sexprs, reason = queue.get()
        else:
            import queue as _q

            local_q = _q.Queue()
            _spacer_worker(chcs, timeout, mem_mb, local_q, apply_mem_limit=False)
            dt = _time.perf_counter() - t0
            status, sexprs, reason = local_q.get()

        if status == "sat":
            decls = {name: var.decl() for name, var in zip(cfa.var_names, cfa.vars)}
            extracted = {}
            for loc, sx in sexprs.items():
                if chcs["orientation"] == "pre":
                    extracted[loc] = (
                        z3.BoolVal(False)
                        if sx is None
                        else z3.parse_smt2_string(f"(assert {sx})", decls=decls)[0]
                    )
                else:
                    if sx is None:
                        if loc == "error":
                            extracted[loc] = z3.BoolVal(False)
                        elif loc == "stop":
                            extracted[loc] = cfa.Post
                        else:
                            extracted[loc] = z3.BoolVal(True)
                    else:
                        u_expr = z3.parse_smt2_string(f"(assert {sx})", decls=decls)[0]
                        extracted[loc] = z3.Not(u_expr)
            return {
                "status": "sat",
                "time": dt,
                "model": extracted,
                "counterexample": None,
                "reason": None,
            }

        if status == "unsat":
            cex = find_counterexample(cfa)
            return {
                "status": "unsat",
                "time": dt,
                "model": None,
                "counterexample": cex,
                "reason": None,
            }

        return {
            "status": "unknown",
            "time": dt,
            "model": None,
            "counterexample": None,
            "reason": reason,
        }

    return (
        chcs_pos,
        chcs_pre,
        find_counterexample,
        spacer,
        validate_trace,
        verify_model,
    )


@app.cell
def _(CFA, chcs_pos, chcs_pre, spacer, validate_trace, verify_model):
    _timeout = 4.0
    _cases = [
        ("BitVec", 2, 1, "seguro"),
        ("BitVec", 2, 2, "inseguro"),
        ("BitVec", 4, 9, "seguro"),
        ("BitVec", 4, 10, "inseguro"),
        ("BitVec", 6, 49, "seguro"),
        ("Int", 2, 1, "seguro"),
        ("Int", 4, 9, "seguro"),
        ("Int", 6, 49, "seguro"),
    ]

    _rows = [
        "| Tipo | $w$ | $B$ | Caso | Sistema | Resultado | Tempo (s) | Validação / Nota |",
        "| :--- | :---: | :---: | :--- | :--- | :---: | :---: | :--- |",
    ]

    _sample_models = {}

    for _kind, _w, _B, _label in _cases:
        _cfa = CFA(w=_w, B=_B, kind=_kind)
        for _sys_name, _builder in (("pre", chcs_pre), ("pos", chcs_pos)):
            _chcs = _builder(_cfa)
            _out = spacer(_chcs, timeout=_timeout)
            _st = _out["status"]
            _t = f"{_out['time']:.3f}"

            if _st == "sat":
                _ok, _failed = verify_model(_chcs, _out["model"])
                assert _ok, f"Modelo inválido em {_kind} w={_w} B={_B} ({_sys_name}): {_failed}"
                _note = "Modelo validado em todas as CHCs"
                if (_kind, _w, _B) == ("BitVec", 2, 1):
                    _sample_models[_sys_name] = _out["model"]
            elif _st == "unsat":
                assert _out["counterexample"] is not None, "Contraexemplo não encontrado."
                _ok, _msg = validate_trace(_cfa, _out["counterexample"])
                assert _ok, f"Traço inválido: {_msg}"
                _note = _msg
            else:
                _note = f"Limite: {_out['reason']}"

            _rows.append(
                f"| `{_kind}` | {_w} | {_B} | {_label} | `{_sys_name}` | `{_st}` | {_t} | {_note} |"
            )

    _model_lines = []
    for _sys_name, _mod in _sample_models.items():
        _prefix = "P" if _sys_name == "pre" else "Q"
        _model_lines.append(f"**Modelo obtido para `BitVec` ($w=2, B=1$) — `{_sys_name}`:**")
        for _loc, _expr in _mod.items():
            _model_lines.append(f"- `{_prefix}_{_loc}`: `{z3.simplify(_expr)}`")

    mo.md(
        "### Resultados do Spacer (`BitVec` vs `Int`)\n\n"
        + "\n".join(_rows)
        + "\n\n"
        + "\n".join(_model_lines)
    )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### 3.3. Documentação dos limites encontrados no Spacer
    1. **`BitVec` — assimetria entre `pre` ($P_\ell$) e `pos` ($Q_\ell = \neg U_\ell$) e crescimento de $w$:**
        - Na orientação `pre`, o Spacer resolve rapidamente (até cerca de um segundo na execução registada, variando consoante o hardware) os casos de $w = 2$ ($B = 1$ seguro: `sat`; $B = 2$ inseguro: `unsat`) e $w = 4$ ($B = 9$ seguro: `sat`; $B = 10$ inseguro: `unsat`), com modelos e traços de erro validados.
       - Na orientação `pos` (propagação *backward* a partir de $\neg\mathsf{Post}(X)$ e `error`), o Spacer refuta rapidamente $w = 2, B = 2$ (`unsat`), mas atinge os limites impostos (`timeout` de $4{,}0\text{ s}$ ou limite de memória, conforme a máquina) nos casos seguros ($w = 2, B = 1$ e $w = 4, B = 9$) e em $w = 4, B = 10$, devido ao *bit-blasting* da multiplicação de $2w + 1$ bits de $\neg\mathsf{Post}(X)$ propagada para trás.
       - A partir de $w = 6$ ($B = 49$), o crescimento exponencial do espaço de estados ($2^{4w} = 2^{24}$ configurações) faz o Spacer atingir os limites de memória (`1536 MB`) ou de tempo (`timeout` de $4{,}0\text{ s}$) em ambas as orientações (`pre` e `pos`).
    2. **Aritmética inteira (`Int`) — assimetria oposta entre `pre` e `pos`:**
       - Na orientação `pre`, o Spacer devolve `unknown` (atingindo o `timeout` de $4{,}0\text{ s}$) em todos os $w \in \{2, 4, 6\}$: como a interpolação sobre inteiros opera em aritmética linear (LIA), não sintetiza para a frente o invariante não-linear $s = (r + 1)^2$ necessário para implicar $\mathsf{Post}(X) \equiv r^2 \le n < (r + 1)^2$ em `stop` (aritmética inteira não-linear, NIA).
       - Na orientação `pos`, pelo contrário, o Spacer devolveu **`sat`** em todas as instâncias testadas ($w \in \{2, 4, 6\}$, em menos de $0{,}2\text{ s}$ na execução registada), com os respetivos modelos formalmente validados por `verify_model`. Como hipótese explicativa para este comportamento, ao propagar para trás a partir de `error` e `stop` ao longo de um número finito de iterações, a consulta inicial $\mathsf{Pre}(X) \land U_{\mathsf{system}}(X) \implies \bot$ substitui $r, s, t := 0, 1, 1$, reduzindo os termos quadráticos a constantes concretas e tornando o problema tratável em LIA.
       - Na Secção 4, a verificação direta de uma interpretação candidata $M(P_\ell)$ nas próprias CHCs supera o limite de $w \ge 6$ em `BitVec` e a não-linearidade de `chcs_pre` em `Int`, escalando até $w = 64$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ---

    ## 4. Alínea 3 (R3) e Extensões Opcionais: Limite $B_{\max}(w)$, Escala e Variante com Sinal

    ### 4.1. Dedução de $B_{\max}(w)$ (sem sinal)
    Como $w \ge 2$ é par, seja $h = 2^{w/2} \in \mathbb{N}$ ($h \ge 2$), de modo que o maior inteiro sem sinal representável em $w$ bits é $M = 2^w - 1 = h^2 - 1$.

    1. **Menor iteração $k$ onde ocorre *overflow*:** Na iteração $k \ge 0$ (Lema L1: $r = k$, $s = (k + 1)^2$, $t = 2k + 1$), a soma em `body` produz $s + t' = (k + 2)^2$. Ocorre *overflow* se e só se:
       $$(k + 2)^2 > h^2 - 1 \iff (k + 2)^2 \ge h^2 \iff k + 2 \ge h \iff k \ge h - 2.$$
       Logo, o menor índice de iteração que provoca *overflow* é $k_{\min} = h - 2$.
    2. **Menor *input* $n$ e limite $B_{\max}(w)$:** Entrar no ciclo em $k_{\min} = h - 2$ exige $n \ge (k_{\min} + 1)^2 = (h - 1)^2$. Como a pré-condição exige $0 \le n < B$ (estrita), tem-se:
       $$B_{\max}(w) = \left(2^{w/2} - 1\right)^2.$$
       Exemplos: $B_{\max}(2) = 1$, $B_{\max}(4) = 9$, $B_{\max}(6) = 49$, $B_{\max}(8) = 225$.

    ### 4.2. Verificação de Interpretação Candidata nas CHCs (`BitVec` e `Int`)
    Quando o Spacer atinge limites computacionais ($w \ge 6$ ou aritmética não-linear), verifica-se uma interpretação candidata $M(P_\ell)$ diretamente nas cláusulas de `chcs_pre(cfa)` (`verify_model`), conforme o Capítulo 4 (3.ª parte):
    - **Diretamente sobre `BitVec` / `SignedBitVec` ($w \le 12$):** Estendendo as variáveis a $2w + 1$ bits (`ZeroExt` ou `SignExt`), valida-se o modelo candidato diretamente nas CHCs do CFA de vetores de bits, fechando qualquer lacuna sem depender apenas da tradução para `Int`.
    - **Sobre `Int` com limite explícito $M$ (todos os $w$, incluindo $w \in \{32, 64\}$):** Como $\mathsf{no\_ovf}(X)$ impede qualquer *wrap-around* modular em $r + 1$, $t + 2$ e $s + t + 2$, as operações sobre vetores de $w$ bits dentro de $[0, M]$ coincidem exatamente com a aritmética inteira limitada por $M$.

    ### 4.3. Insegurança para $B = B_{\max}(w) + 1$
    Quando $B = B_{\max}(w) + 1$, o valor $n = B_{\max}(w) = (h - 1)^2$ satisfaz $\mathsf{Pre}(X)$. Pelo Lema L1, após $k = h - 2$ iterações sem erro o programa atinge `head` no estado alcançável:
    $$X_{\mathsf{ovf}} = \big(r = h - 2,\; s = (h - 1)^2,\; t = 2h - 3,\; n = (h - 1)^2\big),$$
    onde $s \le n$ é verdadeira mas $s + (t + 2) = h^2 > h^2 - 1 = M$, disparando a guarda de `head -> error`. Na secção 4 (bloco de verificação de R3), testa-se o Spacer para $B_{\max}(w) + 1$ em todos os $w \in \{2, 4, 6, 8, 10, 12\}$ e extrai-se/valida-se o traço concreto até `error` (via Spacer para $w \le 4$ e via BMC quando o Spacer devolve `unknown` para $w \ge 6$).

    ---

    ### 4.4. Extensão Opcional 1: Escala ($w = 32$ e $w = 64$)
    - **O que limita cada abordagem:**
      - *Força bruta em Python:* inviável para $w \ge 32$ ($2^{32} \approx 4{,}3 \times 10^9$ e $2^{64} \approx 1{,}8 \times 10^{19}$ valores de $n$).
      - *Spacer em `BitVec`:* limitado a $w \le 4$ pelo crescimento exponencial do espaço de estados ($2^{4w}$) e pelo *bit-blasting* da multiplicação de $2w + 1$ bits.
      - *Modelo candidato nas CHCs (`Int` com `M = 2^w - 1`):* escala para $w = 32$ e $w = 64$, pois a verificação reduz-se a fórmulas sem quantificadores sobre inteiros. Para a insegurança com $B_{\max}(w) + 1$, a alcançabilidade do estado crítico $X_{\mathsf{ovf}}$ (após $k = h - 2$ iterações) é **argumentada matematicamente pelo Lema L1** (Secção 4.3), enquanto o código verifica mecanicamente no Z3 que $X_{\mathsf{ovf}}$ satisfaz $\mathsf{Pre}(X)$ e dispara a guarda de transição `head -> error`.

    ### 4.5. Extensão Opcional 2: Variante com sinal (complemento para dois)
    Com inteiros com sinal de $w$ bits em complemento para dois, o maior valor positivo representável é $M_{\mathsf{signed}} = 2^{w-1} - 1$. Como $w - 1$ é ímpar, $2^{w-1}$ nunca é quadrado perfeito; tomando $h_s = \lceil 2^{(w-1)/2} \rceil = \lfloor\sqrt{2^{w-1}}\rfloor + 1$, tem-se $(h_s - 1)^2 \le M_{\mathsf{signed}} < h_s^2$. O primeiro *overflow* ocorre para $k_{\min} = h_s - 2$ e $n = (h_s - 1)^2$, logo:
    $$B_{\max}^{\mathsf{signed}}(w) = \left(\lceil 2^{(w-1)/2} \rceil - 1\right)^2 = \left(\lfloor\sqrt{2^{w-1}}\rfloor\right)^2.$$
    Exemplos: $B_{\max}^{\mathsf{signed}}(2) = 1$, $B_{\max}^{\mathsf{signed}}(4) = 4$, $B_{\max}^{\mathsf{signed}}(6) = 25$, $B_{\max}^{\mathsf{signed}}(8) = 121$. Como $r \ge 0$, $s \ge 1$ e $t \ge 1$ nas execuções acessíveis (L1–L2), não ocorre *underflow* negativo.
    """)
    return


@app.cell
def _(
    CFA,
    chcs_pre,
    find_counterexample,
    spacer,
    validate_trace,
    verify_model,
):
    def B_max(w: int) -> int:
        """Devolve o maior B em função de w (par >= 2) para inteiros sem sinal."""
        if w < 2 or w % 2 != 0:
            raise ValueError("w deve ser um inteiro par >= 2.")
        h = 1 << (w // 2)
        return (h - 1) ** 2


    def B_max_signed(w: int) -> int:
        """Devolve o maior B em função de w (par >= 2) para inteiros com sinal (complemento para dois)."""
        if w < 2 or w % 2 != 0:
            raise ValueError("w deve ser um inteiro par >= 2.")
        h_s = math.isqrt(1 << (w - 1)) + 1
        return (h_s - 1) ** 2


    def run_program_exact(n: int, w: int) -> tuple[bool, int]:
        """Execução exata sem sinal (overflow > 2^w - 1)."""
        M = (1 << w) - 1
        r, s, t = 0, 1, 1
        while s <= n:
            r = r + 1
            t = t + 2
            if t > M:
                return True, r
            s = s + t
            if s > M:
                return True, r
        return False, r


    def run_program_signed_exact(n: int, w: int) -> tuple[bool, int]:
        """Execução exata com sinal em complemento para dois (overflow > 2^(w-1) - 1)."""
        M_signed = (1 << (w - 1)) - 1
        r, s, t = 0, 1, 1
        while s <= n:
            r = r + 1
            t = t + 2
            if t > M_signed:
                return True, r
            s = s + t
            if s > M_signed:
                return True, r
        return False, r


    def modelo_candidato(cfa: CFA) -> dict:
        """Constrói a interpretação candidata M(P_l) para verificar chcs_pre(cfa) em Int."""
        r, s, t, n = cfa.vars
        h_lim = math.isqrt(cfa.M) + 1
        inv_head = z3.And(
            r >= 0,
            r <= h_lim - 2,
            t == 2 * r + 1,
            s == (r + 1) * (r + 1),
            r * r <= n,
            cfa.Pre,
        )
        inv_body = z3.And(
            inv_head,
            r <= h_lim - 3,
            cfa.le(s, n),
            cfa.no_ovf,
        )
        return {
            "system": cfa.Pre,
            "head": inv_head,
            "body": inv_body,
            "stop": z3.And(inv_head, cfa.gt(s, n)),
            "error": z3.BoolVal(False),
        }


    def modelo_candidato_bv(cfa: CFA) -> dict:
        """Constrói a interpretação candidata M(P_l) diretamente sobre BitVec ou SignedBitVec."""
        r, s, t, n = cfa.vars
        w = cfa.w
        h_lim = math.isqrt(cfa.M) + 1
        ext = z3.ZeroExt if cfa.kind == "BitVec" else z3.SignExt
        r_e = ext(w + 1, r)
        s_e = ext(w + 1, s)
        t_e = ext(w + 1, t)
        n_e = ext(w + 1, n)
        one_e = z3.BitVecVal(1, 2 * w + 1)
        two_e = z3.BitVecVal(2, 2 * w + 1)
        h2_e = z3.BitVecVal(h_lim - 2, 2 * w + 1)
        h1_e = z3.BitVecVal(h_lim - 1, 2 * w + 1)

        if cfa.kind == "BitVec":
            inv_head = z3.And(
                z3.ULE(r_e, h2_e),
                t_e == two_e * r_e + one_e,
                s_e == (r_e + one_e) * (r_e + one_e),
                z3.ULE(r_e * r_e, n_e),
                cfa.Pre,
            )
            inv_body = z3.And(
                inv_head,
                z3.ULT(r_e + one_e, h1_e),
                cfa.le(s, n),
                cfa.no_ovf,
            )
        else:
            zero_e = z3.BitVecVal(0, 2 * w + 1)
            inv_head = z3.And(
                r_e >= zero_e,
                r_e <= h2_e,
                t_e == two_e * r_e + one_e,
                s_e == (r_e + one_e) * (r_e + one_e),
                r_e * r_e <= n_e,
                cfa.Pre,
            )
            inv_body = z3.And(
                inv_head,
                r_e + one_e < h1_e,
                cfa.le(s, n),
                cfa.no_ovf,
            )

        return {
            "system": cfa.Pre,
            "head": inv_head,
            "body": inv_body,
            "stop": z3.And(inv_head, cfa.gt(s, n)),
            "error": z3.BoolVal(False),
        }


    _bf_rows = [
        "| $w$ | $M = 2^w - 1$ | $B_{\\max}(w)$ | Caso $n = 0$ | Menor $n$ com *overflow* | Inputs seguros validados vs `math.isqrt` |",
        "| :---: | :---: | :---: | :---: | :---: | :---: |",
    ]

    for _w in (2, 4, 6, 8, 10, 12):
        _M = (1 << _w) - 1
        _bmax = B_max(_w)
        _first_ovf = None
        _safe_count = 0

        _ovf0, _r0 = run_program_exact(0, _w)
        assert not _ovf0 and _r0 == 0

        for _n in range(1 << _w):
            _ovf, _r = run_program_exact(_n, _w)
            if _ovf:
                if _first_ovf is None:
                    _first_ovf = _n
            else:
                assert _r == math.isqrt(_n)
                _safe_count += 1

        assert _first_ovf == _bmax and _safe_count == _bmax
        _bf_rows.append(
            f"| {_w} | {_M} | {_bmax} | `r=0` (ok) | {_first_ovf} | {_safe_count} / {1 << _w} (100% ok) |"
        )

    _r3_rows = [
        "| $w$ | $B_{\\max}(w)$ | Prova Segurança ($B = B_{\\max}$) | Prova Insegurança ($B = B_{\\max} + 1$) | Validação do Traço de Erro |",
        "| :---: | :---: | :--- | :--- | :--- |",
    ]

    _error_trace_w4 = None
    for _w in (2, 4, 6, 8, 10, 12):
        _bmax = B_max(_w)
        _h = 1 << (_w // 2)

        _cfa_bv_safe = CFA(w=_w, B=_bmax, kind="BitVec")
        _ok_bv_c, _fail_bv_c = verify_model(
            chcs_pre(_cfa_bv_safe), modelo_candidato_bv(_cfa_bv_safe), timeout=5.0
        )
        assert _ok_bv_c, f"Modelo candidato BitVec falhou em w={_w}: {_fail_bv_c}"

        _cfa_int_safe = CFA(w=_w, B=_bmax, kind="Int")
        _ok_c, _failed_c = verify_model(chcs_pre(_cfa_int_safe), modelo_candidato(_cfa_int_safe))
        assert _ok_c, f"Modelo candidato Int falhou em w={_w}: {_failed_c}"

        if _w in (2, 4):
            _res_safe = spacer(chcs_pre(_cfa_bv_safe), timeout=4.0)
            if _res_safe["status"] == "sat":
                _ok_m, _ = verify_model(chcs_pre(_cfa_bv_safe), _res_safe["model"])
                assert _ok_m
                _sec_desc = "Spacer `BitVec` `sat` + Modelo candidato `BitVec`/`Int`"
            else:
                _sec_desc = f"Spacer `{_res_safe['status']}` $\\to$ Modelo candidato `BitVec`/`Int`"
        else:
            _sec_desc = "Modelo candidato validado em `BitVec` e `Int`"

        _cfa_bv_unsafe = CFA(w=_w, B=_bmax + 1, kind="BitVec")
        _res_unsafe = spacer(chcs_pre(_cfa_bv_unsafe), timeout=4.0 if _w <= 4 else 2.0)
        if _res_unsafe["status"] == "unsat":
            _tr = _res_unsafe["counterexample"]
            _insec_desc = f"Spacer `unsat` ($B = {_bmax + 1}$)"
        else:
            _tr = find_counterexample(_cfa_bv_unsafe, max_steps=2 * _h + 4)
            _insec_desc = f"Spacer `{_res_unsafe['status']}` $\\to$ BMC ($B = {_bmax + 1}$)"

        assert _tr is not None
        _ok_t, _msg_t = validate_trace(_cfa_bv_unsafe, _tr, expect_error=True)
        assert _ok_t, _msg_t
        if _w == 4:
            _error_trace_w4 = _tr

        _r3_rows.append(f"| {_w} | {_bmax} | {_sec_desc} | {_insec_desc} | {_msg_t} |")

    _scale_rows = [
        "| $w$ | $B_{\\max}(w)$ | Segurança ($B = B_{\\max}$) via CHCs | Insegurança ($B = B_{\\max} + 1$) via Lema L1 + Z3 |",
        "| :---: | :---: | :--- | :--- |",
    ]
    for _w in (32, 64):
        _bmax = B_max(_w)
        _h = 1 << (_w // 2)
        _cfa_sc_safe = CFA(w=_w, B=_bmax, kind="Int")
        _ok_sc, _failed_sc = verify_model(chcs_pre(_cfa_sc_safe), modelo_candidato(_cfa_sc_safe))
        assert _ok_sc, f"Modelo candidato falhou na escala w={_w}: {_failed_sc}"

        _cfa_sc_un = CFA(w=_w, B=_bmax + 1, kind="BitVec")
        _edge_err = [e for e in _cfa_sc_un.edges if e["src"] == "head" and e["dst"] == "error"][0]
        _sub_ovf = [
            (_cfa_sc_un.r, _cfa_sc_un.const(_h - 2)),
            (_cfa_sc_un.s, _cfa_sc_un.const((_h - 1) ** 2)),
            (_cfa_sc_un.t, _cfa_sc_un.const(2 * _h - 3)),
            (_cfa_sc_un.n, _cfa_sc_un.const((_h - 1) ** 2)),
        ]
        _sv_un = z3.Solver()
        _sv_un.add(z3.Not(z3.substitute(z3.And(_cfa_sc_un.Pre, _edge_err["guard"]), *_sub_ovf)))
        assert _sv_un.check() == z3.unsat

        _scale_rows.append(
            f"| {_w} | {_bmax} | Modelo candidato validado em todas as CHCs | $X_{{\\mathsf{{ovf}}}}$ alcançável (L1, $k={_h - 2}$) dispara `head -> error` |"
        )

    _signed_rows = [
        "| $w$ | $M_{\\mathsf{signed}}$ | $B_{\\max}^{\\mathsf{signed}}(w)$ | Força Bruta ($0 \\le n \\le M_{\\mathsf{signed}}$) | Prova Segurança ($B = B_{\\max}^{\\mathsf{signed}}$) | Prova Insegurança ($B = B_{\\max}^{\\mathsf{signed}} + 1$) |",
        "| :---: | :---: | :---: | :---: | :--- | :--- |",
    ]
    for _w in (2, 4, 6, 8, 10, 12, 32, 64):
        _ms = (1 << (_w - 1)) - 1
        _bs = B_max_signed(_w)
        _hs = math.isqrt(1 << (_w - 1)) + 1

        if _w <= 12:
            _first_ovf_s = None
            _safe_s = 0
            for _n in range(_ms + 1):
                _ovf_s, _r_s = run_program_signed_exact(_n, _w)
                if _ovf_s:
                    if _first_ovf_s is None:
                        _first_ovf_s = _n
                else:
                    assert _r_s == math.isqrt(_n)
                    _safe_s += 1
            assert _first_ovf_s == _bs and _safe_s == _bs
            _bf_s_txt = f"{_safe_s} / {_ms + 1} (ok)"

            _cfa_sbv_safe = CFA(w=_w, B=_bs, kind="SignedBitVec")
            _ok_sbv_c, _fail_sbv_c = verify_model(
                chcs_pre(_cfa_sbv_safe), modelo_candidato_bv(_cfa_sbv_safe), timeout=5.0
            )
            assert _ok_sbv_c, f"Modelo candidato SignedBitVec falhou em w={_w}: {_fail_sbv_c}"
        else:
            _bf_s_txt = "—"

        _cfa_s_int = CFA(w=_w, B=_bs, kind="Int", M_override=_ms)
        _ok_cs, _fail_cs = verify_model(chcs_pre(_cfa_s_int), modelo_candidato(_cfa_s_int))
        assert _ok_cs, f"Modelo candidato Int com sinal falhou em w={_w}: {_fail_cs}"

        if _w in (2, 4):
            _res_sbv_safe = spacer(chcs_pre(_cfa_sbv_safe), timeout=4.0)
            if _res_sbv_safe["status"] == "sat":
                _ok_ms, _ = verify_model(chcs_pre(_cfa_sbv_safe), _res_sbv_safe["model"])
                assert _ok_ms
                _sec_s_txt = "Spacer `SignedBitVec` `sat` + CHCs válidas"
            else:
                _sec_s_txt = f"Spacer `{_res_sbv_safe['status']}` $\\to$ Modelo candidato válido"

            _cfa_sbv_un = CFA(w=_w, B=_bs + 1, kind="SignedBitVec")
            _res_sbv_un = spacer(chcs_pre(_cfa_sbv_un), timeout=4.0)
            if _res_sbv_un["status"] == "unsat":
                _tr_s = _res_sbv_un["counterexample"]
                _prefix_s = "Spacer `unsat`"
            else:
                _tr_s = find_counterexample(_cfa_sbv_un, max_steps=2 * _hs + 4)
                _prefix_s = f"Spacer `{_res_sbv_un['status']}` $\\to$ BMC"
            _ok_ts, _msg_ts = validate_trace(_cfa_sbv_un, _tr_s, expect_error=True)
            assert _ok_ts, _msg_ts
            _insec_s_txt = f"{_prefix_s} ({_msg_ts})"
        elif _w <= 12:
            _sec_s_txt = "Modelo candidato validado em `SignedBitVec` e `Int`"
            _cfa_sbv_un = CFA(w=_w, B=_bs + 1, kind="SignedBitVec")
            _res_sbv_un = spacer(chcs_pre(_cfa_sbv_un), timeout=1.5)
            if _res_sbv_un["status"] == "unsat":
                _tr_s = _res_sbv_un["counterexample"]
                _prefix_s = "Spacer `unsat`"
            else:
                _tr_s = find_counterexample(_cfa_sbv_un, max_steps=2 * _hs + 4)
                _prefix_s = f"Spacer `{_res_sbv_un['status']}` $\\to$ BMC"
            _ok_ts, _msg_ts = validate_trace(_cfa_sbv_un, _tr_s, expect_error=True)
            assert _ok_ts, _msg_ts
            _insec_s_txt = f"{_prefix_s} ({_msg_ts})"
        else:
            _sec_s_txt = "Modelo candidato validado nas CHCs (`Int`)"
            _cfa_sbv_un = CFA(w=_w, B=_bs + 1, kind="SignedBitVec")
            _edge_err_s = [e for e in _cfa_sbv_un.edges if e["src"] == "head" and e["dst"] == "error"][0]
            _sub_ovf_s = [
                (_cfa_sbv_un.r, _cfa_sbv_un.const(_hs - 2)),
                (_cfa_sbv_un.s, _cfa_sbv_un.const((_hs - 1) ** 2)),
                (_cfa_sbv_un.t, _cfa_sbv_un.const(2 * _hs - 3)),
                (_cfa_sbv_un.n, _cfa_sbv_un.const((_hs - 1) ** 2)),
            ]
            _sv_uns = z3.Solver()
            _sv_uns.add(
                z3.Not(z3.substitute(z3.And(_cfa_sbv_un.Pre, _edge_err_s["guard"]), *_sub_ovf_s))
            )
            assert _sv_uns.check() == z3.unsat
            _insec_s_txt = f"$X_{{\\mathsf{{ovf}}}}$ alcançável (L1, $k={_hs - 2}$) dispara `head -> error`"

        _signed_rows.append(
            f"| {_w} | {_ms} | {_bs} | {_bf_s_txt} | {_sec_s_txt} | {_insec_s_txt} |"
        )

    _trace_lines = [
        "| Passo | Local | $r$ | $s$ | $t$ | $n$ |",
        "| :---: | :--- | :---: | :---: | :---: | :---: |",
    ]
    for _idx, (_loc, _vals) in enumerate(_error_trace_w4):
        _trace_lines.append(
            f"| {_idx} | `{_loc}` | {_vals['r']} | {_vals['s']} | {_vals['t']} | {_vals['n']} |"
        )

    mo.md(
        "### Verificação exaustiva sem sinal ($w \\in \\{2, 4, 6, 8, 10, 12\\}$)\n\n"
        + "\n".join(_bf_rows)
        + "\n\n### Provas de segurança ($B_{\\max}$) e insegurança ($B_{\\max} + 1$) por $w$\n\n"
        + "\n".join(_r3_rows)
        + "\n\n### Extensão Opcional 1: Escala ($w \\in \\{32, 64\\}$)\n\n"
        + "\n".join(_scale_rows)
        + "\n\n### Extensão Opcional 2: Variante com sinal em complemento para dois (`SignedBitVec`)\n\n"
        + "\n".join(_signed_rows)
        + "\n\n### Traço concreto até `error` para $w = 4, B = 10$ ($n = 9$, sem sinal)\n\n"
        + "\n".join(_trace_lines)
    )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ---

    ## 5. Alínea 4 (R4): Terminação do programa

    ### 5.1. Função de *ranking* $\rho(X)$ e ausência de *underflow* / *overflow*
    Para provar que o ciclo `head -> body -> head` não admite execuções infinitas, define-se sobre o local `head` a função de *ranking* protegida:
    $$\rho(r, s, t, n) = \begin{cases} n - s + 1, & \text{se } s \le n \\ 0, & \text{se } s > n \end{cases}$$

    - **Necessidade da guarda em `BitVec` sem sinal:** Na última iteração do ciclo, a soma atualizada $s' = s + t'$ ultrapassa $n$ ($s' > n$). Em aritmética modular sem sinal de $w$ bits, a subtração $n - s'$ sofreria *underflow* (*wrap-around*) para $2^w + n - s' \approx M$, quebrando $\rho(X') < \rho(X)$. Com a guarda $\mathsf{If}(s \le n,\, n - s + 1,\, 0)$, assim que $s' > n$ obtém-se $\rho(X') = 0 < 1 \le \rho(X)$.
    - **Boa definição em $w$ bits:** Em qualquer estado acessível de `head` com $s \le n$, o Lema L1 garante $s = (r + 1)^2 \ge 1$, e como $n \le M$, vale $1 \le s \le n \le M$. Logo $0 \le n - s \le M - 1$ e $1 \le n - s + 1 \le M$ (sem *underflow* nem *overflow*).

    ### 5.2. Relação entre `Int` na terminação e na correção parcial
    Ao contrário de `chcs_pre` na Alínea 2 — onde $\mathsf{Post}(X) \equiv r^2 \le n < (r + 1)^2$ exige sintetizar o invariante quadrático $s = (r + 1)^2$ —, a condição de terminação $\rho(X) \ge 1 \land \rho(X') < \rho(X)$ sob $s \le n$ é **puramente linear** ($n - s + 1 \ge 1$ e $n - (s + t + 2) + 1 < n - s + 1 \iff t + 2 > 0$). Por essa razão, na tabela abaixo o Spacer resolve diretamente com **`sat`** (modelos LIA validados) todas as instâncias de `Int` para $w \in \{2, 4, 6, 8, 12\}$ ($B = 2^w$), bastando-lhe sintetizar um invariante linear simples como $s \ge 1 \land t \ge 1$ (mantendo-se no código um *fallback* defensivo caso um solver devolvesse `unknown`).

    ### 5.3. Argumento completo de terminação (válido para qualquer $B$)
    1. **Restrição aos estados acessíveis:** Para estados arbitrários inalcançáveis (e.g. $t = 2^w - 2$), a atualização de $t$ poderia dar a volta. Restringindo ao invariante indutivo de acessibilidade em `head`, $I_{\mathsf{head}}(X) \equiv t = 2r + 1 \land s = (r + 1)^2 \land r^2 \le n$ (válido em `head` para **qualquer** $B$, mesmo $B > B_{\max}(w)$), tem-se sempre $t' = t + 2 \ge 3$ e $s' = s + t' > s$.
    2. **Não-negatividade e decréscimo estrito:** Em toda a iteração completa (`head -> body -> head`) onde $s \le n$:
       - $\rho(X) = n - s + 1 \ge 1 > 0$;
       - se $s' \le n$, então $\rho(X') = n - s' + 1 < n - s + 1 = \rho(X)$;
       - se $s' > n$, então $\rho(X') = 0 < 1 \le \rho(X)$.
    3. **Bem-fundamento e ausência de bloqueio:** Como $(\mathbb{N}, <)$ é bem-fundado, o ciclo executa no máximo um número finito de iterações. Como as guardas dos locais não terminais (`system`, `head`, `body`) são exaustivas e os locais terminais (`stop`, `error`) são absorventes, **o programa termina sempre** para qualquer entrada $n \in [0, 2^w - 1]$ e qualquer limite $B$.
    """)
    return


@app.cell
def _(CFA, spacer, verify_model):
    def ranking_expr(cfa: CFA):
        """Devolve a expressão Z3 de rho(X) = If(s <= n, n - s + 1, 0) para o CFA dado."""
        return z3.If(
            cfa.le(cfa.s, cfa.n),
            cfa.n - cfa.s + cfa.const(1),
            cfa.const(0),
        )


    def build_term_chcs(cfa: CFA, inv_head=None) -> dict:
        """
        Constrói o sistema de CHCs de terminação reutilizando diretamente cfa.Pre,
        cfa.wp e o ramo head -> body de cfa.edges.
        """
        r, s, t, n = cfa.vars
        sorts = [cfa.sort] * 4 + [z3.BoolSort()]
        R_head = z3.Function(f"R_head_{cfa.kind}_w{cfa.w}", *sorts)

        edge_hb = [e for e in cfa.edges if e["src"] == "head" and e["dst"] == "body"][0]
        rho_cur = ranking_expr(cfa)
        rho_nxt = cfa.wp("body", rho_cur)

        if cfa.kind == "BitVec":
            no_wrap = z3.And(
                z3.BVSubNoUnderflow(n, s, False),
                z3.BVAddNoOverflow(n - s, cfa.const(1), False),
            )
            ranking_ok = z3.And(
                no_wrap,
                z3.UGE(rho_cur, cfa.const(1)),
                z3.ULT(rho_nxt, rho_cur),
            )
        else:
            ranking_ok = z3.And(
                rho_cur >= 1,
                rho_nxt >= 0,
                rho_nxt < rho_cur,
            )

        inv_guard = inv_head if inv_head is not None else z3.BoolVal(True)
        qvars = list(cfa.vars)

        clauses = [
            {
                "name": "init_head",
                "vars": qvars,
                "body": cfa.Pre,
                "head": cfa.wp("system", R_head(*cfa.vars)),
                "formula": z3.ForAll(
                    qvars, z3.Implies(cfa.Pre, cfa.wp("system", R_head(*cfa.vars)))
                ),
            },
            {
                "name": "step_head",
                "vars": qvars,
                "body": z3.And(R_head(*cfa.vars), inv_guard, edge_hb["guard"]),
                "head": cfa.wp("body", R_head(*cfa.vars)),
                "formula": z3.ForAll(
                    qvars,
                    z3.Implies(
                        z3.And(R_head(*cfa.vars), inv_guard, edge_hb["guard"]),
                        cfa.wp("body", R_head(*cfa.vars)),
                    ),
                ),
            },
            {
                "name": "ranking_decreases",
                "vars": qvars,
                "body": z3.And(
                    R_head(*cfa.vars), inv_guard, edge_hb["guard"], z3.Not(ranking_ok)
                ),
                "head": z3.BoolVal(False),
                "formula": z3.ForAll(
                    qvars,
                    z3.Implies(
                        z3.And(
                            R_head(*cfa.vars), inv_guard, edge_hb["guard"], z3.Not(ranking_ok)
                        ),
                        z3.BoolVal(False),
                    ),
                ),
            },
        ]

        return {
            "cfa": cfa,
            "orientation": "pre",
            "preds": {"head": R_head},
            "clauses": clauses,
        }


    def _bv_inv_head(cfa: CFA):
        w = cfa.w
        r_e = z3.ZeroExt(w + 1, cfa.r)
        s_e = z3.ZeroExt(w + 1, cfa.s)
        t_e = z3.ZeroExt(w + 1, cfa.t)
        n_e = z3.ZeroExt(w + 1, cfa.n)
        return z3.And(
            t_e == 2 * r_e + 1,
            s_e == (r_e + 1) * (r_e + 1),
            z3.ULE(r_e * r_e, n_e),
        )


    def _z3_check_valid(formula) -> bool:
        sv = z3.Solver()
        sv.set("timeout", 4000)
        sv.add(z3.Not(formula))
        return sv.check() == z3.unsat


    _term_rows = [
        "| Domínio | Instância Testada | Método | Resultado | Detalhe Verificado |",
        "| :--- | :---: | :--- | :---: | :--- |",
    ]

    for _w in (2, 4, 6, 8, 12):
        _cfa_i = CFA(w=_w, B=(1 << _w), kind="Int")
        _chcs_i = build_term_chcs(_cfa_i)
        _out_i = spacer(_chcs_i, timeout=4.0)
        if _out_i["status"] == "sat":
            _ok_i, _ = verify_model(_chcs_i, _out_i["model"])
            assert _ok_i
            _term_rows.append(
                f"| `Int` | $w = {_w},\\; B = 2^{{{_w}}}$ | CHCs + Spacer | `sat` | Modelo LIA validado: $\\rho(X) \\ge 1$ e $\\rho(X') < \\rho(X)$ |"
            )
        else:
            _lin_cand = {"head": z3.And(_cfa_i.s >= 1, _cfa_i.t >= 1, _cfa_i.Pre)}
            _ok_fb, _ = verify_model(_chcs_i, _lin_cand)
            assert _ok_fb
            _term_rows.append(
                f"| `Int` | $w = {_w},\\; B = 2^{{{_w}}}$ | CHCs + Fallback LIA | Válido | Invariante $s \\ge 1 \\land t \\ge 1$ validado nas CHCs |"
            )

    for _w in (2, 4, 6, 8):
        _cfa_bv = CFA(w=_w, B=(1 << _w), kind="BitVec")
        _inv_bv = _bv_inv_head(_cfa_bv)
        _inv_bv_nxt = _cfa_bv.wp("body", _inv_bv)
        _edge_hb = [e for e in _cfa_bv.edges if e["src"] == "head" and e["dst"] == "body"][0]

        _rho_c = ranking_expr(_cfa_bv)
        _rho_n = _cfa_bv.wp("body", _rho_c)
        _rank_bv = z3.And(
            z3.BVSubNoUnderflow(_cfa_bv.n, _cfa_bv.s, False),
            z3.BVAddNoOverflow(_cfa_bv.n - _cfa_bv.s, _cfa_bv.const(1), False),
            z3.UGE(_rho_c, _cfa_bv.const(1)),
            z3.ULT(_rho_n, _rho_c),
        )

        assert _z3_check_valid(z3.Implies(_cfa_bv.Pre, _cfa_bv.wp("system", _inv_bv)))
        assert _z3_check_valid(
            z3.Implies(z3.And(_inv_bv, _edge_hb["guard"]), z3.And(_inv_bv_nxt, _rank_bv))
        )

        if _w in (2, 4):
            _chcs_bv = build_term_chcs(_cfa_bv, inv_head=_inv_bv)
            _out_bv = spacer(_chcs_bv, timeout=4.0)
            if _out_bv["status"] == "sat":
                _ok_bv, _ = verify_model(_chcs_bv, _out_bv["model"])
                assert _ok_bv
                _term_rows.append(
                    f"| `BitVec` | $w = {_w},\\; B = 2^{{{_w}}}$ | CHCs + Spacer + Indução | `sat` | Modelo CHC validado + sem *overflow/underflow* em $\\rho$ |"
                )
                continue

        _term_rows.append(
            f"| `BitVec` | $w = {_w},\\; B = 2^{{{_w}}}$ | Indução Z3 sobre $I_{{\\mathsf{{head}}}}$ | Provada | $I_{{\\mathsf{{head}}}}$ preservado + $\\rho(X) \\ge 1$ + $\\rho(X') < \\rho(X)$ |"
        )

    _ri, _si, _ti, _ni = z3.Ints("ri si ti ni")
    _rni, _sni, _tni, _nni = z3.Ints("rni sni tni nni")
    _Inv_u = z3.And(_ti == 2 * _ri + 1, _si == (_ri + 1) * (_ri + 1), _ri >= 0, _ri * _ri <= _ni)
    _Step_u = z3.And(
        _si <= _ni,
        _rni == _ri + 1,
        _tni == _ti + 2,
        _sni == _si + _ti + 2,
        _nni == _ni,
    )
    _rho_u = z3.If(_si <= _ni, _ni - _si + 1, 0)
    _rho_nu = z3.If(_sni <= _nni, _nni - _sni + 1, 0)

    assert _z3_check_valid(
        z3.Implies(
            _ni >= 0,
            z3.substitute(_Inv_u, (_ri, z3.IntVal(0)), (_si, z3.IntVal(1)), (_ti, z3.IntVal(1))),
        )
    )
    assert _z3_check_valid(
        z3.Implies(
            z3.And(_Inv_u, _Step_u),
            z3.And(
                z3.substitute(_Inv_u, (_ri, _rni), (_si, _sni), (_ti, _tni), (_ni, _nni)),
                _rho_u >= 1,
                _rho_nu >= 0,
                _rho_nu < _rho_u,
            ),
        )
    )
    _term_rows.append(
        "| `Int` (geral) | $\\forall w,\\; \\forall B$ | Prova Simbólica Universal | Provada | Válida para todo $w$ par $\\ge 2$ e todo $B \\ge 0$ |"
    )

    mo.md("### Verificação formal da terminação (Alínea 4)\n\n" + "\n".join(_term_rows))
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ---

    ## 6. Conclusão e Limitações do Modelo
    A formalização do algoritmo da raiz quadrada inteira como um CFA parametrizado permitiu derivar sistematicamente os sistemas de CHCs orientados às pré-condições (`chcs_pre`, incógnitas $P_\ell$) e às pós-condições (`chcs_pos`, incógnitas $Q_\ell = \neg U_\ell$) recorrendo diretamente ao transformador `wp` (Capítulo 4, 3.ª parte).

    **Principais resultados alcançados:**
    - **Resolução automática com o Spacer:** Tal como registado na tabela da Secção 3, em `BitVec` (e `SignedBitVec`), para $w \in \{2, 4\}$, `chcs_pre` validou rapidamente (em cerca de um segundo ou menos na execução registada) a segurança para $B = B_{\max}(w)$ (`sat`) e a insegurança para $B = B_{\max}(w) + 1$ (`unsat`, com traços concretos validados), dispondo os blocos de R3 de recuo automático para verificação de modelo candidato e BMC caso ocorra `timeout` em máquinas mais lentas; em `chcs_pos`, o Spacer refutou $w = 2, B = 2$ (`unsat`) mas atingiu os limites de tempo/memória nos restantes casos de `BitVec` devido à propagação *backward* de $\neg\mathsf{Post}$. Em `Int`, `chcs_pos` resolveu com `sat` validado para $w \in \{2, 4, 6\}$, ao passo que `chcs_pre` devolveu `unknown` por não-linearidade (NIA).
    - **Limites exatos de segurança e extensões (escala e variante com sinal):** Deduziram-se e validaram-se as fórmulas fechadas $B_{\max}(w) = (2^{w/2} - 1)^2$ (sem sinal) e $B_{\max}^{\mathsf{signed}}(w) = (\lceil 2^{(w-1)/2} \rceil - 1)^2$ (complemento para dois). A segurança para $B_{\max}$ foi confirmada por execução direta em Python e pela validação de modelos candidatos diretamente nas CHCs de `BitVec`/`SignedBitVec` e `Int` para $w \in \{2, 4, 6, 8, 10, 12\}$. Para a insegurança com $B_{\max} + 1$, obteve-se `unsat` nas CHCs para $w \in \{2, 4\}$; para $w \in \{6, 8, 10, 12\}$, o Spacer devolveu `unknown`, pelo que a insegurança foi demonstrada através de traços concretos extraídos por BMC e validados no CFA. Na escala $w \in \{32, 64\}$, a segurança foi verificada nas CHCs de `Int` com limite explícito $M$, e a insegurança combinou o argumento matemático de alcançabilidade de $X_{\mathsf{ovf}}$ (Lema L1) com a verificação no Z3 da transição `head -> error` nesse estado.
    - **Terminação:** Provada com a função de *ranking* protegida $\rho(X) = \mathsf{If}(s \le n,\, n - s + 1,\, 0)$. O que ficou mecanicamente verificado no notebook foi: as CHCs de terminação em `Int` para $w \in \{2, 4, 6, 8, 12\}$ e em `BitVec` para $w \in \{2, 4\}$ (com $B = 2^w$, contando o código com recuo determinístico para invariante linear LIA / indução Z3 caso ocorra `timeout` noutra máquina), indução no Z3 sobre $I_{\mathsf{head}}$ em `BitVec` para $w \in \{6, 8\}$ (com $B = 2^w$), e a prova simbólica universal em `Int` válida para todo $w$ par $\ge 2$ e todo $B \ge 0$ (sendo a extensão a `BitVec(w)` para $w > 8$ apenas um argumento informal baseado no Lema L1).

    **Limitações e portabilidade:**
    - O motor Spacer atinge limites de memória/tempo a partir de $w = 6$ em `BitVec`/`SignedBitVec` (explosão combinatória de $2^{4w}$ estados) e na síntese automática de invariantes não-lineares em `Int` (`chcs_pre`), exigindo a verificação de modelos candidatos nessa escala.
    - O isolamento de memória de `spacer()` utiliza `multiprocessing` com contexto `fork` sempre que `"fork"` está disponível em `get_all_start_methods()` (em **Linux/Unix**, onde `RLIMIT_AS` limita efetivamente a memória do processo filho; em **macOS**, `fork` executa com as limitações conhecidas da plataforma e sem `RLIMIT_AS` efetivo). Apenas em **Windows** (sem `fork`) o código cai no *fallback* no processo principal sem `RLIMIT_AS`, dependendo exclusivamente do `timeout` do Z3.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 7. Declaração de LLM
    Na elaboração deste projeto utilizei o assistente de IA Gemini com os seguintes objetivos:
    1. Discussão teórica sobre a modelação do CFA com 5 locais e deteção de *overflow a priori*, a equivalência da condição de erro (Lema L5) e a derivação dos sistemas de CHCs (`chcs_pre` e `chcs_pos`) com recurso ao transformador `wp`.
    2. Análise dos limites computacionais do motor Spacer em `BitVec` e em `Int` (incluindo o isolamento de processos com limites de tempo e memória) e validação da dedução de $B_{\max}(w)$, do uso de modelos candidatos nas CHCs e da extração de traços até `error` para $B_{\max}(w) + 1$.
    3. Revisão formal da função de *ranking* protegida $\rho(X)$ na prova de terminação (evitando *underflow* em `BitVec` sem sinal) e discussão das extensões de escala ($w \in \{32, 64\}$) e variante com sinal em complemento para dois.

    Para efeitos de avaliação, o diálogo teórico correspondente encontra-se disponível no seguinte link: https://share.gemini.google/X2CNb3px9M2o
    """)
    return


if __name__ == "__main__":
    app.run()
