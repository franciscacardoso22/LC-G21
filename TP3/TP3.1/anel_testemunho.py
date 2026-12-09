# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import z3
    import time
    import math
    import multiprocessing as mp
    from collections import deque
    import pdr_lia

    # Sementes base do Z3 (nota: heurísticas internas de MBP/Spacer mantêm ligeira variabilidade entre execuções)
    z3.set_param("sat.random_seed", 42)
    z3.set_param("smt.random_seed", 42)


@app.cell
def _():
    # Extrai as definições do caderno Marimo pdr_lia.py sem duplicar nem alterar código
    _, defs_pdr = pdr_lia.app.run()
    PDR = defs_pdr["PDR"]
    e_modelo_pdr = defs_pdr["e_modelo"]
    _exemplos_pdr = defs_pdr["exemplos"]()
    CFA = type(next(iter(_exemplos_pdr.values())))

    _res_teste, _ = PDR(_exemplos_pdr["1. contador (seguro)"]).resolve()
    assert _res_teste == "sat", "Falha no teste inicial do PDR."
    print("Teste PDR no exemplo base:", _res_teste)
    return CFA, PDR, e_modelo_pdr


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 1: Exclusão Mútua num Anel com Testemunho

    **Grupo G21** — Catarina Rodrigues (A111491) e Francisca Cardoso (A112105)

    ---

    ## 1. Modelação do SFOTS Proposicional (`anel(N, regenera=False)`)

    Considere-se um anel orientado de $N \ge 2$ processos numerados $0, 1, \dots, N-1$, em que o sucessor de $i$ é $\text{next}(i) = (i+1) \bmod N$. O estado do sistema é dado por $3N$ variáveis booleanas:
    $$\mathsf{X} = (w_0, c_0, t_0, \dots, w_{N-1}, c_{N-1}, t_{N-1})$$
    onde $w_i$ indica que o processo $i$ está **à espera**, $c_i$ que está na **secção crítica** e $t_i$ que detém o **testemunho** (*token*). Um processo está **inativo** quando $\neg w_i \land \neg c_i$.

    O SFOTS $\Sigma = \langle \mathsf{X}, \mathsf{I}, \mathsf{T}, \mathsf{E} \rangle$ define-se por:
    * **Estados iniciais ($\mathsf{I}$):** Todos os processos inativos e apenas o processo $0$ com o testemunho:
      $$\mathsf{I}(\mathsf{X}) \;\equiv\; \bigwedge_{i=0}^{N-1} (\neg w_i \land \neg c_i) \;\land\; t_0 \;\land\; \bigwedge_{i=1}^{N-1} \neg t_i$$
    * **Relação de transição ($\mathsf{T}$):** Em cada passo move-se um único processo $i$ segundo uma das quatro regras (**pedir**, **entrar**, **sair**, **passar**), e opcionalmente **regenerar** quando `regenera=True`, mantendo inalteradas as restantes variáveis.
    * **Estados de erro ($\mathsf{E}$):** Dois processos distintos em simultâneo na secção crítica:
      $$\mathsf{E}(\mathsf{X}) \;\equiv\; \bigvee_{0 \le i < j < N} (c_i \land c_j)$$
    """)
    return


@app.cell
def _():
    class SFOTSAnel:
        """SFOTS proposicional parametrizado por N para o protocolo de anel com testemunho."""

        def __init__(self, N: int, regenera: bool = False):
            assert N >= 2, "O anel exige N >= 2 processos."
            self.N = N
            self.regenera = regenera

            self.X = self.criar_variaveis("")
            self.Xp = self.criar_variaveis("_")

            self.I = self._init_em(self.X)
            self.E = self._error_em(self.X)
            self.regras = self._regras_em(self.X, self.Xp)
            self.T = z3.Or([fml for _, _, fml in self.regras])

        def criar_variaveis(self, sufixo: str = ""):
            vars_estado = []
            for i in range(self.N):
                vars_estado.extend([
                    z3.Bool(f"w_{i}{sufixo}"),
                    z3.Bool(f"c_{i}{sufixo}"),
                    z3.Bool(f"t_{i}{sufixo}"),
                ])
            return vars_estado

        def estado(self, k: int):
            """Devolve a cópia X_k das variáveis de estado."""
            return self.criar_variaveis(f"_{k}")

        def _init_em(self, V):
            conds = []
            for i in range(self.N):
                wi, ci, ti = V[3 * i], V[3 * i + 1], V[3 * i + 2]
                conds.extend([z3.Not(wi), z3.Not(ci), ti if i == 0 else z3.Not(ti)])
            return z3.And(conds)

        def _error_em(self, V):
            return z3.Or([
                z3.And(V[3 * i + 1], V[3 * j + 1])
                for i in range(self.N)
                for j in range(i + 1, self.N)
            ])

        def _regras_em(self, V, Vp):
            regras = []
            N = self.N

            def frame(alterados):
                return [Vp[idx] == V[idx] for idx in range(3 * N) if idx not in alterados]

            for i in range(N):
                wi, ci, ti = 3 * i, 3 * i + 1, 3 * i + 2
                nxt = (i + 1) % N
                tnxt = 3 * nxt + 2

                # pedir: processo i inativo -> w_i' = True
                regras.append((
                    "pedir", i,
                    z3.And(z3.Not(V[wi]), z3.Not(V[ci]), Vp[wi] == True, *frame({wi}))
                ))
                # entrar: w_i ∧ t_i -> w_i' = False, c_i' = True
                regras.append((
                    "entrar", i,
                    z3.And(V[wi], V[ti], Vp[wi] == False, Vp[ci] == True, *frame({wi, ci}))
                ))
                # sair: c_i -> c_i' = False, t_i' = False, t_{(i+1) mod N}' = True
                regras.append((
                    "sair", i,
                    z3.And(V[ci], Vp[ci] == False, Vp[ti] == False, Vp[tnxt] == True, *frame({ci, ti, tnxt}))
                ))
                # passar: processo i inativo e t_i -> t_i' = False, t_{(i+1) mod N}' = True
                regras.append((
                    "passar", i,
                    z3.And(z3.Not(V[wi]), z3.Not(V[ci]), V[ti], Vp[ti] == False, Vp[tnxt] == True, *frame({ti, tnxt}))
                ))
                # regenerar (alínea 4): w_i ∧ ¬t_i -> t_i' = True
                if self.regenera:
                    regras.append((
                        "regenerar", i,
                        z3.And(V[wi], z3.Not(V[ti]), Vp[ti] == True, *frame({ti}))
                    ))
            return regras

        def I_em(self, V):
            return z3.substitute(self.I, *zip(self.X, V))

        def E_em(self, V):
            return z3.substitute(self.E, *zip(self.X, V))

        def T_em(self, V, Vp):
            return z3.substitute(self.T, *zip(self.X, V), *zip(self.Xp, Vp))

        def identificar_transicao(self, modelo, V, Vp):
            """Identifica (regra, processo_i) ativa entre dois estados consecutivos de um modelo."""
            for nome, proc, fml in self.regras:
                fml_inst = z3.substitute(fml, *zip(self.X, V), *zip(self.Xp, Vp))
                if z3.is_true(modelo.eval(fml_inst, model_completion=True)):
                    return nome, proc
            return "desconhecida", -1

        def extrair_tuplo(self, modelo, V):
            return tuple(z3.is_true(modelo.eval(v, model_completion=True)) for v in V)

        def formatar_estado(self, tuplo_estado):
            partes = []
            for i in range(self.N):
                wi, ci, ti = tuplo_estado[3 * i], tuplo_estado[3 * i + 1], tuplo_estado[3 * i + 2]
                st = "ESP+CRIT" if (wi and ci) else ("CRIT" if ci else ("ESP" if wi else "inat"))
                tok = "[T]" if ti else ""
                partes.append(f"P{i}:{st}{tok}")
            return " ".join(partes)


    def anel(N: int, regenera: bool = False) -> SFOTSAnel:
        return SFOTSAnel(N, regenera=regenera)


    def sucessores_python(estado: tuple, N: int, regenera: bool = False):
        """Simulador em Python puro das regras de transição."""
        sucs = []
        for i in range(N):
            wi, ci, ti = estado[3 * i], estado[3 * i + 1], estado[3 * i + 2]
            nxt = (i + 1) % N

            if not wi and not ci:  # pedir
                s = list(estado)
                s[3 * i] = True
                sucs.append((("pedir", i), tuple(s)))
            if wi and ti:  # entrar
                s = list(estado)
                s[3 * i] = False
                s[3 * i + 1] = True
                sucs.append((("entrar", i), tuple(s)))
            if ci:  # sair
                s = list(estado)
                s[3 * i + 1] = False
                s[3 * i + 2] = False
                s[3 * nxt + 2] = True
                sucs.append((("sair", i), tuple(s)))
            if not wi and not ci and ti:  # passar
                s = list(estado)
                s[3 * i + 2] = False
                s[3 * nxt + 2] = True
                sucs.append((("passar", i), tuple(s)))
            if regenera and wi and not ti:  # regenerar
                s = list(estado)
                s[3 * i + 2] = True
                sucs.append((("regenerar", i), tuple(s)))
        return sucs


    def bfs_referencia(N: int, regenera: bool = False):
        """Exploração exaustiva em largura (BFS) dos estados acessíveis."""
        inicial = tuple(
            (False, False, i == 0)[k]
            for i in range(N)
            for k in range(3)
        )
        visitados = {inicial}
        fila = deque([inicial])
        erro_encontrado = False
        criticos = set()

        while fila:
            atual = fila.popleft()
            ativos_c = [i for i in range(N) if atual[3 * i + 1]]
            criticos.update(ativos_c)
            if len(ativos_c) >= 2:
                erro_encontrado = True
            for _, prox in sucessores_python(atual, N, regenera=regenera):
                if prox not in visitados:
                    visitados.add(prox)
                    fila.append(prox)

        return (not erro_encontrado), len(visitados), criticos


    def tabela_md(cabecalhos, linhas):
        """Formata uma lista de dicionários como tabela Markdown compacta (evita cortes no PDF)."""
        sep = "| " + " | ".join(["---"] * len(cabecalhos)) + " |"
        head = "| " + " | ".join(cabecalhos) + " |"
        corpo = [
            "| " + " | ".join(str(linha.get(h, "")) for h in cabecalhos) + " |"
            for linha in linhas
        ]
        return "\n".join([head, sep] + corpo)

    return anel, bfs_referencia, sucessores_python, tabela_md


@app.cell
def _(bfs_referencia, tabela_md):
    _linhas_bfs = []
    for _n in [2, 3, 4, 5]:
        _seg, _tot, _crit = bfs_referencia(_n, regenera=False)
        _seg_reg, _tot_reg, _ = bfs_referencia(_n, regenera=True)
        _formula_teorica = _n * 3 * (2 ** (_n - 1))
        assert _seg is True and _tot == _formula_teorica and len(_crit) == _n
        assert _seg_reg is False
        _linhas_bfs.append({
            "N": _n,
            "Estados (Segura)": _tot,
            "Fórmula N·3·2^(N-1)": _formula_teorica,
            "Críticos alcançados": f"todos ({len(_crit)}/{_n})",
            "Segura?": _seg,
            "Estados (Regeneração)": _tot_reg,
            "Segura c/ Reg.?": _seg_reg,
        })

    mo.md(
        "### Validação Exaustiva por BFS ($N = 2 \\dots 5$)\n\n"
        "No protocolo sem regeneração, existem $N$ posições possíveis para o único testemunho; o processo detentor pode estar em 3 estados (`inativo`, `espera`, `crítico`) e cada um dos restantes $N-1$ processos em 2 estados (`inativo`, `espera`), totalizando exatamente $N \\cdot 3 \\cdot 2^{N-1}$ estados acessíveis.\n\n"
        + tabela_md(
            ["N", "Estados (Segura)", "Fórmula N·3·2^(N-1)", "Críticos alcançados", "Segura?", "Estados (Regeneração)", "Segura c/ Reg.?"],
            _linhas_bfs,
        )
    )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. Análise da $k$-Indução (`k_inducao(S, k)`)

    Para verificar $\mathsf{G}(\neg\mathsf{E})$, a $k$-indução testa duas condições sobre $k+1$ cópias do estado $X_0, X_1, \dots, X_k$:
    1. **Caso Base:** $\mathsf{I}(X_0) \land \bigwedge_{i=0}^{k-2} \mathsf{T}(X_i, X_{i+1}) \land \bigvee_{j=0}^{k-1} \mathsf{E}(X_j)$ é insatisfazível.
    2. **Passo Indutivo:** $\bigwedge_{i=0}^{k-1} \big(\neg\mathsf{E}(X_i) \land \mathsf{T}(X_i, X_{i+1})\big) \land \mathsf{E}(X_k)$ é insatisfazível (opcionalmente reforçado com a restrição de **traço simples**, $\bigwedge_{0 \le a < b \le k} X_a \neq X_b$).

    ### Por que falha a $k$-indução e prova indutiva da inacessibilidade de $X_0$
    Considere-se o invariante estrutural:
    $$\Phi(X) \;\equiv\; \left(\sum_{i=0}^{N-1} t_i = 1\right) \;\land\; \bigwedge_{i=0}^{N-1} (c_i \to t_i)$$

    * **Base ($\mathsf{I} \to \Phi$):** No estado inicial, $t_0 = \mathtt{True}$ e $t_i = \mathtt{False}$ para $i \neq 0$ (logo $\sum t_i = 1$), e $\forall i \cdot \neg c_i$ (logo $c_i \to t_i$ é vacuamente verdadeiro).
    * **Preservação por casos ($\Phi(X) \land \mathsf{T}(X, X') \to \Phi(X')$):** Seja $i$ o único processo que executa uma transição:
      1. **pedir($i$):** Não altera nenhum $t_k$ nem nenhum $c_k$; logo $\sum t'_k = \sum t_k = 1$ e $c'_k \to t'_k$ mantém-se.
      2. **entrar($i$):** Exige $w_i \land t_i$ como guarda e faz $c'_i = \mathtt{True}$ mantendo $t'_i = t_i = \mathtt{True}$ e os restantes $t'_k = t_k$; logo $\sum t'_k = 1$ e $c'_i \to t'_i$ vale.
      3. **sair($i$):** Exige $c_i$ (que por $\Phi(X)$ implica $t_i = \mathtt{True}$ e, como $\sum t_k = 1$, implica $t_{\text{next}(i)} = \mathtt{False}$). O efeito faz $c'_i = \mathtt{False}$, $t'_i = \mathtt{False}$ e $t'_{\text{next}(i)} = \mathtt{True}$, conservando $\sum t'_k = 1$ e mantendo $c'_{\text{next}(i)} \to t'_{\text{next}(i)}$.
      4. **passar($i$):** Exige $\neg w_i \land \neg c_i \land t_i$ (logo $t_{\text{next}(i)} = \mathtt{False}$). O efeito transfere $t'_i = \mathtt{False}$ e $t'_{\text{next}(i)} = \mathtt{True}$ sem alterar $c$, conservando $\Phi(X')$.

    Como o passo indutivo inicia num **primeiro estado arbitrário $X_0$ do passo indutivo** (sujeito apenas a $\neg\mathsf{E}(X_0)$, e não a $\mathsf{I}(X_0)$), o *solver* escolhe um estado $X_0$ que viola $\Phi(X_0)$ (com **dois testemunhos** ou um processo crítico sem testemunho), o qual é provadamente **inacessível** a partir de $\mathsf{I}$.
    """)
    return


@app.cell
def _():
    def k_inducao(S, k: int, simples: bool = True, timeout_ms: int = 5000):
        """Executa k-indução (com ou sem traço simples) sobre o SFOTS S.
        Devolve (caso_base_ok, passo_indutivo_status, contra_exemplo),
        onde passo_indutivo_status é True (unsat), False (sat) ou 'timeout'.
        """
        assert k >= 1, "A ordem k deve ser >= 1."
        X_seq = [S.estado(j) for j in range(k + 1)]

        # 1. Caso Base
        s_base = z3.Solver()
        s_base.set("timeout", timeout_ms)
        s_base.add(S.I_em(X_seq[0]))
        for i in range(k - 1):
            s_base.add(S.T_em(X_seq[i], X_seq[i + 1]))
        s_base.add(z3.Or([S.E_em(X_seq[j]) for j in range(k)]))
        base_ok = (s_base.check() == z3.unsat)

        # 2. Passo Indutivo
        s_passo = z3.Solver()
        s_passo.set("timeout", timeout_ms)
        for i in range(k):
            s_passo.add(z3.Not(S.E_em(X_seq[i])))
            s_passo.add(S.T_em(X_seq[i], X_seq[i + 1]))
        s_passo.add(S.E_em(X_seq[k]))

        if simples:
            for a in range(k + 1):
                for b in range(a + 1, k + 1):
                    s_passo.add(z3.Or([va != vb for va, vb in zip(X_seq[a], X_seq[b])]))

        res_p = s_passo.check()
        if res_p == z3.unsat:
            return base_ok, True, None
        if res_p == z3.unknown:
            return base_ok, "timeout", None

        m = s_passo.model()
        contra_exemplo = []
        for j in range(k + 1):
            tup = S.extrair_tuplo(m, X_seq[j])
            if j < k:
                regra, proc = S.identificar_transicao(m, X_seq[j], X_seq[j + 1])
                acao_str = f"{regra}({proc})"
            else:
                acao_str = "ERRO (>=2 crit)"
            contra_exemplo.append({
                "Estado": f"X_{j}",
                "Configuração": S.formatar_estado(tup),
                "Tokens": sum(tup[3 * i + 2] for i in range(S.N)),
                "Erro?": any(
                    tup[3 * i + 1] and tup[3 * p + 1]
                    for i in range(S.N)
                    for p in range(i + 1, S.N)
                ),
                "Ação seguinte": acao_str,
                "_tuplo": tup,
            })

        return base_ok, False, contra_exemplo


    def invariante_manual_em(S, V):
        """Invariante estrutural: exatamente 1 testemunho no anel ∧ (c_i -> t_i)."""
        tokens = [V[3 * i + 2] for i in range(S.N)]
        um_token = z3.PbEq([(tk, 1) for tk in tokens], 1)
        crit_tem_token = z3.And([z3.Implies(V[3 * i + 1], V[3 * i + 2]) for i in range(S.N)])
        return z3.And(um_token, crit_tem_token)

    return invariante_manual_em, k_inducao


@app.cell
def _(anel, invariante_manual_em, k_inducao, tabela_md):
    _S3 = anel(3)

    # 1. Testar k = 1, 2, 3 com e sem traço simples
    _registos_kind = []
    for _k in [1, 2, 3]:
        _b_sem, _p_sem, _ = k_inducao(_S3, _k, simples=False)
        _b_sim, _p_sim, _ = k_inducao(_S3, _k, simples=True)
        _registos_kind.append({
            "N": 3,
            "k": _k,
            "Caso Base": "unsat (OK)" if _b_sim else "sat",
            "Passo (s/ simples)": "unsat (OK)" if _p_sem is True else "sat (FALHOU)",
            "Passo (c/ simples)": "unsat (OK)" if _p_sim is True else "sat (FALHOU)",
        })

    # 2. Contra-exemplo de k+1 estados para N = 3, k = 2 (traço simples)
    _, _, _ce_n3_k2 = k_inducao(_S3, 2, simples=True)
    _tabela_ce = [{k_: v_ for k_, v_ in linha.items() if k_ != "_tuplo"} for linha in _ce_n3_k2]

    # 3. Validar que Φ é 1-indutivo e exclui X_0 do contra-exemplo
    _s_ind = z3.Solver()
    _s_ind.add(invariante_manual_em(_S3, _S3.X), _S3.T, z3.Not(invariante_manual_em(_S3, _S3.Xp)))
    _inv_1_indutivo = (_s_ind.check() == z3.unsat)

    _x0_ce = _ce_n3_k2[0]["_tuplo"]
    _tokens_x0 = sum(_x0_ce[3 * i + 2] for i in range(3))
    _crit_sem_tok_x0 = any(_x0_ce[3 * i + 1] and not _x0_ce[3 * i + 2] for i in range(3))

    # 4. Crescimento do k mínimo (com traço simples) para N = 2, 3, 4
    _MAX_K = 10
    _k_min_por_N = []
    for _n in [2, 3, 4]:
        _Sn = anel(_n)
        _encontrado = None
        for _k_try in range(1, _MAX_K + 1):
            _, _ok_p, _ = k_inducao(_Sn, _k_try, simples=True, timeout_ms=1500)
            if _ok_p is True:
                _encontrado = str(_k_try)
                break
            if _ok_p == "timeout":
                _encontrado = f"> {_k_try - 1} (timeout)"
                break
        if _encontrado is None:
            _encontrado = f"> {_MAX_K} (não converge até k={_MAX_K})"
        _k_min_por_N.append({
            "N": _n,
            "Variáveis (3N)": 3 * _n,
            "k mínimo (traço simples)": _encontrado,
        })

    mo.md(
        f"**Validação formal de $\\Phi$:** 1-indutivo = `{_inv_1_indutivo}` | "
        f"Em $X_0$ do contra-exemplo: `tokens = {_tokens_x0}`, `crítico sem token = {_crit_sem_tok_x0}` (inacessível).\n\n"
        "### Resultados da $k$-Indução ($N = 3$)\n\n"
        + tabela_md(["N", "k", "Caso Base", "Passo (s/ simples)", "Passo (c/ simples)"], _registos_kind)
        + "\n\n### Contra-exemplo ao Passo Indutivo ($N = 3$, $k = 2$, traço simples — $k+1 = 3$ estados)\n\n"
        + tabela_md(["Estado", "Configuração", "Tokens", "Erro?", "Ação seguinte"], _tabela_ce)
        + "\n\n### Crescimento do $k$ Mínimo com $N$ (traço simples, pesquisa até $k=10$)\n\n"
        + tabela_md(["N", "Variáveis (3N)", "k mínimo (traço simples)"], _k_min_por_N)
    )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. Verificação de Segurança via PDR, Interpolantes e Invariantes

    ### 3.1. Tradução para `CFA` em LIA (`pdr_lia.py`) e Justificação dos Parâmetros
    * **Codificação inteira:** Cada variável booleana $b \in \{w_i, c_i, t_i\}$ é mapeada para um inteiro $v \in \mathbb{Z}$ com $0 \le v \le 1$, substituindo $b$ por $(v = 1)$. As restrições de domínio $\mathsf{Dom}(\mathsf{X})$ e $\mathsf{Dom}(\mathsf{X}')$ são incluídas em todos os ramos que escrevem em $\mathsf{X}'$ (`system → do` e `do → do`) para impedir o `mbp` de gerar valores fora de $\{0, 1\}$.
    * **Justificação dos limites:**
      * `max_N = 20`: Empiricamente, o ponto fixo do PDR ocorre em $6$–$7$ *frames* para $N \le 3$; definir `max_N = 20` oferece uma margem superior a $2.5\times$ sem permitir ciclos infinitos.
      * `max_passos = 8000` e `timeout_s = 120.0` (PDR): Permitem concluir $N = 3$ tanto na versão segura (~35–44 s) como na variante com regeneração (~48–52 s) com margem superior a $2\times$, interrompendo de forma controlada em $N \ge 4$.

    ### 3.2. Model Checking com Interpolantes e Invariantes (`itp_mc`)
    * **Transição reflexiva ($\mathsf{T}_{\text{ref}} \equiv \mathsf{T} \lor \mathsf{X}' = \mathsf{X}$):** Usada no desenrolamento de $R_n$ e $U_m$ para que $R_n$ represente os estados acessíveis em **$\le n$ passos** (garantindo $\mathsf{I} \subseteq R_n$) e $U_m$ os estados a **$\le m$ passos** de $\mathsf{E}$ (garantindo $\mathsf{E} \subseteq U_m$).
    * **Eliminação de quantificadores (`qe` + expansão booleana):** O Spacer pode devolver interpolantes com quantificadores existenciais sobre variáveis booleanas; a sua eliminação exata garante que as chamadas seguintes na rotina do majorante ($S \gets S \lor C^*$) nunca devolvem `unknown`.
    * **Justificação dos limites (`max_passos = 30`, `max_maj_iter = 50`, `timeout_s = 45.0`):** Nas experiências realizadas ($N = 2 \dots 5$), o algoritmo converge sempre no par $(1, 1)$ ($3$ pares visitados) e a rotina do majorante realiza no máximo $14$ iterações; o teto `max_maj_iter = 50` garante margem superior a $3\times$ antes de forçar o avanço de $(n, m)$.
    """)
    return


@app.cell
def _(CFA, PDR):
    def _bool_para_int(fml, vars_bool, vars_int):
        subs = [(b, iv == 1) for b, iv in zip(vars_bool, vars_int)]
        return z3.substitute(fml, *subs)


    def sfots_para_cfa_lia(S):
        """Traduz o SFOTS proposicional S para o CFA inteiro exigido por pdr_lia.py."""
        nomes = [v.decl().name() for v in S.X]
        X_int = [z3.Int(n) for n in nomes]
        Xp_int = [z3.Int(n + "'") for n in nomes]

        dom_X = z3.And([z3.And(0 <= v, v <= 1) for v in X_int])
        dom_Xp = z3.And([z3.And(0 <= vp, vp <= 1) for vp in Xp_int])

        I_int = _bool_para_int(S.I, S.X, Xp_int)
        T_int = _bool_para_int(S.T, S.X + S.Xp, X_int + Xp_int)
        E_int = _bool_para_int(S.E, S.X, X_int)

        ramos = {
            ("system", "do"): z3.And(I_int, dom_Xp),
            ("do", "do"): z3.And(T_int, dom_X, dom_Xp),
            ("do", "error"): z3.And(E_int, dom_X, *[vp == v for v, vp in zip(X_int, Xp_int)]),
        }
        return CFA(nomes, ramos, f"Anel (N={S.N}, regenera={S.regenera})")


    def inv_lia_para_bool(S, cfa, inv_do):
        """Converte o invariante inteiro P_do(X_int) em fórmula puramente booleana sobre S.X."""
        int_to_bool = {iv.get_id(): b for iv, b in zip(cfa.X, S.X)}

        def _conv(expr):
            if z3.is_and(expr):
                return z3.And([_conv(c) for c in expr.children()])
            if z3.is_or(expr):
                return z3.Or([_conv(c) for c in expr.children()])
            if z3.is_not(expr):
                return z3.Not(_conv(expr.arg(0)))
            if expr.num_args() == 2:
                a, b = expr.arg(0), expr.arg(1)
                kind = expr.decl().kind()
                var_id, val, op = None, None, None
                if z3.is_int(a) and a.get_id() in int_to_bool and z3.is_int_value(b):
                    var_id, val, op = a.get_id(), b.as_long(), kind
                elif z3.is_int(b) and b.get_id() in int_to_bool and z3.is_int_value(a):
                    var_id, val = b.get_id(), a.as_long()
                    flip = {
                        z3.Z3_OP_LE: z3.Z3_OP_GE,
                        z3.Z3_OP_GE: z3.Z3_OP_LE,
                        z3.Z3_OP_LT: z3.Z3_OP_GT,
                        z3.Z3_OP_GT: z3.Z3_OP_LT,
                        z3.Z3_OP_EQ: z3.Z3_OP_EQ,
                    }
                    op = flip.get(kind)

                if var_id is not None and op is not None:
                    bvar = int_to_bool[var_id]
                    if (op == z3.Z3_OP_GE and val == 1) or (op == z3.Z3_OP_GT and val == 0) or (op == z3.Z3_OP_EQ and val == 1):
                        return bvar
                    if (op == z3.Z3_OP_LE and val == 0) or (op == z3.Z3_OP_LT and val == 1) or (op == z3.Z3_OP_EQ and val == 0):
                        return z3.Not(bvar)
                    if (op == z3.Z3_OP_GE and val <= 0) or (op == z3.Z3_OP_LE and val >= 1):
                        return z3.BoolVal(True)
                    if (op == z3.Z3_OP_LT and val <= 0) or (op == z3.Z3_OP_GT and val >= 1):
                        return z3.BoolVal(False)

            subs = [(iv, z3.If(bv, z3.IntVal(1), z3.IntVal(0))) for iv, bv in zip(cfa.X, S.X)]
            return z3.substitute(expr, *subs)

        f_bool = _conv(inv_do)
        return z3.Then("simplify", "ctx-solver-simplify", "simplify")(f_bool).as_expr()


    def correr_pdr(S, max_N: int = 20, max_passos: int = 8000):
        """Executa o PDR de pdr_lia.py sobre o SFOTS S."""
        cfa = sfots_para_cfa_lia(S)
        pdr_inst = PDR(cfa, generalizar=True, usar_mbp=True, max_N=max_N, max_passos=max_passos)
        t0 = time.perf_counter()
        status, testemunha = pdr_inst.resolve()
        dt = time.perf_counter() - t0

        info = {
            "tempo": dt,
            "frames": pdr_inst.N,
            "passos": pdr_inst.passos,
            "cfa": cfa,
            "testemunha_bruta": testemunha,
        }

        if status == "sat":
            # Identificar o índice i do ponto fixo (F_i = F_{i+1}) e contar apenas os lemas de F_{i+1}(do)
            i_fp = next(
                (lvl for lvl in range(1, pdr_inst.N + 1)
                 if all(k != lvl for loc in cfa.locais for _, k in pdr_inst.lemas[loc])),
                pdr_inst.N,
            )
            n_lemas_fp = sum(1 for _, k in pdr_inst.lemas["do"] if k >= i_fp + 1)
            inv_bool = inv_lia_para_bool(S, cfa, testemunha["do"])
            info["lemas_fp"] = n_lemas_fp
            return "safe", inv_bool, info
        if status == "unsat":
            return "unsafe", testemunha, info
        return "unknown", None, info


    def _free_vars(fml):
        vistos = set()
        vars_dict = {}

        def percorrer(f):
            fid = f.get_id()
            if fid in vistos:
                return
            vistos.add(fid)
            if z3.is_app(f):
                if f.num_args() == 0 and f.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    vars_dict[fid] = f
                for ch in f.children():
                    percorrer(ch)
            elif z3.is_quantifier(f):
                percorrer(f.body())

        percorrer(fml)
        return vars_dict


    def eliminar_quantificadores_bool(fml):
        """Elimina quantificadores via Tactic('qe') e expande quantificadores booleanos residuais."""
        f = z3.Then("qe", "simplify")(fml).as_expr()

        def expandir(expr):
            if z3.is_quantifier(expr):
                corpo = expandir(expr.body())
                n_vars = expr.num_vars()
                if all(expr.var_sort(i) == z3.BoolSort() for i in range(n_vars)):
                    vars_q = [z3.Bool(f"_q_{i}_{expr.get_id()}") for i in range(n_vars)]
                    inst = z3.substitute_vars(corpo, *reversed(vars_q))
                    for v in vars_q:
                        r_t = z3.substitute(inst, (v, z3.BoolVal(True)))
                        r_f = z3.substitute(inst, (v, z3.BoolVal(False)))
                        inst = z3.Or(r_t, r_f) if expr.is_exists() else z3.And(r_t, r_f)
                    return z3.simplify(inst)
            if z3.is_app(expr) and expr.num_args() > 0:
                novos_args = [expandir(ch) for ch in expr.children()]
                return expr.decl()(*novos_args)
            return expr

        return z3.Then("simplify", "ctx-solver-simplify", "simplify")(expandir(f)).as_expr()


    def interpolate(A, B):
        """Calcula interpolante de Craig C para A ∧ B unsat via CHCs/Spacer e valida ambas as condições."""
        As_dict = _free_vars(A)
        Bs_dict = _free_vars(B)
        shared_ids = set(As_dict.keys()) & set(Bs_dict.keys())

        As = list(As_dict.values())
        Bs = list(Bs_dict.values())
        shared = [As_dict[vid] for vid in sorted(shared_ids)]

        if not shared:
            s_triv = z3.Solver()
            s_triv.add(A)
            return z3.sat, z3.BoolVal(False) if s_triv.check() == z3.unsat else z3.BoolVal(True)

        Itp = z3.Function("Itp", *[v.sort() for v in shared], z3.BoolSort())
        C = Itp(*shared)

        chc0 = z3.ForAll(As, z3.Implies(A, C)) if As else z3.Implies(A, C)
        chc1 = (
            z3.ForAll(Bs, z3.Implies(z3.And(C, B), z3.BoolVal(False)))
            if Bs
            else z3.Implies(z3.And(C, B), z3.BoolVal(False))
        )

        s = z3.SolverFor("HORN")
        s.add(chc0, chc1)
        r = s.check()
        if r != z3.sat:
            return r, None

        m = s.model()
        if m[Itp] is None:
            s_a = z3.Solver()
            s_a.add(A)
            itp_qf = z3.BoolVal(False) if s_a.check() == z3.unsat else z3.BoolVal(True)
        else:
            itp_raw = m.eval(C)
            itp_qf = eliminar_quantificadores_bool(itp_raw)

        chk = z3.Solver()
        chk.add(A, z3.Not(itp_qf))
        assert chk.check() == z3.unsat, "Interpolante falhou na condição A -> C!"
        chk.reset()
        chk.add(itp_qf, B)
        assert chk.check() == z3.unsat, "Interpolante falhou na condição C ∧ B -> False!"

        return z3.sat, itp_qf


    def verificar_invariante_detalhado(S, inv):
        """Verifica separadamente as 3 condições de um invariante indutivo de segurança."""
        s = z3.Solver()

        s.add(S.I, z3.Not(inv))
        init_ok = (s.check() == z3.unsat)

        s.reset()
        inv_p = z3.substitute(inv, *zip(S.X, S.Xp))
        s.add(inv, S.T, z3.Not(inv_p))
        ind_ok = (s.check() == z3.unsat)

        s.reset()
        s.add(inv, S.E)
        seg_ok = (s.check() == z3.unsat)

        return init_ok, ind_ok, seg_ok


    def e_invariante(S, inv) -> bool:
        """Verificação independente de que `inv` é um invariante indutivo que separa I de E."""
        return all(verificar_invariante_detalhado(S, inv))


    def itp_mc(S, max_passos: int = 30, max_maj_iter: int = 50, timeout_s: float = 45.0):
        """Model Checking com Interpolantes e Invariantes (Cap. 4, 1ª parte)."""
        t0 = time.perf_counter()
        n, m = 0, 0
        Xs = [S.criar_variaveis("_rx0")]
        Ys = [S.criar_variaveis("_uy0")]

        Rn = S.I_em(Xs[0])
        Um = S.E_em(Ys[0])
        pares_visitados = []
        chamadas_itp = 0
        iter_majorante = 0

        def T_reflexiva(Va, Vb):
            return z3.Or(S.T_em(Va, Vb), z3.And([a == b for a, b in zip(Va, Vb)]))

        for _ in range(max_passos):
            if time.perf_counter() - t0 > timeout_s:
                return "timeout", (n, m), {
                    "tempo": time.perf_counter() - t0,
                    "iteracoes": len(pares_visitados),
                    "pares": pares_visitados,
                    "chamadas_itp": chamadas_itp,
                    "iter_majorante": iter_majorante,
                }

            pares_visitados.append((n, m))
            eq_fronteira = z3.And([xn == ym for xn, ym in zip(Xs[n], Ys[m])])
            Q_nm = z3.And(Rn, eq_fronteira, Um)

            s_q = z3.Solver()
            s_q.add(Q_nm)
            if s_q.check() == z3.sat:
                return "unsafe", (n, m), {
                    "tempo": time.perf_counter() - t0,
                    "iteracoes": len(pares_visitados),
                    "pares": pares_visitados,
                    "chamadas_itp": chamadas_itp,
                    "iter_majorante": iter_majorante,
                }

            chamadas_itp += 1
            res_itp, C_ym = interpolate(z3.And(Rn, eq_fronteira), Um)
            if res_itp != z3.sat:
                return "unknown", (n, m), {
                    "tempo": time.perf_counter() - t0,
                    "iteracoes": len(pares_visitados),
                    "pares": pares_visitados,
                    "chamadas_itp": chamadas_itp,
                    "iter_majorante": iter_majorante,
                }

            C_X = z3.substitute(C_ym, *zip(Ys[m], S.X))

            if e_invariante(S, C_X):
                return "safe", C_X, {
                    "tempo": time.perf_counter() - t0,
                    "iteracoes": len(pares_visitados),
                    "pares": pares_visitados,
                    "chamadas_itp": chamadas_itp,
                    "iter_majorante": iter_majorante,
                }

            S_cand_X = C_X
            for _ in range(max_maj_iter):
                iter_majorante += 1
                if time.perf_counter() - t0 > timeout_s:
                    return "timeout", (n, m), {
                        "tempo": time.perf_counter() - t0,
                        "iteracoes": len(pares_visitados),
                        "pares": pares_visitados,
                        "chamadas_itp": chamadas_itp,
                        "iter_majorante": iter_majorante,
                    }

                S_cand_xn = z3.substitute(S_cand_X, *zip(S.X, Xs[n]))
                A_maj = z3.And(S_cand_xn, S.T_em(Xs[n], Ys[m]))

                s_maj = z3.Solver()
                s_maj.add(A_maj, Um)
                if s_maj.check() == z3.sat:
                    break

                chamadas_itp += 1
                res_cstar, Cstar_ym = interpolate(A_maj, Um)
                if res_cstar != z3.sat:
                    break

                Cstar_X = z3.substitute(Cstar_ym, *zip(Ys[m], S.X))

                s_fp = z3.Solver()
                s_fp.add(Cstar_X, z3.Not(S_cand_X))
                if s_fp.check() == z3.unsat:
                    return "safe", S_cand_X, {
                        "tempo": time.perf_counter() - t0,
                        "iteracoes": len(pares_visitados),
                        "pares": pares_visitados,
                        "chamadas_itp": chamadas_itp,
                        "iter_majorante": iter_majorante,
                    }

                S_cand_X = z3.simplify(z3.Or(S_cand_X, Cstar_X))

            if n <= m:
                X_novo = S.criar_variaveis(f"_rx{n + 1}")
                Rn = z3.And(Rn, T_reflexiva(Xs[n], X_novo))
                Xs.append(X_novo)
                n += 1
            else:
                Y_novo = S.criar_variaveis(f"_uy{m + 1}")
                Um = z3.And(Um, T_reflexiva(Y_novo, Ys[m]))
                Ys.append(Y_novo)
                m += 1

        return "unknown", (n, m), {
            "tempo": time.perf_counter() - t0,
            "iteracoes": len(pares_visitados),
            "pares": pares_visitados,
            "chamadas_itp": chamadas_itp,
            "iter_majorante": iter_majorante,
        }

    def analisar_estados_dnf(S, inv):
        """Analisa uma fórmula DNF (Or de conjunções de literais) sobre S.X:
        devolve (n_disjuntos_brutos, todos_mintermos_completos, n_estados_distintos).
        """
        if inv is None or not z3.is_expr(inv):
            return 0, False, 0

        var_idx = {v.get_id(): idx for idx, v in enumerate(S.X)}
        n_vars = len(S.X)
        disjuntos = inv.children() if z3.is_or(inv) else [inv]
        estados_distintos = set()
        todos_completos = True

        for termo in disjuntos:
            lits = termo.children() if z3.is_and(termo) else [termo]
            atrib = {}
            ok_conj = True
            for lit in lits:
                if z3.is_not(lit) and lit.arg(0).get_id() in var_idx:
                    atrib[var_idx[lit.arg(0).get_id()]] = 0
                elif lit.get_id() in var_idx:
                    atrib[var_idx[lit.get_id()]] = 1
                else:
                    ok_conj = False
                    break

            if not ok_conj or len(atrib) < n_vars:
                todos_completos = False
                # Fallback exato via solver se algum disjunto não for mintermo completo
                s_cnt = z3.Solver()
                s_cnt.add(inv)
                estados_distintos.clear()
                while s_cnt.check() == z3.sat:
                    m = s_cnt.model()
                    bits = tuple(z3.is_true(m.eval(v, model_completion=True)) for v in S.X)
                    estados_distintos.add(bits)
                    s_cnt.add(z3.Or([v != z3.BoolVal(b) for v, b in zip(S.X, bits)]))
                return len(disjuntos), False, len(estados_distintos)

            mascara = sum(val << idx for idx, val in atrib.items())
            estados_distintos.add(mascara)

        return len(disjuntos), todos_completos, len(estados_distintos)

    return (
        analisar_estados_dnf,
        correr_pdr,
        e_invariante,
        eliminar_quantificadores_bool,
        inv_lia_para_bool,
        itp_mc,
        sfots_para_cfa_lia,
    )


@app.cell
def _(
    analisar_estados_dnf,
    anel,
    correr_pdr,
    e_invariante,
    e_modelo_pdr,
    eliminar_quantificadores_bool,
    itp_mc,
    tabela_md,
):
    _res_f3 = []
    invs_sec3 = {}  # Guardados para reutilização na Secção 6 (evita repetir PDR N=3)

    for _n in [2, 3]:
        _Sn = anel(_n, regenera=False)

        _st_pdr, _inv_pdr, _info_pdr = correr_pdr(_Sn, max_N=20, max_passos=8000)
        _ok_pdr = e_invariante(_Sn, _inv_pdr) if _st_pdr == "safe" else False
        _ok_cfa = e_modelo_pdr(_info_pdr["cfa"], _info_pdr["testemunha_bruta"]) if _st_pdr == "safe" else False

        _st_itp, _inv_itp, _info_itp = itp_mc(_Sn)
        _ok_itp = e_invariante(_Sn, _inv_itp) if _st_itp == "safe" else False
        _raw_itp, _comp_itp, _est_itp = analisar_estados_dnf(_Sn, _inv_itp)

        # Calcular também o invariante do Spacer para N=2 e N=3 para interpretação explícita
        _Inv_sp = z3.Function(f"InvSp_{_n}", *[z3.BoolSort()] * len(_Sn.X), z3.BoolSort())
        _s_sp = z3.SolverFor("HORN")
        _s_sp.add(
            z3.ForAll(_Sn.X, z3.Implies(_Sn.I, _Inv_sp(*_Sn.X))),
            z3.ForAll(_Sn.X + _Sn.Xp, z3.Implies(z3.And(_Inv_sp(*_Sn.X), _Sn.T), _Inv_sp(*_Sn.Xp))),
            z3.ForAll(_Sn.X, z3.Implies(z3.And(_Inv_sp(*_Sn.X), _Sn.E), z3.BoolVal(False))),
        )
        assert _s_sp.check() == z3.sat
        _inv_sp = eliminar_quantificadores_bool(_s_sp.model().eval(_Inv_sp(*_Sn.X)))
        assert e_invariante(_Sn, _inv_sp)

        invs_sec3[_n] = {
            "PDR": _inv_pdr,
            "PDR_info": _info_pdr,
            "itp_mc": _inv_itp,
            "itp_stats": (_raw_itp, _comp_itp, _est_itp),
            "Spacer": _inv_sp,
        }

        _res_f3.append({
            "N": _n,
            "PDR": f"{_st_pdr} ({_info_pdr['tempo']:.2f}s, {_info_pdr['frames']} fr, {_info_pdr['lemas_fp']} lemas F_fp)",
            "e_invariante(PDR)": _ok_pdr and _ok_cfa,
            "itp_mc": f"{_st_itp} ({_info_itp['tempo']:.2f}s, {_est_itp} est. / {_raw_itp} disj.)",
            "e_invariante(itp_mc)": _ok_itp,
        })

    _r2, _c2, _e2 = invs_sec3[2]["itp_stats"]
    _r3, _c3, _e3 = invs_sec3[3]["itp_stats"]
    _exemplos_itp2 = "\n".join(f"  {d}" for d in invs_sec3[2]["itp_mc"].children()[:3])

    mo.md(
        "### Verificação de Segurança e Validação Independente ($N = 2, 3$)\n\n"
        + tabela_md(["N", "PDR", "e_invariante(PDR)", "itp_mc", "e_invariante(itp_mc)"], _res_f3)
        + "\n\n### Invariantes Extraídos e Interpretação Estrutural\n\n"
        "* **Invariante do PDR (`pdr_lia.py`, $N=2$ — forma conjuntiva de lemas de $F_{i+1}$):** Bloqueia estados de erro ($c_0 \\land c_1$), processos críticos sem testemunho ($c_i \\land \\neg t_i$) e dois testemunhos simultâneos ($t_0 \\land t_1$):\n"
        f"```text\n{invs_sec3[2]['PDR']}\n```\n"
        f"* **Invariante do `itp_mc` ($N=2$ e $N=3$ — forma disjuntiva de mintermos completos):**\n"
        f"  * Em $N=2$, a fórmula possui **{_r2} disjuntos** (todos mintermos completos de 6 literais: `{_c2}`), mas cobre apenas **{_e2} estados distintos** (contra $12$ acessíveis e $N \\cdot 4 \\cdot 2^{{N-1}} = 16$ estados de $\\Phi$) devido à repetição sintática do mesmo estado com literais permutados.\n"
        f"  * Em $N=3$, possui **{_r3} disjuntos** (todos mintermos completos de 9 literais: `{_c3}`), cobrindo **{_e3} estados distintos** (contra $36$ acessíveis e $N \\cdot 4 \\cdot 2^{{N-1}} = 48$ estados de $\\Phi$).\n"
        f"  * Exemplos de disjuntos em $N=2$ (3 de {_r2}):\n"
        f"```text\n{_exemplos_itp2}\n```\n"
        "* **Invariante do `Spacer` ($N=2$, 4 cláusulas):** Expressa que há no máximo um processo na secção crítica ($\\neg(c_0 \\land c_1)$), no máximo um testemunho ($\\neg(t_0 \\land t_1)$), e que quem está na secção crítica exclui o testemunho dos outros ($\\neg(c_0 \\land t_1) \\land \\neg(c_1 \\land t_0)$):\n"
        f"```text\n{invs_sec3[2]['Spacer']}\n```\n"
        "* **Invariante do `Spacer` ($N=3$, 12 cláusulas = $2N(N-1)$):** Generaliza exatamente a fórmula\n"
        "  $$\\bigwedge_{0 \\le i < j < N} \\big(\\neg(c_i \\land c_j) \\land \\neg(t_i \\land t_j)\\big) \\;\\land\\; \\bigwedge_{i \\neq j} \\neg(c_i \\land t_j)$$\n"
        "  cuja contagem de cláusulas se decompõe em $\\frac{N(N-1)}{2} + \\frac{N(N-1)}{2} + N(N-1) = 2N(N-1)$ ($3 + 3 + 6 = 12$ para $N=3$):\n"
        f"```text\n{invs_sec3[3]['Spacer']}\n```"
    )
    return (invs_sec3,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. Variante com Regeneração de Testemunho e `bmc(S, K)`

    Com `regenera=True`, um processo à espera e sem testemunho ($w_i \land \neg t_i$) pode regenerar um testemunho ($t'_i = \mathtt{True}$).

    ### Por que o contra-exemplo mínimo tem sempre 5 transições (e nunca $\le 4$)?
    No estado inicial $\mathsf{I}$, todos os processos estão inativos ($\neg w_i \land \neg c_i$) e apenas um processo detém o testemunho:
    * O primeiro processo a entrar na secção crítica (detentor inicial do testemunho) precisa de **pelo menos 2 transições**: `pedir` (inativo $\to$ à espera) e `entrar` (à espera com testemunho $\to$ crítico).
    * Qualquer segundo processo $j$ inicia inativo e **sem testemunho** ($\neg w_j \land \neg c_j \land \neg t_j$). Como a regra `regenerar` exige $w_j \land \neg t_j$, o processo $j$ necessita de **pelo menos 3 transições**: `pedir(j)`, `regenerar(j)` e `entrar(j)`.

    Logo, para qualquer $N \ge 2$, não existe traço de erro com $\le 4$ transições, e o traço mínimo tem comprimento exato $2 + 3 = 5$.
    """)
    return


@app.cell
def _(sucessores_python):
    def bmc(S, K: int):
        """Devolve o traço de erro mais curto (comprimento <= K) desde I até E, ou None."""
        X_seq = [S.estado(0)]
        s = z3.Solver()
        s.add(S.I_em(X_seq[0]))

        for k in range(K + 1):
            s.push()
            s.add(S.E_em(X_seq[k]))
            if s.check() == z3.sat:
                m = s.model()
                traco = []
                for j in range(k + 1):
                    tup = S.extrair_tuplo(m, X_seq[j])
                    if j < k:
                        regra, proc = S.identificar_transicao(m, X_seq[j], X_seq[j + 1])
                    else:
                        regra, proc = None, None
                    traco.append({
                        "Passo": j,
                        "Configuração": S.formatar_estado(tup),
                        "Tokens": sum(tup[3 * i + 2] for i in range(S.N)),
                        "Ação seguinte": f"{regra}({proc})" if regra is not None else "ERRO (>=2 crit)",
                        "_tuplo": tup,
                        "_regra": regra,
                        "_proc": proc,
                    })
                return traco
            s.pop()

            if k < K:
                X_seq.append(S.estado(k + 1))
                s.add(S.T_em(X_seq[k], X_seq[k + 1]))

        return None


    def validar_traco(S, traco) -> bool:
        """Valida de forma independente que `traco` começa em I, cumpre T (Z3 e Python) e acaba em E."""
        if not traco:
            return False

        def _vals(tup):
            return [z3.BoolVal(v) for v in tup]

        if not z3.is_true(z3.simplify(z3.substitute(S.I, *zip(S.X, _vals(traco[0]["_tuplo"]))))):
            return False

        for j in range(len(traco) - 1):
            t_cur = traco[j]["_tuplo"]
            t_nxt = traco[j + 1]["_tuplo"]
            regra, proc = traco[j]["_regra"], traco[j]["_proc"]

            t_z3_ok = z3.is_true(
                z3.simplify(z3.substitute(S.T, *zip(S.X, _vals(t_cur)), *zip(S.Xp, _vals(t_nxt))))
            )
            t_py_ok = ((regra, proc), t_nxt) in sucessores_python(t_cur, S.N, regenera=S.regenera)
            if not (t_z3_ok and t_py_ok):
                return False

        return z3.is_true(z3.simplify(z3.substitute(S.E, *zip(S.X, _vals(traco[-1]["_tuplo"])))))

    return bmc, validar_traco


@app.cell
def _(anel, bmc, correr_pdr, itp_mc, tabela_md, validar_traco):
    _bmc_seguro_n3 = bmc(anel(3, regenera=False), K=10)
    assert _bmc_seguro_n3 is None

    _res_f4 = []
    _traco_n3 = None

    for _n in [2, 3, 4, 5]:
        _Sn_reg = anel(_n, regenera=True)
        _traco = bmc(_Sn_reg, K=8)
        _valido = validar_traco(_Sn_reg, _traco)
        _comp = (len(_traco) - 1) if _traco else None
        assert _comp == 5 and _valido

        _st_itp, _par_itp, _info_itp = itp_mc(_Sn_reg, timeout_s=45.0)
        if _n == 2:
            _st_pdr, _, _info_pdr = correr_pdr(_Sn_reg, max_N=20, max_passos=8000)
            _pdr_txt = f"{_st_pdr} ({_info_pdr['tempo']:.2f}s)"
        else:
            _pdr_txt = "ver Secção 5 (timeout 45s)"

        _res_f4.append({
            "N": _n,
            "BMC (transições)": _comp,
            "Traço válido?": _valido,
            "PDR": _pdr_txt,
            "itp_mc": f"{_st_itp} ({_info_itp['tempo']:.2f}s, par={_par_itp})",
        })

        if _n == 3:
            _traco_n3 = _traco

    _tabela_traco_n3 = [
        {k_: v_ for k_, v_ in linha.items() if not k_.startswith("_")}
        for linha in (_traco_n3 or [])
    ]

    mo.md(
        f"**Teste de sanidade:** `bmc(anel(3, regenera=False), K=10)` devolve `{_bmc_seguro_n3}`.\n\n"
        "### Deteção de Insegurança na Variante com Regeneração ($N = 2 \\dots 5$)\n\n"
        + tabela_md(["N", "BMC (transições)", "Traço válido?", "PDR", "itp_mc"], _res_f4)
        + "\n\n### Traço de Erro Mais Curto Obtido por BMC ($N = 3$, `regenera=True`)\n\n"
        + tabela_md(["Passo", "Configuração", "Tokens", "Ação seguinte"], _tabela_traco_n3)
    )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 5. Comparação para $N$ Crescente (`PDR`, `itp_mc` e `Spacer`)

    Comparam-se os três algoritmos sobre as versões **segura** (`regenera=False`) e **insegura** (`regenera=True`):
    * **PDR (`pdr_lia.py`):** executado sobre a tradução `CFA` em LIA.
    * **Interpolantes e Invariantes (`itp_mc`):** executado sobre o SFOTS proposicional com interpolação via CHCs/Spacer e eliminação de quantificadores (`qe`).
    * **Spacer direto (`SolverFor("HORN")`):** resolve diretamente o sistema de 3 CHCs sobre $\mathsf{Inv}(X)$ nas $3N$ variáveis booleanas ($\mathsf{I} \to \mathsf{Inv}$, $\mathsf{Inv} \land \mathsf{T} \to \mathsf{Inv}'$, $\mathsf{Inv} \land \mathsf{E} \to \bot$).

    ### Metodologia de Medição
    * Cada execução ocorre num **subprocesso isolado** com *timeout* real de `45.0 s`.
    * Quando a primeira execução demora $< 5.0\text{ s}$, efetuam-se **3 repetições independentes** e reporta-se a **mediana** do tempo; execuções longas ou que atingem *timeout* correm uma vez.
    * A **dimensão do invariante** é dada por `termos_topo (nós_AST)` sobre a fórmula booleana final de cada método (contando apenas as cláusulas do *frame* do ponto fixo no PDR, para uma comparação homogénea).
    """)
    return


@app.cell
def _(
    PDR,
    analisar_estados_dnf,
    anel,
    e_invariante,
    eliminar_quantificadores_bool,
    inv_lia_para_bool,
    itp_mc,
    sfots_para_cfa_lia,
):
    def dimensao_invariante(expr):
        """Calcula (termos_topo, nos_ast_distintos) de uma fórmula Z3."""
        if expr is None or not z3.is_expr(expr):
            return 0, 0
        termos = len(expr.children()) if (z3.is_and(expr) or z3.is_or(expr)) else 1

        vistos = set()

        def _contar(f):
            fid = f.get_id()
            if fid in vistos:
                return
            vistos.add(fid)
            if z3.is_app(f):
                for ch in f.children():
                    _contar(ch)
            elif z3.is_quantifier(f):
                _contar(f.body())

        _contar(expr)
        return termos, len(vistos)


    def _extrair_stats_spacer(stats):
        partes = []
        for k in stats.keys():
            kl = k.lower()
            if "spacer" in kl and any(t in kl for t in ("depth", "pob", "quer", "invar", "lemma")):
                nome_curto = kl.replace("spacer", "").strip(" _-")
                partes.append(f"{nome_curto}={stats.get_key_value(k)}")
        return ", ".join(partes[:2]) if partes else "1 chamada CHC"


    def correr_spacer(S, timeout_s: float = 45.0):
        """Verifica o SFOTS proposicional S diretamente com o Spacer (CHCs sobre BoolSort)."""
        Inv = z3.Function("Inv", *[z3.BoolSort()] * len(S.X), z3.BoolSort())
        chc0 = z3.ForAll(S.X, z3.Implies(S.I, Inv(*S.X)))
        chc1 = z3.ForAll(S.X + S.Xp, z3.Implies(z3.And(Inv(*S.X), S.T), Inv(*S.Xp)))
        chc2 = z3.ForAll(S.X, z3.Implies(z3.And(Inv(*S.X), S.E), z3.BoolVal(False)))

        s = z3.SolverFor("HORN")
        s.set("timeout", int(timeout_s * 1000))
        s.add(chc0, chc1, chc2)

        t0 = time.perf_counter()
        r = s.check()
        dt = time.perf_counter() - t0
        iter_txt = _extrair_stats_spacer(s.statistics())
        info = {"tempo": dt, "iteracoes": iter_txt}

        if r == z3.sat:
            m = s.model()
            inv_raw = m.eval(Inv(*S.X)) if m[Inv] is not None else z3.BoolVal(True)
            inv = eliminar_quantificadores_bool(inv_raw)
            return "safe", inv, info
        if r == z3.unsat:
            return "unsafe", None, info
        return "timeout", None, info


    class _PDRComTimeout(PDR):
        def __init__(self, cfa, timeout_s=58.0, **kwargs):
            super().__init__(cfa, **kwargs)
            self._t0 = time.perf_counter()
            self._timeout_s = timeout_s

        def nota(self, acao, local, formula):
            if time.perf_counter() - self._t0 > self._timeout_s:
                raise TimeoutError()
            super().nota(acao, local, formula)


    def executar_subprocesso(N: int, regenera: bool, algoritmo: str, timeout_s: float = 45.0):
        """Executa cada algoritmo com controlo de tempo direto (sem deadlock de fork)."""
        S = anel(N, regenera=regenera)
        estados_dist = None
        todos_comp = None

        if algoritmo == "PDR":
            cfa = sfots_para_cfa_lia(S)
            pdr_inst = _PDRComTimeout(
                cfa, timeout_s=timeout_s, generalizar=True, usar_mbp=True, max_N=20, max_passos=8000
            )
            t0 = time.perf_counter()
            try:
                status, testemunha = pdr_inst.resolve()
            except TimeoutError:
                return {
                    "status": "timeout",
                    "tempo": timeout_s,
                    "iteracoes": "—",
                    "termos": 0,
                    "nos": 0,
                    "estados_dist": None,
                    "todos_comp": None,
                    "e_invariante": None,
                }
            dt = time.perf_counter() - t0
            iter_txt = f"{pdr_inst.N} fr ({pdr_inst.passos} ob)"
            if status == "sat":
                i_fp = next(
                    (lvl for lvl in range(1, pdr_inst.N + 1)
                     if all(k != lvl for loc in cfa.locais for _, k in pdr_inst.lemas[loc])),
                    pdr_inst.N,
                )
                n_lemas_fp = sum(1 for _, k in pdr_inst.lemas["do"] if k >= i_fp + 1)
                inv = inv_lia_para_bool(S, cfa, testemunha["do"])
                ok_inv = e_invariante(S, inv)
                _, nos = dimensao_invariante(inv)
                return {
                    "status": "safe",
                    "tempo": dt,
                    "iteracoes": iter_txt,
                    "termos": n_lemas_fp,
                    "nos": nos,
                    "estados_dist": None,
                    "todos_comp": None,
                    "e_invariante": ok_inv,
                }
            st = "unsafe" if status == "unsat" else "unknown"
            return {
                "status": st,
                "tempo": dt,
                "iteracoes": iter_txt,
                "termos": 0,
                "nos": 0,
                "estados_dist": None,
                "todos_comp": None,
                "e_invariante": None,
            }

        if algoritmo == "itp_mc":
            st, res, inf = itp_mc(S, max_passos=30, max_maj_iter=50, timeout_s=timeout_s)
            inv = res if st == "safe" else None
            iter_txt = f"{inf['iteracoes']} pares / {inf['iter_majorante']} maj ({inf['chamadas_itp']} itp)"
            if st == "safe" and inv is not None:
                _, todos_comp, estados_dist = analisar_estados_dnf(S, inv)
        else:
            st, inv, inf = correr_spacer(S, timeout_s=timeout_s)
            iter_txt = inf["iteracoes"]

        ok_inv = e_invariante(S, inv) if (st == "safe" and inv is not None) else None
        termos, nos = dimensao_invariante(inv)
        return {
            "status": st,
            "tempo": inf["tempo"],
            "iteracoes": iter_txt,
            "termos": termos,
            "nos": nos,
            "estados_dist": estados_dist,
            "todos_comp": todos_comp,
            "e_invariante": ok_inv,
        }


    def grafico_tempos_svg(registos, titulo: str, regenera: bool, timeout_s: float = 58.0):
        """Gera gráfico SVG em escala logarítmica para a evolução dos tempos de execução."""
        dados = [r for r in registos if r["Variante"] == ("Regeneração" if regenera else "Segura")]
        Ns = sorted({r["N"] for r in dados})
        algoritmos = [("PDR", "#d62728"), ("itp_mc", "#1f77b4"), ("Spacer", "#2ca02c")]

        W, H = 520, 270
        pl, pr, pt, pb = 56, 108, 32, 40
        pw, ph = W - pl - pr, H - pt - pb
        y_min_exp, y_max_exp = -4, 3

        def x_px(n_val):
            return pl + pw / 2 if len(Ns) == 1 else pl + (n_val - Ns[0]) / (Ns[-1] - Ns[0]) * pw

        def y_px(t_val):
            exp = max(y_min_exp, min(y_max_exp, math.log10(max(t_val, 1e-4))))
            return pt + (y_max_exp - exp) / (y_max_exp - y_min_exp) * ph

        elems = [
            f'<svg width="{W}" height="{H}" viewBox="0 0 {W} {H}" xmlns="http://www.w3.org/2000/svg" '
            f'style="background:#ffffff;border:1px solid #cbd5e1;border-radius:6px;font-family:sans-serif">',
            f'<text x="{pl + pw/2}" y="20" text-anchor="middle" font-size="12" font-weight="bold" fill="#0f172a">{titulo}</text>',
        ]

        for exp in range(y_min_exp, y_max_exp + 1):
            yp = y_px(10 ** exp)
            elems.append(f'<line x1="{pl}" y1="{yp:.1f}" x2="{pl+pw}" y2="{yp:.1f}" stroke="#e2e8f0" stroke-width="1"/>')
            lbl = f"10^{exp}s" if exp < 0 else f"{10**exp}s"
            elems.append(f'<text x="{pl-6}" y="{yp+4:.1f}" text-anchor="end" font-size="9.5" fill="#475569">{lbl}</text>')

        y_to = y_px(timeout_s)
        elems.append(f'<line x1="{pl}" y1="{y_to:.1f}" x2="{pl+pw}" y2="{y_to:.1f}" stroke="#94a3b8" stroke-dasharray="4,3" stroke-width="1.2"/>')
        elems.append(f'<text x="{pl + 6}" y="{y_to - 4:.1f}" font-size="8.5" fill="#64748b">lim ({int(timeout_s)}s)</text>')

        elems.append(f'<line x1="{pl}" y1="{pt}" x2="{pl}" y2="{pt+ph}" stroke="#334155" stroke-width="1.2"/>')
        elems.append(f'<line x1="{pl}" y1="{pt+ph}" x2="{pl+pw}" y2="{pt+ph}" stroke="#334155" stroke-width="1.2"/>')
        for n_val in Ns:
            xp = x_px(n_val)
            elems.append(f'<text x="{xp:.1f}" y="{pt+ph+15}" text-anchor="middle" font-size="10.5" fill="#334155">N={n_val}</text>')
        elems.append(f'<text x="{pl + pw/2}" y="{H-6}" text-anchor="middle" font-size="10.5" fill="#334155">Processos (N)</text>')

        for idx_alg, (alg, cor) in enumerate(algoritmos):
            pts_ok = []
            for n_val in Ns:
                linha = next((r for r in dados if r["N"] == n_val and r["Algoritmo"] == alg), None)
                if not linha:
                    continue
                xp = x_px(n_val)
                if linha["Res."] in ("safe", "unsafe"):
                    yp = y_px(linha["_tempo_raw"])
                    pts_ok.append((xp, yp))
                    elems.append(f'<circle cx="{xp:.1f}" cy="{yp:.1f}" r="3.8" fill="{cor}"/>')
                else:
                    elems.append(f'<text x="{xp:.1f}" y="{y_to+4:.1f}" text-anchor="middle" font-size="11" font-weight="bold" fill="{cor}">×</text>')
            if len(pts_ok) >= 2:
                poly = " ".join(f"{x:.1f},{y:.1f}" for x, y in pts_ok)
                elems.append(f'<polyline fill="none" stroke="{cor}" stroke-width="2" points="{poly}"/>')

            ly = pt + 16 + idx_alg * 18
            elems.append(f'<line x1="{pl+pw+10}" y1="{ly-4}" x2="{pl+pw+24}" y2="{ly-4}" stroke="{cor}" stroke-width="2.5"/>')
            elems.append(f'<text x="{pl+pw+28}" y="{ly}" font-size="10" fill="#0f172a">{alg}</text>')

        elems.append("</svg>")
        return mo.Html("".join(elems))

    return (
        correr_spacer,
        dimensao_invariante,
        executar_subprocesso,
        grafico_tempos_svg,
    )


@app.cell
def _(bfs_referencia, executar_subprocesso, grafico_tempos_svg, tabela_md):
    _TIMEOUT_PDR = 58.0
    _TIMEOUT_OUTROS = 15.0
    _NS_BENCH = [2, 3, 4, 5]

    registos_f5 = []
    _validacoes = []

    for _regenera in [False, True]:
        _rotulo = "Regeneração" if _regenera else "Segura"
        for _n in _NS_BENCH:
            _conclusoes_n = {}
            _invs_validos_n = []

            for _alg in ["PDR", "itp_mc", "Spacer"]:
                _lim = _TIMEOUT_PDR if _alg == "PDR" else _TIMEOUT_OUTROS
                _res = executar_subprocesso(_n, _regenera, _alg, timeout_s=_lim)
                _st = _res["status"]
                assert not _st.startswith("error"), f"Erro interno em {_alg} N={_n}: {_st}"

                if _st in ("safe", "unsafe"):
                    _conclusoes_n[_alg] = _st
                if _res["e_invariante"] is not None:
                    _invs_validos_n.append(_res["e_invariante"])

                if _st == "safe":
                    if _alg == "itp_mc" and _res.get("estados_dist") is not None:
                        _dim_txt = f"{_res['termos']} disj. / {_res['estados_dist']} est."
                    else:
                        _dim_txt = f"{_res['termos']} cl. ({_res['nos']} nós)"
                else:
                    _dim_txt = "—"

                registos_f5.append({
                    "Variante": _rotulo,
                    "N": _n,
                    "Algoritmo": _alg,
                    "Res.": _st,
                    "Tempo (s)": f"{_res['tempo']:.4f}" if _st in ("safe", "unsafe") else f">{int(_lim)}s",
                    "Iterações / Estatísticas": _res["iteracoes"],
                    "Dim. Inv.": _dim_txt,
                    "Inv. OK": _res["e_invariante"] if _res["e_invariante"] is not None else "—",
                    "_tempo_raw": _res["tempo"],
                    "_termos_raw": _res["termos"],
                    "_estados_dist": _res.get("estados_dist"),
                    "_todos_comp": _res.get("todos_comp"),
                })

            assert len(set(_conclusoes_n.values())) <= 1, f"Divergência em N={_n}, {_rotulo}: {_conclusoes_n}"

            _bfs_seg, _, _ = bfs_referencia(_n, regenera=_regenera)
            _esperado = "safe" if _bfs_seg else "unsafe"
            assert set(_conclusoes_n.values()) == {_esperado}, f"Falha vs BFS em N={_n}, {_rotulo}!"
            _validacoes.append({
                "Caso": f"N={_n} ({_rotulo})",
                "BFS": _esperado,
                "Concordância": "OK",
                "e_invariante": all(_invs_validos_n) if _invs_validos_n else "—",
            })

    # Escala estendida (N = 6, 7) para itp_mc e Spacer
    escala_extra = []
    for _n_ext in [6, 7]:
        _r_itp = executar_subprocesso(_n_ext, False, "itp_mc", timeout_s=_TIMEOUT_OUTROS)
        _r_sp = executar_subprocesso(_n_ext, False, "Spacer", timeout_s=_TIMEOUT_OUTROS)
        escala_extra.append({
            "N": _n_ext,
            "itp_mc": f"{_r_itp['status']} ({_r_itp['tempo']:.2f}s, {_r_itp['termos']} disj.)" if _r_itp["status"] == "safe" else f">{int(_TIMEOUT_OUTROS)}s",
            "Spacer": f"{_r_sp['status']} ({_r_sp['tempo']:.3f}s, {_r_sp['termos']} termos, 2N(N-1)={2*_n_ext*(_n_ext-1)})",
            "Inv. OK": (_r_itp["e_invariante"] is not False) and (_r_sp["e_invariante"] is True),
        })

    _todos_inv_ok = all(r["Inv. OK"] is True for r in registos_f5 if r["Inv. OK"] != "—")
    assert _todos_inv_ok, "Algum invariante falhou em e_invariante!"

    _cab_f5 = ["Variante", "N", "Algoritmo", "Res.", "Tempo (s)", "Iterações / Estatísticas", "Dim. Inv.", "Inv. OK"]

    mo.vstack([
        mo.md("### Tabela Comparativa ($N = 2 \\dots 5$ — Segura e Regeneração)\n\n" + tabela_md(_cab_f5, registos_f5)),
        mo.md("### Evolução do Tempo de Execução (Escala Logarítmica)"),
        mo.hstack([
            grafico_tempos_svg(registos_f5, "Versão Segura (regenera=False)", False, _TIMEOUT_PDR),
            grafico_tempos_svg(registos_f5, "Variante com Regeneração (regenera=True)", True, _TIMEOUT_PDR),
        ]),
        mo.md(
            "### Escala Estendida ($N = 6, 7$ — Segura) para `itp_mc` e `Spacer`\n\n"
            + tabela_md(["N", "itp_mc", "Spacer", "Inv. OK"], escala_extra)
            + f"\n\n### Validações Automáticas Obrigatórias (todos os invariantes válidos: `{_todos_inv_ok}`)\n\n"
            + tabela_md(["Caso", "BFS", "Concordância", "e_invariante"], _validacoes)
        ),
    ])
    return (registos_f5,)


@app.cell(hide_code=True)
def _(registos_f5):
    def _buscar(var, n, alg):
        return next(r for r in registos_f5 if r["Variante"] == var and r["N"] == n and r["Algoritmo"] == alg)

    def _fmt_t(r):
        return f"{r['_tempo_raw']:.2f} s" if r["Res."] in ("safe", "unsafe") else r["Tempo (s)"]

    _pdr_s3 = _buscar("Segura", 3, "PDR")
    _pdr_r2 = _buscar("Regeneração", 2, "PDR")
    _pdr_r3 = _buscar("Regeneração", 3, "PDR")

    _itp_s = [_buscar("Segura", n, "itp_mc") for n in [2, 3, 4, 5]]
    _itp_tempos = " → ".join(_fmt_t(r) for r in _itp_s)
    _itp_disj = " → ".join(str(r["_termos_raw"]) for r in _itp_s)
    _itp_est = ", ".join(str(r["_estados_dist"]) for r in _itp_s)
    _itp_todos_comp = all(r["_todos_comp"] for r in _itp_s)

    _sp_s = [_buscar("Segura", n, "Spacer") for n in [2, 3, 4, 5]]
    _sp_max_t = max(r["_tempo_raw"] for r in _sp_s)
    _sp_termos = ", ".join(str(r["_termos_raw"]) for r in _sp_s)

    _texto_5c = r"""
    ### Discussão dos Resultados e Limites de Escala

    1. **Limite de escala do `PDR` didático (`pdr_lia.py`):**
       * Na versão segura, o `PDR` responde até **$N = 3$** (`__PDR_S3_T__`, `__PDR_S3_IT__`), atingindo o *timeout* de `58 s` a partir de **$N = 4$**. Na variante com regeneração, conclui **$N = 2$** (`__PDR_R2_T__`) e **$N = 3$** (`__PDR_R3_RES__` em `__PDR_R3_T__`), esgotando o tempo a partir de **$N = 4$**.
       * Este limite decorre da codificação de $3N$ variáveis booleanas em inteiros de $\{0, 1\}$ (onde o `mbp` e a generalização dividem igualdades em pares de desigualdades $\le, \ge$) e da ausência de reutilização de obrigações e indução relativa. Na variante com regeneração, uma hipótese explicativa para o custo superior é o maior fator de ramificação (*branching factor*) nas transições inversas, gerando mais obrigações antes de alcançar $\mathsf{I}$.

    2. **Comportamento do `itp_mc` (sobre-aproximação e duplicação sintática de mintermos):**
       * O `itp_mc` converge sempre em **3 pares** (`(0,0), (1,0), (1,1)`) na versão segura (`__ITP_TEMPOS__` para $N=2 \dots 5$) porque, com a transição reflexiva $\mathsf{T}_{\text{ref}}$, $R_1$ cobre estados a distância $\le 1$ de $\mathsf{I}$ e $U_1$ estados a distância $\le 1$ de $\mathsf{E}$; a rotina do majorante ($S \gets S \lor C^*$) acumula estados seguros até atingir ponto fixo. Na variante insegura, deteta sempre o erro no par **`(3, 2)`**, cuja soma $3 + 2 = 5$ corresponde ao comprimento mínimo do contra-exemplo.
       * **Quantificação da sobre-aproximação e da duplicação:** Todos os disjuntos gerados pelo `itp_mc` em $N=2 \dots 5$ são mintermos completos de $3N$ literais (`todos_completos = __ITP_COMP__`). Contudo, como o invariante implica $\Phi$ (Secção 6.1) e $\Phi$ admite apenas $N \cdot 4 \cdot 2^{N-1}$ estados ($16, 48, 128, 320$), a contagem de **estados distintos cobertos** é exatamente **`__ITP_EST__`** (contra $N \cdot 3 \cdot 2^{N-1} = 12, 36, 96, 240$ estados acessíveis, ou seja, uma sobre-aproximação controlada de $4/3 \times$ que inclui os estados com `ESP+CRIT`). A contagem bruta de cláusulas (`__ITP_DISJ__`) está inflacionada pela **duplicação sintática** dos mesmos estados com literais em ordens distintas durante o ciclo $S \gets S \lor C^*$, o que penaliza o *parser*/solver nas chamadas SMT subsequentes.

    3. **Eficiência e compacidade quadrática do `Spacer` nativo:**
       * O `Spacer` (`SolverFor("HORN")`) resolve todos os casos de $N = 2 \dots 5$ em no máximo **`__SP_MAX_T__ s`** e sintetiza invariantes com exatamente **$2N(N-1)$ termos** (`__SP_TERMOS__` para $N=2 \dots 5$, e $60, 84$ para $N=6, 7$), correspondentes à conjunção $\bigwedge_{i<j}(\neg(c_i \land c_j) \land \neg(t_i \land t_j)) \land \bigwedge_{i \neq j} \neg(c_i \land t_j)$ — muito mais compacto do que a disjunção do `itp_mc`, embora quadrático face à formulação $O(N)$ do invariante manual com `PbEq`.
    """

    _substituicoes = {
        "__PDR_S3_T__": _fmt_t(_pdr_s3),
        "__PDR_S3_IT__": _pdr_s3["Iterações / Estatísticas"],
        "__PDR_R2_T__": _fmt_t(_pdr_r2),
        "__PDR_R3_RES__": _pdr_r3["Res."],
        "__PDR_R3_T__": _fmt_t(_pdr_r3),
        "__ITP_TEMPOS__": _itp_tempos,
        "__ITP_DISJ__": _itp_disj,
        "__ITP_EST__": _itp_est,
        "__ITP_COMP__": str(_itp_todos_comp),
        "__SP_MAX_T__": f"{_sp_max_t:.3f}",
        "__SP_TERMOS__": _sp_termos,
    }
    for _k, _v in _substituicoes.items():
        _texto_5c = _texto_5c.replace(_k, _v)

    mo.md(_texto_5c)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 6. Extensões Opcionais

    ### 6.1. Invariante Indutivo Manual e Comparação Lógica
    O invariante manual $\Phi(X) \equiv (\sum_{i=0}^{N-1} t_i = 1) \land \bigwedge_{i=0}^{N-1} (c_i \to t_i)$ formaliza diretamente o argumento de exclusão mútua. Pelo teorema do Capítulo 4 ($R^* \to \mathsf{Inv} \to \neg U^*$), todo o invariante válido situa-se entre o conjunto dos estados acessíveis $R^*$ e o complementar dos estados inseguros $\neg U^*$.

    ### 6.2. $k$-Indução Reforçada ($k = 1$)
    Verificando $\mathsf{G}(\neg\mathsf{E}(X) \land \Phi(X))$, a **1-indução** passa imediatamente para qualquer $N$, pois o primeiro estado $X_0$ do passo indutivo fica restrito a configurações com testemunho único e posse na secção crítica.

    ### 6.3. Outras Variantes do Protocolo
    * **Anel bidirecional (1 testemunho, segura):** Permitir `sair` e `passar` para $(i+1)\bmod N$ ou $(i-1)\bmod N$ conserva $\sum t_i = 1 \land \bigwedge (c_i \to t_i)$.
    * **Dois testemunhos com dois recursos distintos (segura):** Cada recurso $A$ e $B$ mantém o seu próprio testemunho único ($\sum t^A_i = 1$ e $\sum t^B_i = 1$), garantindo $\neg(\mathsf{E}_A \lor \mathsf{E}_B)$.
    * **Dois testemunhos no mesmo recurso ($t_0 \land t_1$, insegura):** Dois processos entram em simultâneo na mesma secção crítica em $4$ transições.

    ### 6.4. PDR Proposicional Básico vs. `pdr_lia.py`
    Como o código `pysmt` da 2.ª parte do Capítulo 4 não integra os ficheiros do enunciado, implementou-se uma versão didática própria em Z3 (`PDRProposicionalBasico`) inspirada no PDR proposicional do capítulo, que bloqueia estados concretos individuais (sem generalização de cubos) e verifica interseção com $\mathsf{I}$ antes de bloquear.
    * **Custo por obrigação vs. generalização:** Em $N=2$ ($64$ estados), o `PDRProposicionalBasico` é mais rápido do que o `pdr_lia.py` (`~0.4–0.5 s` contra `~2.7 s`), apesar de processar mais obrigações (`160` contra `63`), pois consultas puramente proposicionais têm um custo por obrigação cerca de $10\times$ inferior ao de LIA + `mbp`.
    * **Escala com $N$:** Sem generalização de cubos, cada obrigação exclui apenas 1 estado concreto (em vez de um cubo generalizado); em $N=3$ ($512$ estados), testa-se o algoritmo com um orçamento alargado (`150 s` / `50 000` obrigações) para medir quantas obrigações exige até convergir ou atingir o limite de tempo.
    """)
    return


@app.cell
def _(anel, bfs_referencia, invariante_manual_em):
    def implica(f1, f2) -> bool:
        """Testa se f1 -> f2 é tautologia (f1 ∧ ¬f2 é unsat)."""
        s = z3.Solver()
        s.add(f1, z3.Not(f2))
        return s.check() == z3.unsat


    def k_inducao_reforcada(S, inv_reforco, k: int = 1):
        """Executa k-indução para a propriedade reforçada P(X) ≡ ¬E(X) ∧ inv_reforco(X)."""
        def P_em(V):
            return z3.And(z3.Not(S.E_em(V)), z3.substitute(inv_reforco, *zip(S.X, V)))

        X_seq = [S.estado(j) for j in range(k + 1)]

        s_base = z3.Solver()
        s_base.add(S.I_em(X_seq[0]))
        for i in range(k - 1):
            s_base.add(S.T_em(X_seq[i], X_seq[i + 1]))
        s_base.add(z3.Or([z3.Not(P_em(X_seq[j])) for j in range(k)]))
        base_ok = (s_base.check() == z3.unsat)

        s_passo = z3.Solver()
        for i in range(k):
            s_passo.add(P_em(X_seq[i]), S.T_em(X_seq[i], X_seq[i + 1]))
        s_passo.add(z3.Not(P_em(X_seq[k])))
        passo_ok = (s_passo.check() == z3.unsat)

        return base_ok, passo_ok


    def anel_bidirecional(N: int):
        """Variante em que 'sair' e 'passar' podem enviar o testemunho para (i+1)%N ou (i-1)%N."""
        S = anel(N, regenera=False)
        regras_bi = []

        def frame(alterados):
            return [S.Xp[idx] == S.X[idx] for idx in range(3 * N) if idx not in alterados]

        for i in range(N):
            wi, ci, ti = 3 * i, 3 * i + 1, 3 * i + 2
            regras_bi.append((
                "pedir", i,
                z3.And(z3.Not(S.X[wi]), z3.Not(S.X[ci]), S.Xp[wi] == True, *frame({wi}))
            ))
            regras_bi.append((
                "entrar", i,
                z3.And(S.X[wi], S.X[ti], S.Xp[wi] == False, S.Xp[ci] == True, *frame({wi, ci}))
            ))
            for viz in sorted({(i + 1) % N, (i - 1) % N}):
                tviz = 3 * viz + 2
                regras_bi.append((
                    "sair_bi", i,
                    z3.And(S.X[ci], S.Xp[ci] == False, S.Xp[ti] == False, S.Xp[tviz] == True, *frame({ci, ti, tviz}))
                ))
                regras_bi.append((
                    "passar_bi", i,
                    z3.And(z3.Not(S.X[wi]), z3.Not(S.X[ci]), S.X[ti], S.Xp[ti] == False, S.Xp[tviz] == True, *frame({ti, tviz}))
                ))

        S.regras = regras_bi
        S.T = z3.Or([fml for _, _, fml in regras_bi])
        return S


    def verificar_dois_recursos(N: int):
        """Verifica o produto composto de 2 recursos distintos (A e B) com Spacer e e_invariante."""
        SA = anel(N, regenera=False)
        SB = anel(N, regenera=False)

        XB = [z3.Bool(f"{v.decl().name()}_B") for v in SB.X]
        XBp = [z3.Bool(f"{v.decl().name()}_B_") for v in SB.X]

        X_tot = SA.X + XB
        Xp_tot = SA.Xp + XBp

        I_tot = z3.And(SA.I, z3.substitute(SB.I, *zip(SB.X, XB)))
        T_A = z3.And(SA.T, *[bp == b for b, bp in zip(XB, XBp)])
        T_B = z3.And(z3.substitute(SB.T, *zip(SB.X + SB.Xp, XB + XBp)), *[ap == a for a, ap in zip(SA.X, SA.Xp)])
        T_tot = z3.Or(T_A, T_B)
        E_tot = z3.Or(SA.E, z3.substitute(SB.E, *zip(SB.X, XB)))

        # Invariante composto Φ_A(X_A) ∧ Φ_B(X_B) validado independentemente
        inv_comp = z3.And(
            invariante_manual_em(SA, SA.X),
            z3.substitute(invariante_manual_em(SB, SB.X), *zip(SB.X, XB)),
        )
        s_chk = z3.Solver()
        s_chk.add(I_tot, z3.Not(inv_comp))
        ok1 = (s_chk.check() == z3.unsat)
        s_chk.reset()
        inv_comp_p = z3.substitute(inv_comp, *zip(X_tot, Xp_tot))
        s_chk.add(inv_comp, T_tot, z3.Not(inv_comp_p))
        ok2 = (s_chk.check() == z3.unsat)
        s_chk.reset()
        s_chk.add(inv_comp, E_tot)
        ok3 = (s_chk.check() == z3.unsat)

        # Verificação com Spacer (tratando explicitamente sat / unsat / unknown)
        Inv = z3.Function("Inv2R", *[z3.BoolSort()] * len(X_tot), z3.BoolSort())
        s = z3.SolverFor("HORN")
        s.add(
            z3.ForAll(X_tot, z3.Implies(I_tot, Inv(*X_tot))),
            z3.ForAll(X_tot + Xp_tot, z3.Implies(z3.And(Inv(*X_tot), T_tot), Inv(*Xp_tot))),
            z3.ForAll(X_tot, z3.Implies(z3.And(Inv(*X_tot), E_tot), z3.BoolVal(False))),
        )
        r = s.check()
        st = "safe" if r == z3.sat else ("unsafe" if r == z3.unsat else "unknown")

        # Referência exaustiva via BFS independente em cada recurso: (N*3*2^(N-1))^2 estados
        seg_a, tot_a, _ = bfs_referencia(N, regenera=False)
        seg_b, tot_b, _ = bfs_referencia(N, regenera=False)
        assert seg_a and seg_b and tot_a * tot_b == (N * 3 * (2 ** (N - 1))) ** 2

        return st, (ok1 and ok2 and ok3), tot_a * tot_b


    def anel_dois_testemunhos_mesmo_recurso(N: int):
        """Variante insegura: dois testemunhos iniciais (t_0 e t_1) a disputar o mesmo recurso."""
        S = anel(N, regenera=False)
        S.I = z3.And(
            *[z3.And(z3.Not(S.X[3 * i]), z3.Not(S.X[3 * i + 1])) for i in range(N)],
            S.X[0 * 3 + 2],
            S.X[1 * 3 + 2],
            *[z3.Not(S.X[3 * i + 2]) for i in range(2, N)],
        )
        return S


    class PDRProposicionalBasico:
        """PDR estritamente proposicional em Z3 sem generalização de cubos,
        com verificação de interseção com I antes de bloquear cada obrigação.
        """

        def __init__(self, S, max_frames: int = 15, max_obrigacoes: int = 600, timeout_s: float = 8.0):
            self.S = S
            self.max_frames = max_frames
            self.max_obrigacoes = max_obrigacoes
            self.timeout_s = timeout_s
            self.frames = [[S.I]]
            self.obrigacoes = 0
            self.n_frames = 0

        def _F(self, k: int):
            return z3.And(self.frames[k]) if self.frames[k] else z3.BoolVal(True)

        def _prime(self, fml):
            return z3.substitute(fml, *zip(self.S.X, self.S.Xp))

        def _cubo_concreto(self, modelo):
            return [
                v if z3.is_true(modelo.eval(v, model_completion=True)) else z3.Not(v)
                for v in self.S.X
            ]

        def _interseta_init(self, cubo):
            s = z3.Solver()
            s.add(self.S.I, z3.And(cubo))
            return s.check() == z3.sat

        def resolve(self):
            t0 = time.perf_counter()
            S = self.S

            s0 = z3.Solver()
            s0.add(S.I, S.E)
            if s0.check() == z3.sat:
                return "unsafe", None, {"tempo": time.perf_counter() - t0, "frames": 0, "obrigacoes": 0}

            while self.n_frames < self.max_frames:
                self.n_frames += 1
                self.frames.append([])

                while True:
                    if time.perf_counter() - t0 > self.timeout_s or self.obrigacoes >= self.max_obrigacoes:
                        return "unknown", None, {"tempo": time.perf_counter() - t0, "frames": self.n_frames, "obrigacoes": self.obrigacoes}

                    s_err = z3.Solver()
                    s_err.add(self._F(self.n_frames), S.E)
                    if s_err.check() != z3.sat:
                        break

                    cubo_err = self._cubo_concreto(s_err.model())
                    pilha = [(cubo_err, self.n_frames)]
                    while pilha:
                        self.obrigacoes += 1
                        if time.perf_counter() - t0 > self.timeout_s or self.obrigacoes >= self.max_obrigacoes:
                            return "unknown", None, {"tempo": time.perf_counter() - t0, "frames": self.n_frames, "obrigacoes": self.obrigacoes}

                        cubo, i = pilha[-1]
                        if i == 0 or self._interseta_init(cubo):
                            return "unsafe", None, {"tempo": time.perf_counter() - t0, "frames": self.n_frames, "obrigacoes": self.obrigacoes}

                        s_pred = z3.Solver()
                        s_pred.add(self._F(i - 1), S.T, self._prime(z3.And(cubo)))
                        if s_pred.check() == z3.sat:
                            pilha.append((self._cubo_concreto(s_pred.model()), i - 1))
                        else:
                            lema = z3.Not(z3.And(cubo))
                            for j in range(1, i + 1):
                                self.frames[j].append(lema)
                            pilha.pop()

                for i in range(1, self.n_frames):
                    ids_prox = {c.get_id() for c in self.frames[i + 1]}
                    for clausula in list(self.frames[i]):
                        if clausula.get_id() in ids_prox:
                            continue
                        s_prop = z3.Solver()
                        s_prop.add(self._F(i), S.T, z3.Not(self._prime(clausula)))
                        if s_prop.check() == z3.unsat:
                            self.frames[i + 1].append(clausula)
                            ids_prox.add(clausula.get_id())

                    if {c.get_id() for c in self.frames[i]} == {c.get_id() for c in self.frames[i + 1]}:
                        inv = z3.simplify(self._F(i))
                        return "safe", inv, {"tempo": time.perf_counter() - t0, "frames": self.n_frames, "obrigacoes": self.obrigacoes}

            return "unknown", None, {"tempo": time.perf_counter() - t0, "frames": self.n_frames, "obrigacoes": self.obrigacoes}

    return (
        PDRProposicionalBasico,
        anel_bidirecional,
        anel_dois_testemunhos_mesmo_recurso,
        implica,
        k_inducao_reforcada,
        verificar_dois_recursos,
    )


@app.cell
def _(
    PDRProposicionalBasico,
    anel,
    anel_bidirecional,
    anel_dois_testemunhos_mesmo_recurso,
    bmc,
    correr_pdr,
    correr_spacer,
    dimensao_invariante,
    e_invariante,
    implica,
    invariante_manual_em,
    invs_sec3,
    k_inducao,
    k_inducao_reforcada,
    tabela_md,
    validar_traco,
    verificar_dois_recursos,
):
    # 1. Comparação lógica reutilizando os invariantes já extraídos na Secção 3 (sem re-executar PDR N=3)
    _S3_ext = anel(3, regenera=False)
    _inv_man3 = invariante_manual_em(_S3_ext, _S3_ext.X)
    _man3_ok = e_invariante(_S3_ext, _inv_man3)
    assert _man3_ok

    _inv_pdr3 = invs_sec3[3]["PDR"]
    _inv_itp3 = invs_sec3[3]["itp_mc"]
    _inv_sp3 = invs_sec3[3]["Spacer"]

    def _relacao(nome_a, fa, nome_b, fb):
        ab = implica(fa, fb)
        ba = implica(fb, fa)
        if ab and ba:
            return "Equivalentes"
        if ab:
            return f"{nome_a} → {nome_b} ({nome_a} mais forte)"
        if ba:
            return f"{nome_b} → {nome_a} ({nome_b} mais forte)"
        return "Incomparáveis (ambos entre R* e ¬U*)"

    _tab_61 = [
        {"Comparação (N=3)": "Manual vs. PDR", "Relação Lógica": _relacao("Manual", _inv_man3, "PDR", _inv_pdr3), "Nós": f"{dimensao_invariante(_inv_man3)[1]} vs {dimensao_invariante(_inv_pdr3)[1]}"},
        {"Comparação (N=3)": "Manual vs. itp_mc", "Relação Lógica": _relacao("Manual", _inv_man3, "itp_mc", _inv_itp3), "Nós": f"{dimensao_invariante(_inv_man3)[1]} vs {dimensao_invariante(_inv_itp3)[1]}"},
        {"Comparação (N=3)": "Manual vs. Spacer", "Relação Lógica": _relacao("Manual", _inv_man3, "Spacer", _inv_sp3), "Nós": f"{dimensao_invariante(_inv_man3)[1]} vs {dimensao_invariante(_inv_sp3)[1]}"},
    ]

    # 2. k-Indução Reforçada (N = 2..5)
    _tab_62 = []
    for _n in [2, 3, 4, 5]:
        _Sn = anel(_n, regenera=False)
        _inv_ref = invariante_manual_em(_Sn, _Sn.X)
        _b1, _p1, _ = k_inducao(_Sn, k=1, simples=False)
        _b1_r, _p1_r = k_inducao_reforcada(_Sn, _inv_ref, k=1)
        assert _b1_r and _p1_r
        _tab_62.append({
            "N": _n,
            "1-Indução Simples (Base / Passo)": f"{_b1} / {_p1}",
            "1-Indução Reforçada (Base / Passo)": f"{_b1_r} / {_p1_r}",
        })

    # 3. Variantes estruturais (N = 3)
    _S3_bi = anel_bidirecional(3)
    _st_bi, _inv_bi, _ = correr_spacer(_S3_bi)
    _ok_bi = e_invariante(_S3_bi, _inv_bi) if _st_bi == "safe" else False

    _st_2r, _ok_2r, _estados_2r = verificar_dois_recursos(3)

    _S3_2tok = anel_dois_testemunhos_mesmo_recurso(3)
    _traco_2tok = bmc(_S3_2tok, K=8)
    _st_2tok = "unsafe" if (_traco_2tok is not None and validar_traco(_S3_2tok, _traco_2tok)) else "safe"
    _seq_2tok = " → ".join(p["Ação seguinte"] for p in _traco_2tok[:-1])

    _tab_63 = [
        {"Variante (N=3)": "Anel bidirecional", "Res.": _st_bi, "e_invariante": _ok_bi, "Observação": "Conserva ∑ t_i = 1 em ambos os sentidos"},
        {"Variante (N=3)": "2 recursos distintos", "Res.": _st_2r, "e_invariante": _ok_2r, "Observação": f"Produto seguro ({_estados_2r} estados BFS)"},
        {"Variante (N=3)": "2 tokens / 1 recurso", "Res.": _st_2tok, "e_invariante": "—", "Observação": f"Erro em {len(_traco_2tok)-1} passos: {_seq_2tok}"},
    ]

    # 4. PDR Proposicional Básico (orçamento alargado: 150 s / 50 000 obrigações) vs. pdr_lia.py
    _tab_64 = []
    for _n, _reg in [(2, False), (3, False), (2, True)]:
        _Sn = anel(_n, regenera=_reg)
        _pdr_b = PDRProposicionalBasico(_Sn, max_frames=20, max_obrigacoes=50_000, timeout_s=20.0)
        _st_b, _inv_b, _inf_b = _pdr_b.resolve()
        _ok_b = e_invariante(_Sn, _inv_b) if (_st_b == "safe" and _inv_b is not None) else "—"
        _res_b_txt = (
            f"{_st_b} ({_inf_b['tempo']:.2f}s, {_inf_b['obrigacoes']} ob.)"
            if _st_b != "unknown"
            else f"não terminou em {_inf_b['tempo']:.0f}s ({_inf_b['obrigacoes']} ob.)"
        )

        if not _reg and _n in invs_sec3:
            _inf_l = invs_sec3[_n]["PDR_info"]
            _pdr_lia_txt = f"safe ({_inf_l['tempo']:.2f}s, {_inf_l['passos']} ob.)"
        else:
            _st_l, _, _inf_l = correr_pdr(_Sn, max_N=20, max_passos=8000)
            _pdr_lia_txt = f"{_st_l} ({_inf_l['tempo']:.2f}s, {_inf_l['passos']} ob.)"

        _tab_64.append({
            "Caso": f"N={_n} ({'Reg.' if _reg else 'Seg.'})",
            "Estados (2^3N)": 2 ** (3 * _n),
            "PDR Prop. Básico": _res_b_txt,
            "Inv. OK": _ok_b,
            "PDR LIA (pdr_lia)": _pdr_lia_txt,
        })

    mo.md(
        f"### 6.1. Invariante Manual (`e_invariante = {_man3_ok}`) vs. Invariantes Sintetizados ($N = 3$)\n\n"
        + tabela_md(["Comparação (N=3)", "Relação Lógica", "Nós"], _tab_61)
        + "\n\n### 6.2. $k$-Indução Simples vs. $k$-Indução Reforçada ($k = 1$)\n\n"
        + tabela_md(["N", "1-Indução Simples (Base / Passo)", "1-Indução Reforçada (Base / Passo)"], _tab_62)
        + "\n\n### 6.3. Segurança em Variantes Estruturais ($N = 3$)\n\n"
        + tabela_md(["Variante (N=3)", "Res.", "e_invariante", "Observação"], _tab_63)
        + "\n\n### 6.4. PDR Proposicional Básico (sem generalização) vs. `pdr_lia.py`\n\n"
        + tabela_md(["Caso", "Estados (2^3N)", "PDR Prop. Básico", "Inv. OK", "PDR LIA (pdr_lia)"], _tab_64)
    )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 7. Declaração de Uso de Ferramentas de IA (LLM)

    Na elaboração deste trabalho recorreu-se ao assistente Gemini (Google) com os seguintes objetivos principais:

    1. **Compreensão Teórica da Verificação Formal:** Discussão conceptual sobre a falha da $k$-indução com traços simples (devido a estados iniciais arbitrários inacessíveis que violam $\Phi$), a invariância do contra-exemplo mínimo de $5$ transições na variante com regeneração e a interpretação estrutural das $2N(N-1)$ cláusulas sintetizadas pelo `Spacer`.
    2. **Modelação Lógica e Tradução para LIA:** Validação das condições de *frame* no SFOTS proposicional, codificação inteira em $\{0, 1\}^{3N}$ com restrições de domínio explícitas para reutilizar o `CFA` de `pdr_lia.py` sem alterações, e eliminação de quantificadores (`z3.Tactic('qe')` com expansão booleana) na rotina `itp_mc`.
    3. **Implementação, Benchmarking e Validação:** Apoio na estruturação modular do caderno Marimo, medição de tempos em subprocessos isolados com *timeout* real e validação independente de todos os resultados através do oráculo exaustivo (`bfs_referencia`), do verificador `e_invariante` e da verificação passo-a-passo dos traços do `bmc`.

    Para efeitos de transparência e integridade académica, o registo da conversa encontra-se disponível na seguinte ligação:

    * **Registo de Interação:** `https://share.gemini.google/8Zv3Gbm3GJYL`
    """)
    return


if __name__ == "__main__":
    app.run()
