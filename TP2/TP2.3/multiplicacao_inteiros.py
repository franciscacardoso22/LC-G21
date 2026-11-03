import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo
    import z3

    return mo, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Trabalho Prático 2.3 : Verificação de Sistemas de Transição (SFOTS)
    **Catarina Rodrigues (a111491)**
    **Francisca Cardoso (a112105)**

    ## 1. Introdução e Modelação do Problema
    Este projeto foca-se na modelação matemática e verificação formal de um algoritmo através de um *Safety First-Order Transition System* (SFOTS). O objetivo é provar propriedades cruciais do programa, nomeadamente a sua **Correção**, **Segurança** e **Terminação**, recorrendo ao *solver* Z3 (SMT). O enunciado sugere técnicas de $k$-indução, as quais foram implementadas adotando $k = 2$ nas alíneas b) e c), enquanto na terminação (d)) se recorreu a uma função de ranking (variante $\mu$).

    Para evitar a explosão de complexidade computacional comum em aritmética não linear nos *solvers* SMT, o modelo foi otimizado através da redução das variáveis de dados para vetores de 8 bits ($n=8$) e da substituição de operações pesadas pelas suas equivalentes *bitwise* (`LShR` e `& 1`).

    ## 2. Definição do Modelo e Relação de Transição
    As variáveis do sistema foram mapeadas para `z3.BitVec`e a Relação de Transição (`Trans`) foi estruturada unindo as arestas do *Control Flow Graph* (CFG). Os nodos representam os estados lógicos (`pc`) e as arestas mapeiam as transições entre estados.
    """)
    return


@app.cell
def _(z3):
    n = 8
    assert n % 2 == 0

    x = z3.BitVec('x', n)
    y = z3.BitVec('y', n)
    z = z3.BitVec('z', n)
    a = z3.BitVec('a', n)
    b = z3.BitVec('b', n)

    x_next = z3.BitVec('x_next', n)
    y_next = z3.BitVec('y_next', n)
    z_next = z3.BitVec('z_next', n)
    a_next = z3.BitVec('a_next', n)
    b_next = z3.BitVec('b_next', n)

    pc = z3.BitVec('pc', 3)
    pc_next = z3.BitVec('pc_next', 3)
    Pc_ok = z3.ULE(pc, 5)
    Pc_next_ok = z3.ULE(pc_next, 5)

    Init = (pc == 0)

    T_init_skip = z3.And (
        pc == 0,
        pc_next == 1,
        x_next == a,
        y_next == b,
        z_next == 0,
        a_next == a,
        b_next == b

    )

    T_skip_left = z3.And(
        pc == 1,
        y != 0,
        ## Condição de número par
        (y & 1) == 0,
        pc_next == 2,
        x_next == x,
        y_next == y,
        z_next == z,
        a_next == a,
        b_next == b
    )

    T_left_skip = z3.And(
        pc == 2,
        ## Não há overflow se 2*x >= x
        z3.UGE(2 * x, x),
        pc_next == 1,
        x_next == 2 * x,
        ## Divisão sem sinal para cortar o y a meio
        y_next == z3.LShR(y, 1),
        z_next == z,
        a_next == a,
        b_next == b
    )

    T_left_error = z3.And(
        pc == 2,
        ## Há overflow automático se o resultado for inferior ao operando
        z3.ULT(2 * x, x),
        pc_next == 5,
        x_next == x,
        y_next == y,
        z_next == z,
        a_next == a,
        b_next == b
    )

    T_skip_right = z3.And(
        pc == 1,
        y != 0,
        ## Condição de número ímpar
        (y & 1) == 1,
        pc_next == 3,
        x_next == x,
        y_next == y,
        z_next == z,
        a_next == a,
        b_next == b
    )

    T_right_skip = z3.And(
        pc == 3,
        ## Não há overflow se z + x >= z
        z3.UGE(z + x, z),
        pc_next == 1,
        x_next == x,
        y_next == y - 1,
        z_next == z + x,
        a_next == a,
        b_next == b
    )

    T_right_error = z3.And(
        pc == 3,
        z3.ULT(z + x, z),
        pc_next == 5,
        x_next == x,
        y_next == y,
        z_next == z,
        a_next == a,
        b_next == b
    )

    T_skip_stop = z3.And(
        pc == 1,
        y == 0,
        pc_next == 4,
        x_next == x,
        y_next == y,
        z_next == z,
        a_next == a,
        b_next == b
    )

    T_stop_stop = z3.And(
        pc == 4,
        pc_next == 4,
        x_next == x,
        y_next == y,
        z_next == z,
        a_next == a,
        b_next == b
    )

    T_error_error = z3.And(
        pc == 5,
        pc_next == 5,
        x_next == x,
        y_next == y,
        z_next == z,
        a_next == a,
        b_next == b
    )

    Trans = z3.Or(T_init_skip, T_skip_left, T_left_skip, T_left_error, T_skip_right, T_right_skip, T_right_error, T_skip_stop, T_stop_stop, T_error_error)
    return (
        Init,
        Pc_next_ok,
        Pc_ok,
        Trans,
        a,
        a_next,
        b,
        b_next,
        n,
        pc,
        pc_next,
        x,
        x_next,
        y,
        y_next,
        z,
        z_next,
    )


@app.cell
def _(
    Pc_ok,
    Trans,
    a,
    a_next,
    b,
    b_next,
    n,
    pc,
    pc_next,
    x,
    x_next,
    y,
    y_next,
    z,
    z3,
    z_next,
):
    CUR = {'x': x, 'y': y, 'z': z, 'a': a, 'b': b, 'pc': pc}
    NXT = {'x': x_next, 'y': y_next, 'z': z_next, 'a': a_next, 'b': b_next, 'pc': pc_next}

    def S(i):
        return {
            'x': z3.BitVec(f'x_{i}', n),
            'y': z3.BitVec(f'y_{i}', n),
            'z': z3.BitVec(f'z_{i}', n),
            'a': z3.BitVec(f'a_{i}', n),
            'b': z3.BitVec(f'b_{i}', n),
            'pc': z3.BitVec(f'pc_{i}', 3),
        }

    def at(f, i):
        pairs = []
        for key in CUR:
            pairs.append((CUR[key], S(i)[key]))
            pairs.append((NXT[key], S(i + 1)[key]))
        return z3.substitute(f, *pairs)

    def k_induction(P, k, init, hyp = z3.BoolVal(True)):
        res = {}
        # Caso base: P vale nos primeiros k estados alcançáveis
        for j in range(k):
            s = z3.Solver()
            s.add(at(init, 0), at(hyp, 0))
            for i in range(j + 1):
                s.add(at(Pc_ok, i))
            for i in range(j):
                s.add(at(Trans, i))
            s.add(z3.Not(at(P, j)))
            res[f"base j={j}"] = s.check()

        # Passo indutivo: P em k estados consecutivos implica P no estado k
        s = z3.Solver()
        for i in range(k):
            s.add(at(P, i), at(Trans, i), at(Pc_ok, i), at(hyp, i))
        s.add(at(Pc_ok, k), at(hyp, k), z3.Not(at(P, k)))
        res["passo"] = s.check()
        return res

    return (k_induction,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 3. Alínea b): Correção ($k$-indução)
    O objetivo principal desta fase é provar que a equação matemática da multiplicação original ($x \cdot y + z = a \cdot b$) é autopreservada ao longo da execução.

    Através do motor de $k$-indução com $k=2$, avaliaram-se os casos base e o passo indutivo. Para suprimir falsos contraexemplos decorrentes da perda de contexto do *solver*, aplicou-se um invariante fortalecido, garantindo que a paridade de $y$ é obrigatoriamente par no nodo 2 (`pc == 2 -> (y & 1) == 0`).
    """)
    return


@app.cell
def _(Init, a, b, k_induction, pc, x, y, z, z3):
    ## Alínea b)
    P = z3.Implies(z3.UGT(pc, 0), z3.And(
        x * y + z == a * b,
        z3.Implies(pc == 2, z3.URem(y, 2) == 0)
    ))

    k_val = 2
    print(f"Alínea b), k = {k_val}:", k_induction(P, k_val, Init))
    return (k_val,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 4. Alínea c): Segurança (Invariante Fortalecido e Overflows)
    A prova de segurança garante que o programa nunca atinge o nodo de erro (`pc = 5`). Dado o limite de arquitetura dos vetores ($n = 8$), limitou-se o espaço de *inputs* $a$ e $b$ a $n/2$ bits (`Hyp`).

    Para garantir o rigor formal sob $k$-indução ($k=2$), adotaram-se duas técnicas fundamentais:
    1. **Extensão de Bits (`ZeroExt`):** A igualdade é verificada em largura expandida (sem *wrap-around* de 8 bits), garantindo que a prova reflete o raciocínio matemático sobre inteiros e não apenas sobre a representação finita.
    2. **Garantia Anti-Nulos:** O invariante reflete explicitamente que `pc = 2` e `pc = 3` só são atingidos com $y \neq 0$, devido às guardas das transições de `skip->left` e `skip->right`.
    """)
    return


@app.cell
def _(Init, a, b, k_induction, k_val, n, pc, x, y, z, z3):
    ## Alínea c) - Segurança

    HALF = 2 ** (n // 2)
    Hyp = z3.And(z3.ULT(a, HALF), z3.ULT(b, HALF))
    Init_safe = z3.And(Init, Hyp)

    def wide(v):
        return z3.ZeroExt(n, v)

    def inv(xv, yv, zv, av, bv, pcv):
        eq = wide(xv) * wide(yv) + wide(zv) == wide(av) * wide(bv)
        return z3.And(
            # a igualdade em inteiros vale nos blocos do ciclo
            z3.Implies(z3.And(z3.UGE(pcv, 1), z3.ULE(pcv, 4)), eq),
            #  em skip-> left e skip-> right, y é não nulo
            z3.Implies(pcv == 2, z3.And(yv != 0, (yv & 1) == 0)),
            z3.Implies(pcv == 3, yv != 0),
            pcv != 5
        )

    Inv = inv(x, y, z, a, b, pc)

    print(f"Alínea c), k = {k_val}:", k_induction(Inv, k_val, Init_safe, Hyp))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 5. Alínea d): Terminação (Variante $\mu$ / Passo Único)
    A prova de terminação recorre a uma função de ranking (e não $k$-indução), definindo uma variante matemática $\mu$ que decresce estritamente em cada transição válida dentro do ciclo.

    Uma indução de 1 passo ($k=1$) falharia porque $y$ não decresce na transição estrita de `skip->left`. Para contornar isto de forma independente de hipóteses de *overflow* inicial (`Hyp`), isolou-se uma **Guarda Estrutural** (`Guard`) baseada apenas no `pc` e em $y$. Adotou-se a variante ponderada $\mu = 2y + [pc = 1]$, onde a *flag* assegura o decréscimo em passo único.

    O argumento de terminação completa sustenta-se em duas propriedades:
    1. **Bem-fundamento:** $\mu \ge 0$ é um número natural, tornando impossível a existência de sequências infinitas estritamente decrescentes.
    2. **Totalidade:** O sistema não entra em *deadlock*, pois de cada estado do ciclo existe sempre uma transição de saída válida.
    """)
    return


@app.cell
def _(Pc_next_ok, Pc_ok, Trans, n, pc, pc_next, y, y_next, z3):
    ## Alínea d) - Terminação (variante μ)

    def guard_inv(pcv, yv):
        return z3.And(
            z3.Implies(pcv == 2, z3.And(yv != 0, (yv & 1) == 0)),
            z3.Implies(pcv == 3, yv != 0),
        )

    Guard = guard_inv(pc, y)
    Guard_next = guard_inv(pc_next, y_next)

    s_guard = z3.Solver()
    s_guard.add(z3.And(Guard, Trans, Pc_ok, Pc_next_ok, z3.Not(Guard_next)))
    print("Alínea d) - Guard preservado:", s_guard.check())

    def mu(yv, pcv):
        yE = z3.ZeroExt(1, yv)
        flag = z3.If(pcv == 1, z3.BitVecVal(1, n + 1), z3.BitVecVal(0, n + 1))
        return yE * 2 + flag

    In_cycle = z3.And(z3.UGE(pc,1), z3.ULE(pc,3))
    In_cycle_nx = z3.And(z3.UGE(pc_next, 1), z3.ULE(pc_next,3))

    s_term = z3.Solver()
    s_term.add(z3.And(
        Guard,
        Trans,
        Pc_ok,
        Pc_next_ok,
        In_cycle,
        In_cycle_nx,
        # tentamos forçar a variante a Não decrescer
        z3.Not(z3.ULT(mu(y_next, pc_next), mu(y,pc)))
    ))
    print("Alínea d) - μ decresce:", s_term.check())
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 6. Conclusão
    A construção deste SFOTS validou com sucesso a correção, segurança e terminação do algoritmo. O desenvolvimento de um motor de $k$-indução genérico ($k=2$) nas alíneas 1.1 e 1.2, em conjugação com a função de ranking na alínea 1.3, permitiu obter verificações SMT rigorosas.

    Deve notar-se que estas conclusões aplicam-se estritamente à instância com $n = 8$ testada computacionalmente, constituindo uma verificação exaustiva para este espaço de estados e não uma demonstração matemática genérica para qualquer tamanho de vetor.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 7. Declaração de LLM
    Na elaboração deste projeto utilizei o assistente de IA Gemini (modelo 3.1 Pro) com os seguintes objetivos:
    1. Discussão teórica sobre a eficiência de *solvers* SMT perante aritmética não-linear, validando a decisão de otimizar a escala do modelo para vetores de 8 bits e utilizar operações *bitwise*.
    2. Debate conceptual sobre falhas de contexto na $k$-indução, suportando a necessidade matemática de fortalecimento dos invariantes lógicos para eliminar falsos contraexemplos (como a paridade da variável $y$).
    3. Validação teórica das abstrações adotadas na prova de segurança (extensão temporária de bits com `ZeroExt` para bloquear falsos *overflows*) e na prova de terminação (construção da variante ponderada $\mu$).

    Para efeitos de avaliação, o diálogo teórico correspondente encontra-se disponível no seguinte link: [https://share.gemini.google/dvJl1Ju2PJTt]
    """)
    return


if __name__ == "__main__":
    app.run()
