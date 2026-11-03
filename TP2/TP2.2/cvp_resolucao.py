import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Exercício 2 - Otimização Não Linear Cónica: Closest Vector Problem (CVP)
    **Modelação SOCP, Branch-and-Bound e Análise Experimental**

    ---

    ## 1. Contexto Teórico e Relevância Criptográfica

    Com a computação quântica e o algoritmo de Shor, a criptografia de chave pública tradicional (como RSA ou Curvas Elípticas) deixa de ser segura porque a fatorização e o logaritmo discreto passam a poder ser resolvidos em tempo polinomial.

    A **criptografia baseada em reticulados (*lattices*)** é a principal alternativa para a era pós-quântica, servindo de base aos novos algoritmos padronizados pelo NIST (como o Kyber/ML-KEM e o Dilithium/ML-DSA). A segurança destes sistemas apoia-se no facto de não se conhecerem algoritmos eficientes (nem clássicos nem quânticos) para resolver problemas geométricos em reticulados de dimensão elevada.

    ### Reticulados Euclidianos ($\mathcal{L}_G$)
    Dado um conjunto de $k$ vetores linearmente independentes $g_1, \dots, g_k \in \mathbb{R}^m$, que formam as linhas da matriz base $G \in \mathbb{R}^{k \times m}$, o reticulado $\mathcal{L}_G$ é o conjunto de todas as combinações lineares inteiras desses vetores:
    $$\mathcal{L}_G = \left\{ x \in \mathbb{R}^m \;\middle|\; x = \sum_{i=1}^k z_i g_i = G^\top z, \quad z \in \mathbb{Z}^k \right\}$$

    ### O Problema do Vetor Mais Próximo (CVP Delimitado)
    O **Closest Vector Problem (CVP)** consiste em encontrar o ponto $x \in \mathcal{L}_G$ mais próximo de um vetor alvo arbitrário $t \in \mathbb{R}^m$ segundo a distância euclidiana:
    $$\min_{z \in \mathbb{Z}^k} \| G^\top z - t \|_2$$

    Neste trabalho tratamos a variante com limites nos coeficientes inteiros (*Bounded CVP*), onde $0 \le z_i \le \ell$ com $\ell \in \{1, 5\}$. Esta restrição reflete problemas como o *Learning With Errors* (LWE), muito comuns na construção prática destes esquemas criptográficos.

    ---

    ## 2. Estrutura do Trabalho e Metodologia

    O CVP junta otimização convexa contínua com procura combinatória discreta. A abordagem foi dividida em quatro partes:

    1. **Modelação Cónica (SOCP):** A função objetivo $\|G^\top z - t\|_2$ é a minimização de uma norma euclidiana. Em vez de aproximações lineares, o problema contínuo é formulado como Programação Cónica de Segunda Ordem (SOCP), garantindo convergência ótima em tempo polinomial a cada relaxação.
    2. **Branch-and-Bound com Clarabel:** O Clarabel é um solver cónico rápido e de código aberto, mas apenas resolve variáveis contínuas. Por essa razão, implementámos um algoritmo de *Branch-and-Bound* completo em Python, usando uma fila de prioridade (*Best-First Search*) e ramificação pela variável com maior parte fracionária.
    3. **Parametrização do Problema (`cp.Parameter`):** Para evitar o custo computacional de reconstruir a árvore sintática do problema no CVXPY em cada nó, o modelo cónico é compilado apenas uma vez e os limites $[lb, ub]$ são atualizados parametricamente sem recompilação.
    4. **Comparação com o MOSEK:** Usamos o solver comercial MOSEK (com suporte nativo a MISOCP) como termo de comparação direta. Isto permite validar matematicamente se o nosso algoritmo encontra as mesmas distâncias ótimas e medir a diferença de eficiência face a uma ferramenta industrial em C++.

    ---

    ## Trabalho realizado por:
    * Catarina Rodrigues (A111491)
    * Francisca Cardoso (A112105)

    Lógica Computacional - Licenciatura em Ciências da Computação
    """)
    return


@app.cell
def _():
    import marimo as mo
    import time
    import numpy as np
    import heapq
    import cvxpy as cp
    import pandas as pd
    import matplotlib.pyplot as plt
    import itertools

    return cp, heapq, itertools, mo, np, pd, plt, time


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 3. Geração de Instâncias e Verificação Linear

    A geração das instâncias sintéticas obedece às propriedades algébricas estipuladas no enunciado:
    * **Base Probabilística:** As componentes da matriz $G \in \mathbb{R}^{k \times m}$ representam probabilidades geradas uniformemente em $[0, 1]$.
    * **Condição de Base:** É mandatório aferir a independência linear das linhas através da característica da matriz: $\text{posto}(G) = k$.
    * **Alvo ($t$) com Mínimo Contínuo Controlado:** O vetor alvo é gerado através de $t = G^\top u$, onde $u \sim \mathcal{U}(0, \ell)^k$. Esta construção garante matematicamente que o valor ótimo da relaxação contínua no nó raiz é exatamente nulo ($\text{dist} = 0.0$), isolando a dificuldade do problema estritamente na integralidade dos coeficientes $z \in \mathbb{Z}^k$.
    """)
    return


@app.cell
def _(np):
    def gerar_instancia(k: int, m: int, l: int, seed: int = None):
        """Gera uma instãncia do problema CVP delimitado.

        Parâmetros:
            k: Número de vetores da base (dimensão do reticulado)
            m: Dimensão do espaço ambiente (m ~2k)
            l: Limite superior dos coeficientes inteiros (l in {1, 5})
            seed: Semente para garantir resultados reproduzíveis

        Retorna:
            G: Matriz (k, m) onde cada linha é um vetor g_i
            t: Vetor alvo (target) em R^m
        """
        rng = np.random.default_rng(seed)

        # Gerar k vetores de dimensão m com probabilidades em [0,1]
        G = rng.uniform(low=0.0, high=1.0, size=(k, m))

        # Verificar se formam uma base (posto da matriz tem de ser exatamente k)
        posto = np.linalg.matrix_rank(G)
        if posto != k:
            raise ValueError(
                f"Os vetores não formam uma base: posto={posto} (esperado {k})"
            )
        # Gerar vetor u uniforme em [0, l]^k e calcular o alvo t = G^T @ u
        u = rng.uniform(low=0.0, high=float(l), size=k)
        t = G.T @ u 

        return G, t

    return (gerar_instancia,)


@app.cell
def _(gerar_instancia, np):
    # Teste da instância com as primeiras dimensões do enunciado (k=30, m=60, l=1)
    G, t = gerar_instancia(k=30, m=60, l=1, seed=42)

    print(f"Shape de G: {G.shape} (esperado: (30, 60))")
    print(f"Posto de G: {np.linalg.matrix_rank(G)} (esperado: 30)")
    print(f"Shape de t: {t.shape} (esperado: (60,))")
    return G, t


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 4. Relaxação Contínua via Programação Cónica (SOCP)

    Para calcular uma cota inferior (*Lower Bound*) em qualquer partição do espaço de procura $[lb, ub]$, removemos a restrição de integralidade $z \in \mathbb{Z}^k$ e resolvemos o problema cónico contínuo:

    $$
    \begin{array}{ll}
    \min_{z \in \mathbb{R}^k} & \| G^\top z - t \|_2 \\
    \text{sujeito a} & lb_i \le z_i \le ub_i, \quad \forall i \in \{1, \dots, k\}
    \end{array}
    $$

    Como a função objetivo e as restrições de caixa são convexas, qualquer mínimo local obtido pelo método de pontos interiores é um mínimo global.

    Se a solução ótima contínua $z^*$ for inteira, o subproblema fica resolvido e não requer ramificação. Caso contrário, a distância contínua $\|G^\top z^* - t\|_2$ constitui uma **cota inferior válida** para qualquer vetor inteiro no interior desse nó.
    """)
    return


@app.cell
def _(cp, np):
    def resolver_relaxacao_cvp(
        G: np.ndarray,
        t: np.ndarray,
        lb: np.ndarray,
        ub: np.ndarray,
        solver=cp.CLARABEL,
    ):
        """Resolve a relaxação contínua do CVP via programação cónica (SOCP).
        Minimiza ||G^T @ z - t||_2 sujeito a lb <= z <= ub (com z real).
        """
        k = G.shape[0]

        # Variável contínua de dimensão k 
        z = cp.Variable(k)

        # Distância euclidiana: ||G^T @ z - t||_2
        distancia = cp.norm(G.T @ z - t, 2)
        objetivo = cp.Minimize(distancia)

        # Restrições de caixa para cada componente de z
        restricoes = [z >= lb, z <= ub]

        # Construção e resolução do problema
        problema = cp.Problem(objetivo, restricoes)

        try:
            problema.solve(solver=solver, verbose=False)
        except Exception as e:
            return None, None, f"error: {e}"

        # Se for problema for inviável ou não convergir
        if problema.status not in [cp.OPTIMAL, cp.OPTIMAL_INACCURATE]:
            return None, None, problema.status 

        return problema.value, z.value, problema.status 

    return (resolver_relaxacao_cvp,)


@app.cell
def _(G, np, resolver_relaxacao_cvp, t):
    # Bloco de teste
    k_teste = G.shape[0]
    l_teste = 1

    lb_inicial = np.zeros(k_teste)
    ub_inicial = np.full(k_teste, float(l_teste))

    # Resolver com Clarabel
    dist_otima, z_relaxado, status = resolver_relaxacao_cvp(
        G, t, lb_inicial, ub_inicial
    )

    if dist_otima is not None:
        print(f"Status do Clarabel: {status}")
        print(f"Distância contínua ótima (Lower Bound): {dist_otima: .4f}")
        print(
            f"Primeiros 5 valores de z devolvidos:\n {z_relaxado[:5]}"
        )
    else:
        print(f"Falha na resolução com Clarabel. Status: {status}")
    return (l_teste,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 5. Algoritmo de Branch-and-Bound (Procura Exata Condicionada)

    O motor de procura global implementa um algoritmo de *Branch-and-Bound* orientado a minimização, assente nos seguintes princípios algorítmicos:

    1. **Estratégia de Seleção do Nó (Best-First Search):** Utiliza-se uma fila de prioridade (*Min-Heap*) onde o nó com a menor cota inferior contínua é sempre o próximo a ser expandido, promovendo a subida célere do *Lower Bound* global.
    2. **Estratégia de Ramificação (Variável Mais Fracionária):** Dado um vetor ótimo relaxado $z^*$, seleciona-se a variável cujo valor está mais afastado de qualquer inteiro:
       $$j = \arg\max_{i} \left| z_i^* - \text{round}(z_i^*) \right|$$
       O nó é bifurcado gerando dois ramos disjuntos:
       * **Ramo Esquerdo:** $z_j \le \lfloor z_j^* \rfloor$
       * **Ramo Direito:** $z_j \ge \lceil z_j^* \rceil$
    3. **Mecanismos de Poda:**
       * **Poda por Cota (*Bound Pruning*):** Se $LB_{\text{nó}} \ge UB_{\text{global}} - \epsilon$, o ramo é descartado, pois nenhuma solução contida no subespaço pode superar a melhor solução inteira já conhecida.
       * **Poda por Inviabilidade:** Se o subproblema cónico for numericamente inviável.
       * **Poda por Integralidade:** Se a solução contínua for inteira ($\forall i, |z_i^* - \text{round}(z_i^*)| \le 10^{-5}$), atualiza-se o incumbente ($UB_{\text{global}}$) e encerra-se o ramo.
    """)
    return


@app.cell
def _(itertools, np):
    def eh_inteiro(z: np.ndarray, tol: float = 1e-5) -> bool:
        """Verifica se todas as componentes do vetor estão dentro da tolerância de um inteiro."""
        return bool(np.all(np.abs(z - np.round(z)) < tol))

    def escolher_variavel_ramificacao(
        z: np.ndarray, tol: float = 1e-5
    ) -> int | None:
        """Seleciona o índice da variável mais fracionária (mais próxima de 0.5)."""
        dist_inteiro = np.abs(z - np.round(z))
        dist_inteiro[dist_inteiro < tol] = -1.0

        if np.all(dist_inteiro < 0):
            return None 

        return int(np.argmax(dist_inteiro))

    def resolver_cvp_forca_bruta(G: np.ndarray, t: np.ndarray, l: int) -> tuple:
      """Resolve o CVP por enumeração exaustiva do hipercubo discreto {0, ..., l}^k.

      Utilizado exclusivamente para validação formal de ground truth em dimensões
      baixas.
      """
      k = G.shape[0]
      melhor_dist = float("inf")
      melhor_z = None

      for comb in itertools.product(range(l + 1), repeat=k):
        z_cand = np.array(comb, dtype=int)
        dist = float(np.linalg.norm(G.T @ z_cand - t, 2))
        if dist < melhor_dist:
          melhor_dist = dist
          melhor_z = z_cand

      return melhor_dist, melhor_z

    def calcular_distancia_exata(
        G: np.ndarray, t: np.ndarray, z_int: np.ndarray
    ) -> float:
        """Calcula ||G^T @ z - t||_2 exata para um vetor z inteiro."""
        return float(np.linalg.norm(G.T @ z_int - t, 2))

    return (
        calcular_distancia_exata,
        eh_inteiro,
        escolher_variavel_ramificacao,
        resolver_cvp_forca_bruta,
    )


@app.cell
def _(
    calcular_distancia_exata,
    cp,
    eh_inteiro,
    escolher_variavel_ramificacao,
    heapq,
    np,
    time,
):
    def cvp_branch_and_bound(
        G: np.ndarray,
        t: np.ndarray,
        l: int,
        max_iter: int = 3000,
        timeout_s: float = 60.0,
        tol: float = 1e-5,
    ) -> dict:
        """Resolve o problema CVP delimitado via Branch-and-Bound (Best-First)."""
        k = G.shape[0]
        tempo_inicio = time.perf_counter()

        # Modelo SOCP parametrizado (evita recompilar o problema a cada nó)
        z_var = cp.Variable(k)
        param_lb = cp.Parameter(k)
        param_ub = cp.Parameter(k)

        objetivo = cp.Minimize(cp.norm(G.T @ z_var - t, 2))
        restricoes = [z_var >= param_lb, z_var <= param_ub]
        problema_socp = cp.Problem(objetivo, restricoes)

        def resolver_no(lb_arr: np.ndarray, ub_arr: np.ndarray):
            param_lb.value = lb_arr
            param_ub.value = ub_arr
            try:
                problema_socp.solve(solver=cp.CLARABEL, verbose=False)
            except Exception:
                return None, None, "error"

            if problema_socp.status not in [cp.OPTIMAL, cp.OPTIMAL_INACCURATE]:
                return None, None, problema_socp.status

            return problema_socp.value, z_var.value, problema_socp.status

        # Resoluçao do Nó Raiz [0, l]
        lb_raiz = np.zeros(k, dtype=float)
        ub_raiz = np.full(k, float(l), dtype=float)

        dist_raiz, z_raiz, status_raiz = resolver_no(lb_raiz, ub_raiz)
        if dist_raiz is None or z_raiz is None:
            raise RuntimeError(f"Falha na resolução da raiz com Clarabel: status={status_raiz}")

        # Incumbente inicial
        best_z = np.clip(np.round(z_raiz), 0, l).astype(int)
        best_ub = calcular_distancia_exata(G, t, best_z)

        # Se a raiz já for inteira, encerra de imediato
        if eh_inteiro(z_raiz, tol):
            return {
                "z_otimo": best_z,
                "distancia_otima": best_ub,
                "distancia_raiz": dist_raiz,
                "lower_bound_global": dist_raiz,
                "gap_absoluto": 0.0,
                "gap_relativo": 0.0,
                "nos_explorados": 1,
                "podas_cota": 0,
                "podas_inviabilidade": 0,
                "podas_integralidade": 1,
                "terminou_provado": True,
                "motivo_paragem": "raiz_inteira",
                "tempo_s": time.perf_counter() - tempo_inicio,
            }

        # Fila de prioridade (Min-Heap): menor lower bound sai primeiro
        heap = []
        contador_ordem = 0
        heapq.heappush(heap, (dist_raiz, contador_ordem, lb_raiz, ub_raiz, z_raiz))

        nos_explorados = 0
        podas_cota = 0
        podas_inviabilidade = 0
        podas_integralidade = 0
        motivo_paragem = "fila_vazia"

        # Ciclo de exploração
        while heap:
            if nos_explorados >= max_iter:
                motivo_paragem = "max_iter_atingido"
                break

            if (time.perf_counter() - tempo_inicio) >= timeout_s:
                motivo_paragem = "timeout"
                break

            lb_atual, _, lb_vec, ub_vec, z_val = heapq.heappop(heap)
            nos_explorados += 1

            # Poda por cota
            if lb_atual >= best_ub - tol:
                podas_cota += 1
                continue

            var_idx = escolher_variavel_ramificacao(z_val, tol)
            if var_idx is None:
                continue

            val_frac = z_val[var_idx]

            # Ramo esquerdo: z_i <= floor(val_frac)
            lb_esq, ub_esq = lb_vec.copy(), ub_vec.copy()
            ub_esq[var_idx] = np.floor(val_frac)

            # Ramo direito: z_i >= ceil(val_frac)
            lb_dir, ub_dir = lb_vec.copy(), ub_vec.copy()
            lb_dir[var_idx] = np.ceil(val_frac)

            for lb_filho, ub_filho in [(lb_esq, ub_esq), (lb_dir, ub_dir)]:
                # Poda prévia de limites contraditórios
                if lb_filho[var_idx] > ub_filho[var_idx]:
                    podas_inviabilidade += 1
                    continue 

                dist_filho, z_filho, _ = resolver_no(lb_filho, ub_filho)

                # Poda por inviabilidade numérica
                if dist_filho is None or z_filho is None:
                    podas_inviabilidade += 1
                    continue 

                # Poda por cota superior
                if dist_filho >= best_ub - tol:
                    podas_cota += 1
                    continue

                # Avaliação de integralidade
                if eh_inteiro(z_filho, tol):
                    podas_integralidade += 1
                    z_cand = np.clip(np.round(z_filho), 0, l).astype(int)
                    dist_cand = calcular_distancia_exata(G, t, z_cand)

                    if dist_cand < best_ub:
                        best_ub = dist_cand
                        best_z = z_cand
        
                else:
                    z_heur = np.clip(np.round(z_filho), lb_filho, ub_filho).astype(int)
                    dist_heur = calcular_distancia_exata(G, t, z_heur)
                    if dist_heur < best_ub:
                        best_ub = dist_heur
                        best_z = z_heur

                    contador_ordem += 1
                    heapq.heappush(
                        heap,
                        (dist_filho, contador_ordem, lb_filho, ub_filho, z_filho),
                      )

        # Cálculo rigoroso de Lower Bound Global e Gaps
        if len(heap) == 0 and motivo_paragem == "fila_vazia":
            lower_bound_global = best_ub
            gap_abs = 0.0
            gap_rel = 0.0
            terminou_provado = True
        else:
            lower_bound_global = min(best_ub, heap[0][0]) if heap else best_ub
            gap_abs = max(0.0, best_ub - lower_bound_global)
            gap_rel = gap_abs / max(1.0, best_ub)
            terminou_provado = False

        return {
            "z_otimo": best_z,
            "distancia_otima": best_ub,
            "distancia_raiz": dist_raiz,
            "lower_bound_global": lower_bound_global,
            "gap_absoluto": gap_abs,
            "gap_relativo": gap_rel,
            "nos_explorados": nos_explorados,
            "nos_pendentes": len(heap),
            "podas_cota": podas_cota,
            "podas_inviabilidade": podas_inviabilidade,
            "podas_integralidade": podas_integralidade,
            "terminou_provado": terminou_provado,
            "motivo_paragem": motivo_paragem,
            "tempo_s": time.perf_counter() - tempo_inicio,
        }

    return (cvp_branch_and_bound,)


@app.cell
def _(G, cvp_branch_and_bound, l_teste, np, t):
    resultado = cvp_branch_and_bound(G, t, l=l_teste, max_iter=2000, timeout_s=30.0)

    print("RELATÓRIO DO SOLVER CVP (BRANCH-AND-BOUND)\n")
    print(f"Estado de Terminação   : {resultado['motivo_paragem']}")
    print(f"Otimalidade Provada    : {resultado['terminou_provado']}")
    print(f"Tempo de Execução      : {resultado['tempo_s']:.3f} s")
    print("-" * 65)
    print(f"Melhor Distância (UB)  : {resultado['distancia_otima']:.6f}")
    print(f"Cota Inferior Global   : {resultado['lower_bound_global']:.6f}")
    print(f"Lower Bound Raiz       : {resultado['distancia_raiz']:.6f}")
    print(
        f"Gap Absoluto / Relativo: {resultado['gap_absoluto']:.6f} /"
        f" {resultado['gap_relativo'] * 100:.2f}%"
    )
    print("-" * 65)
    print(f"Nós Explorados         : {resultado['nos_explorados']}")
    print(f"Nós Pendentes na Fila  : {resultado['nos_pendentes']}")
    print(f"Podas por Cota (Bound) : {resultado['podas_cota']}")
    print(f"Podas por Inviabilidade: {resultado['podas_inviabilidade']}")
    print(f"Podas por Integralidade: {resultado['podas_integralidade']}")
    print("-" * 65)
    print(
        f"Primeiros 10 coeficientes de z:\n"
        f" {resultado['z_otimo'][:10].tolist()}"
    )
    print(
        f"Validação de limites   : {np.all(resultado['z_otimo'] >= 0)} e"
        f" {np.all(resultado['z_otimo'] <= l_teste)}"
    )
    return


@app.cell
def _(cvp_branch_and_bound, gerar_instancia, np, resolver_cvp_forca_bruta):
    # Validação Formal de Ground Truth via Enumeração Exaustiva (k=10, l=1)
    G_val, t_val = gerar_instancia(10, 20, 1, seed=42)
    dist_fb, z_fb = resolver_cvp_forca_bruta(G_val, t_val, l=1)
    res_bnb_val = cvp_branch_and_bound(G_val, t_val, l=1)

    print(f"Distância Força Bruta : {dist_fb:.4f}")
    print(f"Distância Branch&Bound: {res_bnb_val['distancia_otima']:.4f}")
    print(
        f"Soluções Idênticas    :"
        f" {np.isclose(dist_fb, res_bnb_val['distancia_otima'])}"
    )
    print(f"Vetores z Idênticos   : {np.array_equal(z_fb, res_bnb_val['z_otimo'])}")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 6. Estudo Experimental de Escalabilidade

    Com o intuito de analisar o comportamento assintótico e o limite de intratabilidade combinatória, executa-se uma bateria sistemática sobre 10 instâncias com seed fixa (`seed=42`):
    * **Dimensões do reticulado:** $k \in \{10, 20, 30, 40, 50\}$ com espaço ambiente $m = 2k$.
    * **Limites de amplitude:** $\ell = 1$ (caso binário, $2^k$ combinações) e $\ell = 5$ (caso geral, $6^k$ combinações).
    * **Parâmetros de contenção:** Limite de 2500 nós explorados e *timeout* de 45 segundos por instância para evitar bloqueio computacional.
    """)
    return


@app.cell
def _(cvp_branch_and_bound, gerar_instancia, pd):
    valores_k = [10, 20, 30, 40, 50]
    valores_l = [1, 5]

    registos_benchmark = []

    print('A iniciar testes de escalabilidade (CVP)...\n')

    for k_val in valores_k:
        m_val = 2 * k_val
        for l_val in valores_l:
          print(f'-> A computar k={k_val}, m={m_val}, l={l_val}...')

          G_bm, t_bm = gerar_instancia(k_val, m_val, l_val, seed=42)
          res_bm = cvp_branch_and_bound(
              G_bm, t_bm, l=l_val, max_iter=2500, timeout_s=45.0
          )

          registos_benchmark.append({
              'k': k_val,
              'm': m_val,
              'l': l_val,
              'Tempo (s)': round(res_bm['tempo_s'], 3),
              'Nós Explorados': res_bm['nos_explorados'],
              'Nós Pendentes': res_bm['nos_pendentes'],
              'Distância Ótima (UB)': round(res_bm['distancia_otima'], 4),
              'Lower Bound Global': round(res_bm['lower_bound_global'], 4),
              'Gap Relativo (%)': round(res_bm['gap_relativo'] * 100, 2),
              'Provado': res_bm['terminou_provado'],
              'Paragem': res_bm['motivo_paragem'],
          })

    df_benchmarks = pd.DataFrame(registos_benchmark)
    print('\nTodos os testes foram concluídos.')
    df_benchmarks
    return (df_benchmarks,)


@app.cell
def _(df_benchmarks, plt):
    fig, axes = plt.subplots(1, 2, figsize=(14, 5))

    # Separar os dados por limite l
    df_l1 = df_benchmarks[df_benchmarks["l"] == 1]
    df_l5 = df_benchmarks[df_benchmarks["l"] == 5]

    # 1. Gráfico de Tempo de Execução vs Dimensão k
    axes[0].plot(
        df_l1["k"],
        df_l1["Tempo (s)"],
        marker="o",
        linewidth=2,
        color="#1f77b4",
        label=r"$\ell = 1$ (Binário)",
    )
    axes[0].plot(
        df_l5["k"],
        df_l5["Tempo (s)"],
        marker="s",
        linewidth=2,
        color="#d62728",
        label=r"$\ell = 5$",
    )
    axes[0].set_title(
        "Tempo de Execução vs Dimensão (k)", fontsize=12, fontweight="bold"
    )
    axes[0].set_xlabel("Dimensão do Reticulado (k)", fontsize=10)
    axes[0].set_ylabel("Tempo Total (s)", fontsize=10)
    axes[0].set_xticks([10, 20, 30, 40, 50])
    axes[0].grid(True, linestyle="--", alpha=0.6)
    axes[0].legend()

    # 2. Gráfico de Nós Explorados vs Dimensão k
    axes[1].plot(
        df_l1["k"],
        df_l1["Nós Explorados"],
        marker="o",
        linewidth=2,
        color="#1f77b4",
        label=r"$\ell = 1$ (Binário)",
    )
    axes[1].plot(
        df_l5["k"],
        df_l5["Nós Explorados"],
        marker="s",
        linewidth=2,
        color="#d62728",
        label=r"$\ell = 5$",
    )

    # Linha de corte que indica formalmente o teto de iterações
    axes[1].axhline(
        y=2500,
        color="gray",
        linestyle=":",
        linewidth=1.5,
        label="Teto max_iter (2500)",
    )

    axes[1].set_title(
        "Esforço Combinatório (Nós Explorados)", fontsize=12, fontweight="bold"
    )
    axes[1].set_xlabel("Dimensão do Reticulado (k)", fontsize=10)
    axes[1].set_ylabel("Nós Avaliados", fontsize=10)
    axes[1].set_xticks([10, 20, 30, 40, 50])
    axes[1].grid(True, linestyle="--", alpha=0.6)
    axes[1].legend()

    plt.tight_layout()
    fig
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 6.1. Discussão Experimental e Comportamento Assintótico

    A análise dos ensaios de escalabilidade evidencia os seguintes padrões operacionais:

    1. **Impacto da Amplitude dos Coeficientes ($\ell=1$ vs $\ell=5$):**
       * Em dimensões reduzidas ($k \le 20$), o algoritmo prova a otimalidade global com gap nulo. Em $k=20$, a transição de $\ell=1$ (177 nós) para $\ell=5$ (588 nós) triplica o esforço combinatório. Isto resulta da dilatação do espaço discreto, que cresce de $2^{20} \approx 10^6$ para $6^{20} \approx 3{,}65 \times 10^{15}$ pontos inteiros.

    2. **Comportamento da Procura em $k \ge 30$:**
       * Para $k \ge 30$, a árvore esgota o teto de 2500 nós. Como a relaxação na raiz tem cota inferior nula ($LB_{\text{raiz}} = 0.0$), a estratégia *Best-First* explora exaustivamente nós superficiais com cotas muito baixas antes de conseguir elevar o $LB$ global.
       * Não obstante a ausência de prova formal da cota inferior no limite de nós, a heurística primal de arredondamento em cada nó permitiu alcançar o melhor incumbente conhecido nas instâncias médias, coincidindo com a distância do MOSEK até $k=40$ ($\ell=1$).

    3. **Custo Computacional e Variância entre Instâncias:**
       * O tempo de execução por bloco de 2500 nós aumenta progressivamente de $\approx 14\text{ s}$ ($k=30$) para $\approx 34\text{ s}$ ($k=50$), refletindo a resolução de sistemas lineares de dimensão $k \times 2k$ pelo método de pontos interiores.
       * Observa-se ainda variância temporal nas instâncias individuais; por se avaliar uma única semente por configuração (`seed=42`), uma caracterização assintótica estrita exigiria ensaios Monte Carlo com múltiplas sementes para mitigar flutuações amostrais.

    4. **Instabilidade Numérica em Escala:**
       * Para $k \ge 40$, o Clarabel emite pontualmente o aviso `OPTIMAL_INACCURATE`. No código, estas soluções são admitidas para não interromper a exploração, embora possam induzir pequenas imprecisões no cálculo das cotas em subárvores profundas.
    """)
    return


@app.cell
def _(cp, np, time):
    def resolver_cvp_mosek(G: np.ndarray, t: np.ndarray, l: int, timeout_s: float = 45.0) -> dict:
        """Resolve o CVP diretamente como um MISOCP usando o solver comercial MOSEK."""
        k = G.shape[0]
        tempo_inicio = time.perf_counter()

        # Variável inteira de dimensão k
        z = cp.Variable(k, integer=True)

        # Função objetivo e restrições de caixa
        objetivo = cp.Minimize(cp.norm(G.T @ z - t, 2))
        restricoes = [z >= 0, z <= l]
        problema = cp.Problem(objetivo, restricoes)

        try:
            # Parâmetros de timeout para o MOSEK
            problema.solve(
                solver=cp.MOSEK,
                verbose=False,
                mosek_params={"MSK_DPAR_OPTIMIZER_MAX_TIME": timeout_s}
            )
            tempo_total = time.perf_counter() - tempo_inicio

            if problema.status in [cp.OPTIMAL, cp.OPTIMAL_INACCURATE]:
                return {
                    "sucesso": True,
                    "status": problema.status,
                    "distancia": float(problema.value),
                    "z_sol": np.round(z.value).astype(int),
                    "tempo_s": round(tempo_total, 3),
                }
            else:
                return {
                    "sucesso": False,
                    "status": problema.status,
                    "distancia": None,
                    "z_sol": None,
                    "tempo_s": round(tempo_total, 3),
                }
        except Exception as e:
            return {
                "sucesso": False,
                "status": f"erro: {e}",
                "distancia": None,
                "z_sol": None,
                "tempo_s": round(time.perf_counter() - tempo_inicio, 3),
            }

    return (resolver_cvp_mosek,)


@app.cell
def _(cvp_branch_and_bound, gerar_instancia, np, pd, resolver_cvp_mosek):
    comparacoes = []
    instancias_teste = [(10, 1),(10, 5),(20, 1),(20, 5),(30, 1),(30, 5),(40, 1),(40, 5),(50, 1),(50, 5),]
    print("A executar confronto: Clarabel (B&B) vs MOSEK (Nativo)...\n")

    for k_c, l_c in instancias_teste:
        m_c = 2 * k_c
        print(f"-> A testar k={k_c}, l={l_c}...")
        G_c, t_c = gerar_instancia(k_c, m_c, l_c, seed=42)

        # 1. Branch-and-Bound com Clarabel
        res_bnb = cvp_branch_and_bound(G_c, t_c, l=l_c, max_iter=2500, timeout_s=45.0)

        # 2. Resolução direta com MOSEK
        res_msk = resolver_cvp_mosek(G_c, t_c, l=l_c, timeout_s=45.0)

        # Comparação estruturada
        status_msk = res_msk["status"] if res_msk["sucesso"] else "Falha/Timeout"

        mesma_dist = False
        mesmo_z = False
        if res_msk["sucesso"] and res_bnb["distancia_otima"] is not None:
            mesma_dist = np.isclose(
                res_bnb["distancia_otima"], res_msk["distancia"], atol=1e-4
            )
            if res_msk["z_sol"] is not None:
                mesmo_z = np.array_equal(res_bnb["z_otimo"], res_msk["z_sol"])

        comparacoes.append({
            "k": k_c,
            "l": l_c,
            "B&B (s)": round(res_bnb["tempo_s"], 2),
            "MSK (s)": res_msk["tempo_s"] if res_msk["sucesso"] else "N/A",
            "Status MSK": status_msk,
            "Dist B&B": round(res_bnb["distancia_otima"], 4),
            "Dist MSK": round(res_msk["distancia"], 4) if res_msk["sucesso"] else "Erro",       
            "Dist Igual": mesma_dist if res_bnb["terminou_provado"] else "Incumbente",
            "z Igual": mesmo_z if res_bnb["terminou_provado"] else "N/A",
            })

    df_comparacao = pd.DataFrame(comparacoes)
    print("\nTABELA DE CONFRONTO: CLARABEL (B&B) vs MOSEK\n")
    print(df_comparacao.to_string(index=False))
    df_comparacao
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 7. Validação Cruzada: Branch-and-Bound (Clarabel) vs. MOSEK

    O confronto entre a implementação desenvolvida e o solver industrial MOSEK permite retirar conclusões objetivas sobre o desempenho prático de ambos:

    1. **Qualidade das Soluções e Otimalidade:**
       * **Dimensões Pequenas ($k \le 20$):** O Branch-and-Bound provou a otimalidade global (gap $0.00\%$), obtendo distâncias ótimas idênticas às do MOSEK e confirmadas por força bruta ($k=10$). A igualdade dos vetores $z$ inteiros é também verificada nestas instâncias.
       * **Dimensões Médias ($k \ge 30$):** O algoritmo atinge o teto de 2500 nós sem fechar o $LB$ global. Contudo, a heurística primal permitiu que o incumbente alcançasse exatamente a mesma distância mínima que o MOSEK nas instâncias resolvidas por este ($3{,}5198$ para $\ell=1$ e $3{,}2800$ para $\ell=5$ em $k=30$; e $3{,}6543$ em $k=40, \ell=1$).

    2. **Comparação de Desempenho e Motores de Resolução:**
       * O MOSEK revelou-se mais célere na generalidade das instâncias intermédias (e.g., $0{,}181\text{ s}$ vs $0{,}740\text{ s}$ em $k=20, \ell=1$). Em $k=30$ e $k=40$ ($\ell=1$), fechou a árvore em $6\text{ a }9$ segundos, o que se deve provavelmente a rotinas internas de *presolve*, heurísticas de procura e cortes cónicos nativos.
       * Para $k=40$ ($\ell=5$) e $k=50$, o MOSEK atingiu o *timeout* de 45 segundos (`optimal_inaccurate`), ilustrando a dificuldade intrínseca de abordar o CVP puramente como um MISOCP genérico à medida que o hipercubo se expande.

    3. **Limitações do Modelo e Trabalho Futuro:**
       * **Estratégia de Procura:** O B&B assente em *Best-First* puro com cota nula na raiz ($LB=0.0$) privilegia a expansão em largura no topo da árvore. Para instâncias $k \ge 30$, melhorias naturais passariam por uma pesquisa híbrida com mergulho (*DFS diving*), inicialização do incumbente através do algoritmo de planos mais próximos de Babai ou pré-condicionamento via redução LLL, bem como técnicas de descodificação esférica (*Fincke–Pohst*).
       * **Contextualização Criptográfica:** O presente modelo apoia-se em matrizes sintéticas $G$ uniformes em $[0, 1]$. Na análise real de esquemas pós-quânticos (e.g., ML-KEM/Kyber), utilizam-se reticulados modulares sobre anéis e técnicas de *sieving*. O estudo aqui realizado demonstra as barreiras da programação inteira cónica padrão e não a segurança intrínseca dos esquemas criptográficos em si.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Declaração de Uso de Ferramentas de IA (LLM)

    Na elaboração deste trabalho recorreu-se ao assistente Gemini (Google) com os seguintes objetivos principais:

    1. **Compreensão Teórica do CVP:** Discussão conceptual sobre a razão de o arredondamento contínuo direto falhar em dimensões elevadas ($k \in \{30, 50\}$) devido à obliquidade das bases e à geometria dos reticulados.
    2. **Álgebra Linear e Modelação Cónica:** Validação da formulação dimensional do alvo ($t = G^\top u$), verificação de independência linear da base com `np.linalg.matrix_rank` (SVD) e formulação do problema contínuo como SOCP no CVXPY para resolução com o Clarabel.
    3. **Implementação e Otimização:** Apoio na parametrização dos limites de caixa $[lb, ub]$ com `cp.Parameter` para evitar recompilar o modelo a cada nó e depuração na chamada do solver de relaxação.

    Para efeitos de transparência e integridade académica, o registo da conversa encontra-se disponível na seguinte ligação:
    * **Registo de Interação:** https://share.gemini.google/tDjiCW6slqDM
    """)
    return


if __name__ == "__main__":
    app.run()
