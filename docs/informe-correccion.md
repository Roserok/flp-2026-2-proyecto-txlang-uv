# Informe de corrección — Proyecto final: TxLang-UV

> **Plantilla de entrega.** Copie este archivo a
> `docs/informe-correccion.md` dentro del repositorio del grupo y
> reemplace los marcadores `{{...}}` con su contenido.
> **No elimine las secciones obligatorias.** No se aceptan PDF, DOCX
> ni imágenes insertadas: todo el documento debe ser Markdown, las
> fórmulas en LaTeX (`$...$` / `$$...$$`) y los diagramas en Mermaid.

**Curso:** Fundamentos de Interpretación y Compilación de Lenguajes
de Programación — Universidad del Valle, Sede Tuluá.

**Integrantes del grupo:**

| Nombre | Código | Correo institucional |
|--------|--------|----------------------|
| Oliver De Jesus Arboleda Baez | 2459684 | oliver.arboleda@correounivalle.edu.co |
| Maria Fernanda Betancourt Montoya | 2459510 | maria.fernanda.betancourt@correounivalle.edu.co |
| Kevin Andres Rosero Romo | 2459554 | rosero.kevin@correounivalle.edu.co |

---

## 1. Marco formal

### 1.1 Corrección de programas recursivos

Sea $f : A \to B$ una función y $A$ un conjunto definido
recursivamente. Sea $P_f$ un programa recursivo en Racket que
pretende calcular $f$. Decimos que $P_f$ es correcto con respecto a
su especificación si se cumple:

$$
\forall a \in A \,:\, P_f(a) = f(a)
$$

La estrategia de demostración es la **inducción estructural**
sobre $A$:

- **Caso base:** para cada valor básico $a_0 \in A$ se verifica
  $P_f(a_0) = f(a_0)$.
- **Caso inductivo:** asumiendo la **hipótesis de inducción**
  $P_f(a') = f(a')$ para las subestructuras $a'$ que forman $a$, se
  demuestra $P_f(a) = f(a)$.

### 1.2 Corrección de programas iterativos

Para un programa iterativo se formalizan:

- Un estado $s$ con componentes relevantes.
- Un estado inicial $s_0$.
- Un estado final reconocido por un predicado $\text{es-final?}(s)$.
- Una **invariante** $\text{Inv}(s)$ que se mantiene entre pasos.
- Una transformación $\text{transformar}(s)$.

La corrección se argumenta demostrando:

1. $\text{Inv}(s_0)$ se cumple al inicio.
2. $\text{Inv}(s) \,\land\, \lnot\text{es-final?}(s)\Rightarrow
   \text{Inv}(\text{transformar}(s))$.
3. $\text{Inv}(s) \,\land\, \text{es-final?}(s)\Rightarrow
   \text{respuesta}(s) = f(\text{entrada})$.
4. El proceso termina (argumentar una función de cota estrictamente
   decreciente sobre $\mathbb{N}$).

---

## 2. Funciones analizadas

> Complete **una subsección por cada función pedida en el enunciado**.
> Copie la plantilla de subsección tantas veces como sea necesario.

**Notación común.** El almacén es un vector `almacen` junto con la
siguiente posición libre `siguiente-posicion`; lo escribimos como un
par $\sigma = (m, n)$ donde $m$ asigna un valor a cada posición
$\ell < n$ y $n = |\sigma|$ es la cantidad de celdas reservadas.
$\sigma[\ell \mapsto v]$ es el almacén que solo difiere de $\sigma$
en la celda $\ell$. La pila de transacciones es una lista de marcos
$\langle L_i, B_i \rangle$ (constructor `una-transaccion`), donde
$L_i$ es el **límite** (el valor de $n$ al abrir el marco) y $B_i$ la
**bitácora**, una lista de pares $(\ell \,.\, v)$. Escribimos
$\text{dom}(B)$ para el conjunto de posiciones que aparecen en $B$.

En las firmas, Exp, Amb y Valor designan expresiones, ambientes y valores expresados. AmbTipos denota el ambiente de tipos. Validación indica que se comprueba la condición o se señala un error, y Efecto especifica el cambio de estado sin exigir un resultado particular. Los argumentos de terminación presuponen datos finitos. Para la evaluación se demuestra corrección parcial cuando el programa puede divergir.

---

### 2.1 Corrección de `buscar-amb`

**Especificación.**

- **Tipo:** `buscar-amb : ambiente × identificador -> expval`
- **Pre-condición:** $\text{Pre}(\rho, x) \equiv \rho$ se construyó
  con `amb-vacio`, `extender-amb` o `extender-amb-rec`, de modo que en
  cada marco `amb-extendido` las listas `ids` y `vals` tienen la misma
  longitud (lo garantiza `extender-amb`) y en cada `amb-rec` las listas
  `nombres`, `ids-lista` y `cuerpos` también (lo garantiza
  `extender-amb-rec`).
- **Post-condición:** $\text{Post}(\rho, x, r) \equiv r = \rho(x)$,
  donde $\rho(x)$ es la función parcial definida por recursión sobre
  la estructura del ambiente:

$$
\begin{aligned}
\text{amb-vacio}(x) &= \text{error ``variable no ligada''} \\
[\,\vec{y} = \vec{v}\,]\rho'(x) &=
  \begin{cases} v_i & \text{si } i = \min\{\,j \mid y_j = x\,\} \\
                \rho'(x) & \text{si } x \notin \vec{y} \end{cases} \\
\text{rec}[\,\vec{g}, \vec{p}, \vec{c}\,]\rho'(x) &=
  \begin{cases} \text{proc-val}(p_i, c_i, \text{rec}[\,\vec{g}, \vec{p}, \vec{c}\,]\rho') & \text{si } i = \min\{\,j \mid g_j = x\,\} \\
                \rho'(x) & \text{si } x \notin \vec{g} \end{cases}
\end{aligned}
$$

**Código.**

```racket
(define buscar-amb
  (lambda (amb id)
    (cases ambiente amb

      ;; Ambiente vacio
      (amb-vacio ()
        (eopl:error 'buscar-amb
                    "variable no ligada: ~s" id))

      ;; Ambiente extendido
      (amb-extendido (ids vals amb-anterior)
        (let ((pos (posicion id ids)))
          (if pos
              (list-ref vals pos)
              (buscar-amb amb-anterior id))))

      ;; Ambiente recursivo
      (amb-rec (nombres ids-lista cuerpos amb-anterior)
        (let ((pos (posicion id nombres)))
          (if pos
              (proc-val
               (list-ref ids-lista pos)
               (list-ref cuerpos pos)
               amb)
              (buscar-amb amb-anterior id)))))))
```

**Estrategia de demostración:** primero un lema sobre `posicion` por
recursión estructural sobre la lista; luego recursión estructural
sobre el ambiente.

**Lema (`posicion`).** Para toda lista $l = (y_0, \ldots, y_{k-1})$,
`(buscar l i)` devuelve $i + \min\{\,j \mid y_j = x\,\}$ si $x$ aparece
en $l$, y `#f` si no. Por lo tanto `(posicion x l)` devuelve
$\min\{\,j \mid y_j = x\,\}$ o `#f`.

- *Caso base* ($l = ()$): la primera cláusula del `cond` devuelve
  `#f`, y $x$ no aparece en la lista vacía.
- *Caso inductivo* ($l = (y_0 \,.\, l')$): si $y_0 = x$, la segunda
  cláusula devuelve $i = i + 0$ y el mínimo es $0$. Si no, se devuelve
  `(buscar l' (+ i 1))`; por hipótesis de inducción eso es
  $(i+1) + \min\{\,j \mid y'_j = x\,\}$, y como $y'_j = y_{j+1}$ es
  $i + \min\{\,j \mid y_j = x\,\}$; o `#f` si $x \notin l'$, que con
  $y_0 \neq x$ equivale a $x \notin l$.
- *Terminación:* la longitud de `l` decrece en 1 en cada llamada.

**Demostración.**

- **Caso base** ($\rho = \text{amb-vacio}$):

  $$
  P_f(\text{amb-vacio}, x) \to \text{eopl:error} \quad \land \quad \text{amb-vacio}(x) = \text{error}
  $$

  Por lo tanto $P_f(\text{amb-vacio}, x) = f(\text{amb-vacio}, x)$:
  ambos reportan la variable no ligada.

- **Caso inductivo** ($\rho = [\,\vec{y} = \vec{v}\,]\rho'$ o
  $\rho = \text{rec}[\,\vec{g}, \vec{p}, \vec{c}\,]\rho'$): asumimos la
  hipótesis de inducción $P_f(\rho', x) = \rho'(x)$ para el ambiente
  anterior $\rho'$.

  $$
  P_f([\,\vec{y} = \vec{v}\,]\rho', x) \to
  \begin{cases} \texttt{(list-ref vals pos)} = v_{pos} & \text{si } pos = \texttt{(posicion x ids)} \neq \texttt{\#f} \\
                P_f(\rho', x) & \text{si no} \end{cases}
  $$

  Usando el lema y la hipótesis de inducción:

  $$
  \quad = \begin{cases} v_i,\ i = \min\{\,j \mid y_j = x\,\} & \text{si } x \in \vec{y} \\
                        \rho'(x) & \text{si no} \end{cases}
  = [\,\vec{y} = \vec{v}\,]\rho'(x).
  $$

  El caso `amb-rec` es igual, con la diferencia de que el valor
  devuelto es `(proc-val (list-ref ids-lista pos) (list-ref cuerpos pos) amb)`
  y `amb` es el mismo marco recursivo; eso coincide con la tercera
  ecuación de la especificación. Como `pos` está acotada por la
  longitud de `ids` y la precondición dice que
  $|\texttt{ids}| = |\texttt{vals}|$, `list-ref` nunca falla.

- **Terminación.** Cada llamada recursiva se hace sobre
  `amb-anterior`, una subestructura estricta del ambiente; la
  profundidad (número de marcos hasta `amb-vacio`) es un natural que
  decrece en 1. El marco `amb-rec` **no** se recorre a sí mismo: la
  clausura que construye se devuelve sin evaluarla, así que la
  recursión de las funciones de `letrec` no hace infinita la búsqueda.

**Conclusión:** $\forall \rho, x \,:\, P_f(\rho, x) = \rho(x)$, por lo
tanto `buscar-amb` es correcta respecto a su especificación.

---

### 2.2 Corrección de `evaluar-lista`

**Especificación.**

- **Tipo:** `evaluar-lista : Lista(Exp) × Amb -> Lista(Valor)`
- **Pre-condición:** Lista finita y ambiente válido.
- **Post-condición:** Devuelve los valores en orden y conserva los efectos de cada evaluación.

**Código.**

```racket
(define evaluar-lista
  (lambda (expresiones amb)
    (if (null? expresiones)
        '()
        (let ((primero (value-of (car expresiones) amb)))
          (cons primero
                (evaluar-lista (cdr expresiones) amb))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** La lista vacía devuelve la lista vacía y conserva el estado.
- **Paso inductivo.** El primer valor se calcula antes de la llamada sobre la cola. Por inducción, esta parte del estado dejado por la cabeza y produce el resto en orden. El cons conserva las posiciones.
- **Terminación.** La longitud disminuye en uno si cada evaluación requerida termina normalmente.

**Conclusión:** `evaluar-lista` satisface la postcondición bajo la precondición indicada.

---

### 2.3 Corrección de `evaluar-elifs`

**Especificación.**

- **Tipo:** `evaluar-elifs : (list-of expresion) × (list-of expresion) × expresion × ambiente -> expval`
- **Pre-condición:** $|\texttt{pruebas}| = |\texttt{ramas}|$ (las dos
  listas vienen de la misma repetición `{ elif e then e }*`).
- **Post-condición:** con pruebas $(p_1, \ldots, p_k)$, ramas
  $(r_1, \ldots, r_k)$ y rama final $r_e$: se evalúan las pruebas en
  orden hasta la primera $p_i$ cuyo valor es `bool-val #t`, y se
  devuelve $\text{value-of}(r_i, \rho)$; si ninguna es verdadera se
  devuelve $\text{value-of}(r_e, \rho)$. Si una prueba evaluada no es
  booleana, se levanta un error.

**Código.**

```racket
(define evaluar-elifs
  (lambda (pruebas ramas rama-else amb)
    (cond
      ((null? pruebas)
       (value-of rama-else amb))

      ((prueba->bool
        (value-of (car pruebas) amb)
        'elif)
       (value-of (car ramas) amb))

      (else
       (evaluar-elifs
        (cdr pruebas)
        (cdr ramas)
        rama-else
        amb)))))
```

**Estrategia de demostración:** inducción sobre las ramas pendientes.

**Demostración.**

- *Caso base* ($k = 0$): se devuelve $\text{value-of}(r_e, \rho)$, que
  es lo especificado cuando no hay pruebas.
- *Caso inductivo* ($k \geq 1$): se evalúa $p_1$.
  - Si su valor es `bool-val #t`, `expval->bool` devuelve `#t` y se
    devuelve $\text{value-of}(r_1, \rho)$: $p_1$ es la primera prueba
    verdadera.
  - Si es `bool-val #f`, se llama con $(p_2, \ldots, p_k)$ y
    $(r_2, \ldots, r_k)$; por hipótesis de inducción se devuelve la
    rama de la primera prueba verdadera entre ellas, o $r_e$. Como
    $p_1$ es falsa, eso es la primera verdadera de toda la lista.
  - **Caso de error:** `expval->bool` es un `cases` cuya única
    cláusula sin error es `bool-val`; levanta `eopl:error` **si y solo
    si** el valor no es booleano. Las pruebas no evaluadas (después de
    la primera verdadera) nunca causan error ni efectos.
- **Terminación.** La longitud de `pruebas` decrece en 1. El retorno normal requiere además que terminen las pruebas alcanzadas y la rama seleccionada.

`if-exp` evalúa su prueba principal con la misma `prueba->bool` y
delega en esta función, así que el `if` completo elige la primera rama
verdadera. Con el chequeador, el caso de error no ocurre: la regla
de `if` exige `bool` en cada prueba (sección 3.6).

**Conclusión:** `evaluar-elifs` es correcta respecto a su
especificación.

---

### 2.4 Corrección de `ejecutar-while`

**Especificación.**

- **Tipo:** `ejecutar-while : Exp × Exp × Amb -> Valor`
- **Pre-condición:** La condición tiene tipo booleano o de aborto. El estado inicial incluye almacén, pilas y salida.
- **Post-condición:** Al primer resultado falso devuelve unit con el estado dejado por esa última prueba. El aborto, el error o la divergencia de una evaluación interrumpen el recorrido normal.

**Código.**

```racket
(define ejecutar-while
  (lambda (prueba cuerpo amb)
    (if (prueba->bool (value-of prueba amb) 'while)
        (begin
          (value-of cuerpo amb)
          (ejecutar-while prueba cuerpo amb))
        (unit-val))))
```

**Estrategia de demostración:** iteración con invariante sobre el estado de cada vuelta.

**Demostración.**

Sea $s_0$ el estado inicial. Escribimos $P(s)=(b,s')$ para una prueba que devuelve
$b$ y deja el estado $s'$, y $C(s')$ para el estado después de ejecutar el cuerpo.
El invariante al comenzar la prueba de índice $j$ es

$$
\operatorname{Inv}(j,s)\equiv s=s_j\ \land\
\forall i<j,\ \exists s'_i:\ P(s_i)=(\mathrm{true},s'_i)
\land C(s'_i)=s_{i+1}.
$$

- **Caso base.** En $j=0$ el estado es $s_0$ y no hay pruebas previas.
- **Salida.** Si $P(s_j)=(\mathrm{false},s'_j)$, se devuelve `unit` con el estado $s'_j$, incluidos los efectos de esta última prueba.
- **Paso inductivo.** Si $P(s_j)=(\mathrm{true},s'_j)$, el cuerpo parte de $s'_j$ y la llamada recursiva recibe $s_{j+1}=C(s'_j)$. Esto preserva el invariante. Si una evaluación aborta o falla, no se inicia la siguiente vuelta.
- **Terminación.** Si cada prueba y cada cuerpo requerido termina normalmente y existe $\mu(s_j)\in\mathbb{N}$ con $\mu(s_{j+1})<\mu(s_j)$ en cada vuelta, solo puede haber un número finito de vueltas. En la prueba de grupo que aumenta `c` desde 0 hasta 3, $\mu=\max(0,3-\sigma(\ell_c))$. Sin esas hipótesis solo se afirma corrección parcial.

Por ejemplo, en `while begin set x := 1; false end do unit end` la condición deja 1 en la celda de `x` aunque el cuerpo se ejecuta cero veces.

**Conclusión:** El ciclo es parcialmente correcto y termina normalmente bajo las hipótesis de la cota.

---

### 2.5 Corrección de `aritmetica`

**Especificación.**

- **Tipo:** `aritmetica : simbolo × (num × num -> num) × (list-of expval) -> expval`
- **Pre-condición:** `nombre` es uno de `'+`, `'-`, `'*`, `'/` y
  `operacion` es la operación de Racket correspondiente.
- **Post-condición:** con argumentos $(a, b)$ numéricos,

$$
\text{aritmetica}(\odot, a, b) =
\begin{cases}
\text{error ``Division por cero''} & \text{si } \odot = / \land b = 0 \\
\text{num-val}(\operatorname{trunc}(a / b)) & \text{si } \odot = / \land a, b \in \mathbb{Z} \text{ exactos} \\
\text{num-val}(a \odot b) & \text{en otro caso}
\end{cases}
$$

  y error si la cantidad de argumentos no es 2 o si alguno no es
  `num-val`.

**Código.**

```racket
(define aritmetica
  (lambda (nombre operacion argumentos)
    (begin
      (verificar-aridad nombre argumentos 2)

      (let ((a (expval->num (car argumentos)))
            (b (expval->num (cadr argumentos))))

        (if (and (eq? nombre '/) (= b 0))
            (eopl:error nombre "Division por cero")
            (if (and (eq? nombre '/)
                     (integer? a) (exact? a)
                     (integer? b) (exact? b))
                (num-val (quotient a b))
                (num-val (operacion a b))))))))
```

**Estrategia de demostración:** distinción por aridad, tipo y operador.

**Demostración.**

- **Aridad:** `verificar-aridad` levanta error si y solo si
  $|\texttt{argumentos}| \neq 2$; si no, sigue.
- **Tipo de los argumentos:** `expval->num` levanta error si y solo si
  el valor no es `num-val`.
- **División por cero:** el primer `if` levanta error exactamente
  cuando el operador es `/` y $b = 0$. Como `=` compara
  numéricamente, también cubre `0.0`: `/(1.0, 0.0)` da error en lugar
  de `+inf.0`.
- **División entera:** si ambos son enteros exactos (`lit-exp`),
  `quotient` trunca hacia cero: `/(7, 2)` $= 3$ y `/(-7, 2)` $= -3$.
  El resultado es un entero, de acuerdo con la regla de tipos
  $\texttt{int} \times \texttt{int} \to \texttt{int}$.
- **División real:** si alguno es flotante (inexacto), se usa `/` de
  Racket: `/(5.0, 2.0)` $= 2.5$. Antes de la corrección se usaba
  `integer?` sin `exact?`, y `5.0` (que es `integer?`) caía en
  `quotient`; la condición `exact?` es la que separa los dos casos.
- **Resto de operadores:** `+`, `-`, `*` aplican `operacion`.
- **Terminación:** inmediata, no hay llamadas recursivas.

`%` se trata aparte en `aplicar-primitiva`: exige enteros exactos,
levanta "Division por cero" si $b = 0$ y usa `remainder`, que conserva
el signo del dividendo (`%(-7, 2)` $= -1$).

**Conclusión:** `aritmetica` es correcta respecto a su
especificación, y los errores aparecen exactamente en los casos
indicados.

---

### 2.6 Corrección de `texto-entero?` (validación de `to-number`)

**Especificación.**

- **Tipo:** `texto-entero? : string -> bool`
- **Pre-condición:** ninguna.
- **Post-condición:** devuelve `#t` si y solo si el texto pertenece al
  lenguaje $E = \{-\}^{?}\,[0\text{-}9]^{+}$, es decir, un signo menos
  opcional seguido de al menos un dígito decimal.

**Código.**

```racket
(define texto-entero?
  (lambda (texto)
    (let ((caracteres (string->list texto)))
      (if (and (not (null? caracteres))
               (char=? (car caracteres) #\-))
          (solo-digitos? (cdr caracteres))
          (solo-digitos? caracteres)))))
```

**Estrategia de demostración:** inducción sobre el sufijo de dígitos y análisis del signo.

**Demostración.**

- **Lema (`todos`).** `(todos cs)` es `#t` si y solo si todo carácter
  de `cs` está entre `#\0` y `#\9`. *Caso base:* `cs` vacía, `or`
  devuelve `#t` y la afirmación es vacuamente cierta. *Caso
  inductivo:* $cs = (c \,.\, cs')$; `and` es `#t` si y solo si $c$ es
  dígito y, por hipótesis de inducción, todos los de $cs'$ lo son.
  *Terminación:* la longitud de `cs` decrece.
- Por el lema, `solo-digitos?` es `#t` si y solo si la lista es no
  vacía y solo tiene dígitos, es decir, si pertenece a $[0\text{-}9]^{+}$.
- `texto-entero?` distingue por casos: si el primer carácter es `-`,
  el texto está en $E$ si y solo si el resto está en
  $[0\text{-}9]^{+}$; si no, si y solo si todo el texto lo está.
  Ambos casos cubren exactamente las dos formas de $E$.
- **Consecuencia:** para todo texto en $E$, `string->number` devuelve
  un entero exacto, así que `to-number` devuelve un valor del tipo
  `int` que le asigna el chequeador. Los textos fuera de $E$ que
  `string->number` sí aceptaría (`"1/2"`, `"#x10"`, `"2.5"`, `"1e3"`)
  producen el error
  `to-number: Se esperaba el texto de un entero y se encontro ...`.
  También `""`, `"-"` y `" 1"` producen error.
- **Terminación:** recorre una lista finita.

**Conclusión:** `texto-entero?` decide exactamente $E$, y con ella
`to-number` cumple su tipo $\texttt{string} \to \texttt{int}$.

---

### 2.7 Corrección de `actualizar-ref!`

**Especificación.**

- **Tipo:** `actualizar-ref! : posicion × expval -> expval`
- **Pre-condición:** ninguna (las posiciones inválidas se reportan).
- **Post-condición:** si $0 \leq \ell < n$, el almacén pasa de
  $\sigma$ a $\sigma[\ell \mapsto v]$ y, si hay una transacción
  abierta $\langle L, B \rangle$ en la cima con $\ell < L$ y
  $\ell \notin \text{dom}(B)$, la cima pasa a ser
  $\langle L, (\ell \,.\, \sigma(\ell)) :: B \rangle$, con el valor
  **anterior** a la escritura. En cualquier otro caso la pila no
  cambia. Si $\ell$ no es una posición reservada, error.

**Código.**

```racket
(define actualizar-ref!
  (lambda (posicion valor)
    (if (and (integer? posicion)
             (>= posicion 0)
             (< posicion siguiente-posicion))
        (begin
          (registrar-escritura! posicion)
          (vector-set! almacen posicion valor)
          valor)
        (eopl:error
         'actualizar-ref!
         "Referencia invalida: ~s"
         posicion))))
```

**Estrategia de demostración:** análisis del rango de la posición y del estado del diario.

**Demostración.**

- **Posición inválida:** la guarda es falsa exactamente cuando
  $\ell \notin [0, n)$, y entonces se levanta el error sin tocar nada.
- **Sin transacción:** `registrar-escritura!` devuelve `#t` sin
  cambios; `vector-set!` produce $\sigma[\ell \mapsto v]$.
- **Con transacción, $\ell \geq L$:** la celda se creó dentro del
  bloque (su posición es mayor o igual que el tamaño del almacén al
  abrir); no se registra, porque revertir la descarta de todos modos.
- **Con transacción, $\ell \in \text{dom}(B)$:** `posicion-registrada?`
  (recursión estructural sobre $B$, mismo esquema que `posicion` en
  2.1) devuelve `#t` y no se agrega nada; así $B$ conserva el valor
  **más antiguo** y sus posiciones son distintas.
- **Con transacción, $\ell < L$ y $\ell \notin \text{dom}(B)$:** se
  agrega $(\ell \,.\, \sigma(\ell))$. Lo importante es el **orden**:
  `registrar-escritura!` se llama **antes** de `vector-set!`, así que
  `(vector-ref almacen posicion)` lee el valor anterior.
- **Terminación:** `posicion-registrada?` recorre una lista finita; lo
  demás son operaciones constantes.

**Conclusión:** `actualizar-ref!` es correcta: implementa la
escritura del almacén y mantiene la bitácora de deshacer descrita en
el enunciado.

---

### 2.8 Corrección de `heredar-bitacora` (confirmación de una transacción hija)

**Especificación.**

- **Tipo:** `heredar-bitacora : bitacora × int × bitacora -> bitacora`
- **Pre-condición:** las posiciones de `entradas` (bitácora de la
  hija) son distintas, y también las de `bitacora-padre`.
- **Post-condición:** el resultado es
  $B_p \cup \{\,(\ell \,.\, v) \in B_h \mid \ell < L_p \land \ell \notin \text{dom}(B_p)\,\}$,
  con posiciones distintas: las entradas de la hija sobre celdas que
  ya existían al abrir el padre y que el padre todavía no tenía
  registradas pasan al padre; si el padre ya tenía la celda, se
  conserva el valor del padre (el más antiguo).

**Código.**

```racket
(define heredar-bitacora
  (lambda (entradas limite-padre bitacora-padre)
    (cond
      ((null? entradas) bitacora-padre)
      ((and (< (car (car entradas)) limite-padre)
            (not (posicion-registrada? (car (car entradas)) bitacora-padre)))
       (heredar-bitacora (cdr entradas)
                         limite-padre
                         (cons (car entradas) bitacora-padre)))
      (else
       (heredar-bitacora (cdr entradas) limite-padre bitacora-padre)))))
```

`confirmar-transaccion!` saca la cima y, si queda un padre, lo
reemplaza por
`(una-transaccion limite-padre (heredar-bitacora (reverse bitacora-hija) limite-padre bitacora-padre))`;
si no queda padre, la bitácora se descarta.

**Estrategia de demostración:** inducción sobre la lista de entradas de la hija.

**Demostración.**

- *Caso base* (`entradas` vacía): devuelve $B_p$, que es el conjunto
  pedido para $B_h = \emptyset$.
- *Caso inductivo* ($B_h = (e \,.\, B_h')$ con $e = (\ell \,.\, v)$):
  - si $\ell < L_p$ y $\ell \notin \text{dom}(B_p)$, se continúa con
    acumulador $e :: B_p$; por hipótesis de inducción el resultado es
    $(e :: B_p) \cup \{\,e' \in B_h' \mid \ldots \notin \text{dom}(e :: B_p)\,\}$,
    que es el conjunto pedido porque $\ell$ no vuelve a aparecer en
    $B_h'$ (posiciones distintas);
  - si no, $e$ no pertenece al conjunto pedido y se continúa con el
    mismo acumulador.
  El acumulador nunca recibe una posición repetida, así que la
  bitácora resultante tiene posiciones distintas.
- **Terminación:** la longitud de `entradas` decrece en 1.

**Por qué es correcto heredar así.** Una entrada
$(\ell \,.\, v) \in B_h$ guarda el valor de $\ell$ al abrir la hija.
Si $\ell \notin \text{dom}(B_p)$, el padre no escribió $\ell$ antes de
abrir la hija, así que $v$ también es el valor de $\ell$ al abrir el
padre: es justo lo que el padre necesita para deshacer. Si
$\ell \geq L_p$, la celda la creó el padre y la descarta al revertir.
Sin esta herencia, un `abort` del padre no desharía lo que la hija
confirmó (ejemplo 36 del informe de AST, resultado `0`). La
demostración completa está en el teorema de la sección 3.3.

**Conclusión:** `heredar-bitacora` es correcta respecto a su
especificación.

---

### 2.9 Corrección de `revertir-transaccion!`

**Especificación.**

- **Tipo:** `revertir-transaccion! : -> void`
- **Pre-condición:** hay al menos una transacción abierta
  $\langle L, B \rangle$ en la cima, las posiciones de $B$ son
  distintas, $\text{dom}(B) \subseteq [0, L)$ y $L \leq n$.
- **Post-condición:** se saca la cima; para cada
  $(\ell \,.\, v) \in B$ la celda $\ell$ vale $v$; las demás celdas
  $\ell < L$ no cambian; `siguiente-posicion` vale $L$ y las celdas
  $\geq L$ quedan libres.

**Código.**

```racket
(define revertir-transaccion!
  (lambda ()
    (cases transaccion (sacar-transaccion! 'revertir-transaccion!)
      (una-transaccion (limite bitacora)
        (begin
          (restaurar-bitacora! bitacora)
          (descartar-desde! limite))))))
```

**Estrategia de demostración:** composición de la restauración del diario y el descarte del sufijo.

**Demostración.**

- `sacar-transaccion!` levanta error si la pila está vacía; si no,
  saca la cima y la devuelve.
- **`restaurar-bitacora!`** (recursión estructural sobre $B$).
  *Caso base:* $B$ vacía, no cambia nada. *Caso inductivo:*
  $B = ((\ell \,.\, v) \,.\, B')$: se escribe $v$ en $\ell$ y, por
  hipótesis de inducción, se restauran las de $B'$. Como las
  posiciones son distintas, ninguna escritura posterior pisa a
  $\ell$, así que el orden no importa. Las celdas fuera de
  $\text{dom}(B)$ no se tocan. *Terminación:* la longitud de $B$
  decrece.
- **`descartar-desde!`** (iteración). Estado: la posición $p$.
  Invariante: las celdas en $[L, p)$ valen `#f`. Al inicio $p = L$ y
  el intervalo es vacío. Cada paso con $p < n$ limpia $p$ y avanza.
  Al final $p = n$, así que $[L, n)$ está limpio, y luego
  `siguiente-posicion` pasa a $L$. *Terminación:* la cota
  $n - p \in \mathbb{N}$ decrece en 1 por paso.
- No se usa `restaurar-bitacora!` sobre celdas $\geq L$ porque
  $\text{dom}(B) \subseteq [0, L)$ (sección 2.7).

- **Terminación.** La restauración consume una lista finita y el descarte recorre a lo sumo el número de reservas realizadas en el bloque.

**Conclusión:** `revertir-transaccion!` es correcta respecto a su
especificación. Que el resultado sea **exactamente** el almacén de la
entrada es el teorema de la sección 3.3.

---

### 2.10 Corrección de `tipo-compatible?`

**Especificación.**

- **Tipo:** `tipo-compatible? : tipo × tipo -> bool`
- **Pre-condición:** ninguna.
- **Post-condición:** devuelve `#t` si y solo si
  $\text{encontrado} \preceq \text{esperado}$, donde $\preceq$ es la
  relación definida por

$$
\frac{}{\bot \preceq t}
\qquad
\frac{t \neq \bot \quad t = t'}{t \preceq t'}
\qquad
\frac{r \preceq r' \quad \vec{a} = \vec{a}'}{(\vec{a} \to r) \preceq (\vec{a}' \to r')}
$$

  $\bot$ es el tipo interno de `abort` (`tipo-aborto`), que nunca
  aparece en un programa. La igualdad $=$ es `tipo-igual?`, igualdad
  estructural estricta: $\bot$ solo es igual a sí mismo, y dentro de
  `ref(...)` y de los parámetros de un procedimiento se exige
  igualdad.

**Código.**

```racket
(define tipo-compatible?
  (lambda (encontrado esperado)
    (cond ((tipo-aborto? encontrado) #t)
          ((tipo-aborto? esperado) #f)
          (else
           (cases tipo encontrado
             (proc-tipo (args resultado)
               (cases tipo esperado
                 (proc-tipo (otros otro-resultado)
                   (and (lista-tipos-iguales? args otros)
                        (tipo-compatible? resultado otro-resultado)))
                 (else #f)))
             (else (tipo-igual? encontrado esperado)))))))
```

**Estrategia de demostración:** inducción sobre la estructura del tipo encontrado.

**Demostración.**

- *Caso $\bot$:* primera cláusula, `#t`, por la primera regla.
- *Caso esperado $= \bot$ y encontrado $\neq \bot$:* `#f`; ninguna
  regla deriva $t \preceq \bot$ con $t \neq \bot$.
- *Caso base* (`int`, `float`, `bool`, `string`, `char`, `unit`,
  `ref(t)`, registro): ninguna regla aplica salvo la segunda, y el
  código devuelve `tipo-igual?`, que (recursión estructural sobre los
  dos tipos, terminación por tamaño del tipo) es la igualdad
  estructural. En particular `ref(bool)` no es compatible con
  `ref(int)`, y $\texttt{ref}(\bot)$ tampoco con $\texttt{ref}(t)$.
- *Caso inductivo* (procedimiento $(\vec{a} \to r)$): solo puede
  derivarse con la tercera regla (o la segunda, que es un caso
  particular porque $r = r'$ implica $r \preceq r'$). El código exige
  `lista-tipos-iguales?` sobre los parámetros y, por hipótesis de
  inducción sobre el subtérmino $r$,
  `(tipo-compatible? r r')` $\iff r \preceq r'$.
- **Terminación:** la llamada recursiva es sobre `resultado`, un
  subtérmino estricto de `encontrado`.

**Por qué esta relación.** Una expresión de tipo $\bot$ nunca produce
un valor (salta al `atomic` más cercano), así que puede ocupar el
lugar de cualquier tipo. Un procedimiento que siempre aborta puede
usarse donde se espera $(\vec{a} \to r)$ porque nunca devuelve. Pero
una celda $\texttt{ref}(\bot)$ **no** puede pasar por
$\texttt{ref}(t)$: alguien podría escribirle un valor real y luego
leerlo con el tipo equivocado. Ese era el error de la versión
anterior: `tipo-igual?` trataba $\bot$ como comodín a cualquier
profundidad, y el programa
`let g = ref(proc () abort("x") end) in begin set g := proc () 5 end; concat(apply deref(g) (), "a") end end`
pasaba el chequeo y fallaba en ejecución. Ahora el chequeador lo
rechaza.

**Conclusión:** `tipo-compatible?` decide exactamente $\preceq$.
`exigir-tipo` y `unificar-tipos` la usan para todas las
comparaciones del chequeador.

---

### 2.11 Corrección de `posicion`

**Especificación.**

- **Tipo:** `posicion : Id × Lista(Id) -> Índice o #f`
- **Pre-condición:** Lista finita.
- **Post-condición:** Encuentra el primer índice del identificador contando desde cero.

**Código.**

```racket
(define posicion
  (lambda (id lista)
    (letrec
        ((buscar
          (lambda (l i)
            (cond
              ((null? l) #f)
              ((eqv? (car l) id) i)
              (else (buscar (cdr l) (+ i 1)))))))
      (buscar lista 0))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Al agotarse el sufijo se devuelve #f, pues el prefijo examinado no contenía el nombre.
- **Paso inductivo.** Si la cabeza coincide, el contador es el primer índice. Si difiere, avanzar e incrementar el contador mantiene el prefijo libre de coincidencias.
- **Terminación.** El sufijo pierde un elemento.

**Conclusión:** `posicion` satisface la postcondición bajo la precondición indicada.

---

### 2.12 Corrección de `evaluar-secuencia`

**Especificación.**

- **Tipo:** `evaluar-secuencia : Lista(Exp) × Amb -> Valor`
- **Pre-condición:** Lista no vacía.
- **Post-condición:** Ejecuta las expresiones en orden y devuelve el último resultado normal.

**Código.**

```racket
(define evaluar-secuencia
  (lambda (expresiones amb)
    (if (null? (cdr expresiones))
        (value-of (car expresiones) amb)
        (begin
          (value-of (car expresiones) amb)
          (evaluar-secuencia (cdr expresiones) amb)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Con un elemento devuelve directamente su evaluación.
- **Paso inductivo.** Con varios, el primer resultado se descarta pero sus efectos permanecen. La hipótesis sobre la cola da el último valor desde ese estado. Un salto impide evaluar el sufijo pendiente.
- **Terminación.** La lista disminuye hasta longitud uno si las evaluaciones terminan.

**Conclusión:** `evaluar-secuencia` satisface la postcondición bajo la precondición indicada.

---

### 2.13 Corrección de `prueba->bool`

**Especificación.**

- **Tipo:** `prueba->bool : Valor × Símbolo -> Bool`
- **Pre-condición:** Valor expresado y nombre del contexto.
- **Post-condición:** Extrae el booleano o señala un error.

**Código.**

```racket
(define prueba->bool
  (lambda (valor quien)
    (expval->bool valor)))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Para bool-val el extractor devuelve el dato almacenado.
- **Casos restantes.** Para las demás variantes expval->bool rechaza la prueba. El segundo parámetro no modifica el resultado.
- **Terminación.** Hay una extracción sin recursión.

**Conclusión:** `prueba->bool` satisface la postcondición bajo la precondición indicada.

---

### 2.14 Corrección de `solo-digitos?`

**Especificación.**

- **Tipo:** `solo-digitos? : Lista(Char) -> Bool`
- **Pre-condición:** Lista finita de caracteres.
- **Post-condición:** Reconoce exactamente las listas no vacías de dígitos del 0 al 9.

**Código.**

```racket
(define solo-digitos?
  (lambda (caracteres)
    (and (not (null? caracteres))
         (letrec ((todos
                   (lambda (cs)
                     (or (null? cs)
                         (and (char<=? #\0 (car cs) #\9)
                              (todos (cdr cs)))))))
           (todos caracteres)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** La guarda externa rechaza la entrada vacía. La función interna acepta el sufijo vacío porque ya ha revisado todos los caracteres.
- **Paso inductivo.** Una cabeza fuera del intervalo falsifica la conjunción. Una cabeza válida reduce el problema a verificar todos los caracteres restantes.
- **Terminación.** Cada llamada interna consume un carácter.

**Conclusión:** `solo-digitos?` satisface la postcondición bajo la precondición indicada.

---

### 2.15 Corrección de `registrar-escritura!`

**Especificación.**

- **Tipo:** `registrar-escritura! : Posición -> Efecto`
- **Pre-condición:** Posición válida antes de escribir.
- **Post-condición:** Conserva la primera imagen de una celda preexistente en la bitácora de la cima sin cambiar el vector.

**Código.**

```racket
(define registrar-escritura!
  (lambda (posicion)
    (if (en-transaccion?)
        (cases transaccion (car pila-transacciones)
          (una-transaccion (limite bitacora)
            (if (and (< posicion limite)
                     (not (posicion-registrada? posicion bitacora)))
                (set! pila-transacciones
                      (cons (una-transaccion
                             limite
                             (cons (cons posicion
                                         (vector-ref almacen posicion))
                                   bitacora))
                            (cdr pila-transacciones)))
                #t)))
        #t)))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Sin transacción, con una celda nueva o con posición ya registrada, la bitácora no cambia.
- **Casos restantes.** Si la posición es anterior al límite y falta en el diario, se antepone el par con el valor actual. Ninguna escritura anterior del marco pudo cambiarlo sin registrarlo. El resto de la pila se conserva.
- **Terminación.** La búsqueda recorre como máximo la longitud de la bitácora.

**Conclusión:** `registrar-escritura!` satisface la postcondición bajo la precondición indicada.

---

### 2.16 Corrección de `restaurar-bitacora!`

**Especificación.**

- **Tipo:** `restaurar-bitacora! : Bitácora -> Efecto`
- **Pre-condición:** Posiciones válidas y distintas, en orden inverso de registro.
- **Post-condición:** Repone el valor guardado en cada posición y deja las demás intactas.

**Código.**

```racket
(define restaurar-bitacora!
  (lambda (bitacora)
    (if (null? bitacora)
        #t
        (begin
          (vector-set! almacen (car (car bitacora)) (cdr (car bitacora)))
          (restaurar-bitacora! (cdr bitacora))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin entradas no hay escrituras.
- **Paso inductivo.** La cabeza restaura su celda. Por inducción la cola restaura todas las restantes y no vuelve a tocar la primera, pues las posiciones son distintas.
- **Terminación.** Queda una entrada menos.

**Conclusión:** `restaurar-bitacora!` satisface la postcondición bajo la precondición indicada.

---

### 2.17 Corrección de `descartar-desde!`

**Especificación.**

- **Tipo:** `descartar-desde! : Natural -> Efecto`
- **Pre-condición:** El límite satisface $0\leq L\leq n$.
- **Post-condición:** Libera el intervalo $[L,n)$ y fija el tamaño en L.

**Código.**

```racket
(define descartar-desde!
  (lambda (limite)
    (letrec
        ((borrar
          (lambda (posicion)
            (if (< posicion siguiente-posicion)
                (begin
                  (vector-set! almacen posicion #f)
                  (borrar (+ posicion 1)))
                #t))))
      (borrar limite)
      (set! siguiente-posicion limite))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Si el cursor alcanza n, no queda nada por borrar.
- **Paso inductivo.** Antes de cada paso el tramo entre L y el cursor ya está libre. Escribir #f y avanzar amplía ese tramo en una celda sin tocar el prefijo. Al final se actualiza el tamaño.
- **Terminación.** La distancia del cursor a n decrece hasta cero.

**Conclusión:** `descartar-desde!` satisface la postcondición bajo la precondición indicada.

---

### 2.18 Corrección de `scan&parse/sllgen`

**Especificación.**

- **Tipo:** `scan&parse/sllgen : Texto -> Programa`
- **Pre-condición:** Entrada finita y especificaciones léxica y gramatical del módulo.
- **Post-condición:** Produce el árbol de la gramática de SLLGEN o informa un error de análisis.

**Código.**

```racket
(define scan&parse/sllgen
  (sllgen:make-string-parser
   especificacion-lexica
   especificacion-gramatical))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** En una producción terminal el analizador generado consume los tokens previstos y llama al constructor de la variante.
- **Casos restantes.** Por el contrato de SLLGEN, cada no terminal aporta su subárbol y las repeticiones aportan listas paralelas en orden. Una producción sin coincidencia falla. Las restricciones de listas no vacías se comprueban después.
- **Terminación.** No hay recursión izquierda y cada repetición consume tokens en una entrada finita.

**Conclusión:** `scan&parse/sllgen` satisface la postcondición bajo la precondición indicada.

---

### 2.19 Corrección de `validar-lista-expresiones!`

**Especificación.**

- **Tipo:** `validar-lista-expresiones! : Lista(Exp) -> Validación`
- **Pre-condición:** Lista finita de subárboles.
- **Post-condición:** Comprueba las restricciones de forma de cada elemento.

**Código.**

```racket
(define validar-lista-expresiones!
  (lambda (expresiones)
    (if (null? expresiones)
        #t
        (begin
          (validar-expresion! (car expresiones))
          (validar-lista-expresiones! (cdr expresiones))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** La lista vacía se acepta.
- **Paso inductivo.** Primero se valida la cabeza. Si pasa, la hipótesis sobre la cola cubre exactamente las expresiones restantes. Un error detiene el recorrido.
- **Terminación.** Disminuyen la longitud de la lista y el tamaño de los subárboles visitados.

**Conclusión:** `validar-lista-expresiones!` satisface la postcondición bajo la precondición indicada.

---

### 2.20 Corrección de `validar-expresion!`

**Especificación.**

- **Tipo:** `validar-expresion! : Exp -> Validación`
- **Pre-condición:** Árbol producido por SLLGEN.
- **Post-condición:** Rechaza listas obligatorias vacías en cualquier nivel.

**Código.**

```racket
(define validar-expresion!
  (lambda (exp)
    (cases expresion exp
      (lit-exp (n) #t)
      (flot-exp (n) #t)
      (cadena-exp (c) #t)
      (car-exp (c) #t)
      (true-exp () #t)
      (false-exp () #t)
      (unit-exp () #t)
      (var-exp (id) #t)
      (let-exp (ids exps cuerpo)
        (if (null? ids)
            (eopl:error 'scan&parse "let requiere al menos una ligadura")
            (begin (validar-lista-expresiones! exps)
                   (validar-expresion! cuerpo))))
      (ref-exp (e) (validar-expresion! e))
      (deref-exp (e) (validar-expresion! e))
      (set-exp (e1 e2) (begin (validar-expresion! e1) (validar-expresion! e2)))
      (begin-exp (primera resto)
        (validar-lista-expresiones! (cons primera resto)))
      (if-exp (prueba entonces elif-pruebas elif-ramas alternativa)
        (begin (validar-expresion! prueba)
               (validar-expresion! entonces)
               (validar-lista-expresiones! elif-pruebas)
               (validar-lista-expresiones! elif-ramas)
               (validar-expresion! alternativa)))
      (while-exp (prueba cuerpo)
        (begin (validar-expresion! prueba) (validar-expresion! cuerpo)))
      (prim-exp (prim argumentos)
        (if (null? argumentos)
            (eopl:error 'scan&parse "Una primitiva requiere al menos un argumento")
            (validar-lista-expresiones! argumentos)))
      (proc-exp (ids tipos cuerpo) (validar-expresion! cuerpo))
      (apply-exp (rator rands)
        (begin (validar-expresion! rator) (validar-lista-expresiones! rands)))
      (letrec-exp (tipos-ret nombres ids-lista tipos-lista cuerpos cuerpo)
        (if (null? nombres)
            (eopl:error 'scan&parse "letrec requiere al menos una funcion")
            (begin (validar-lista-expresiones! cuerpos)
                   (validar-expresion! cuerpo))))
      (atomic-exp (cuerpo id manejador)
        (begin (validar-expresion! cuerpo) (validar-expresion! manejador)))
      (abort-exp (e) (validar-expresion! e))
      (new-exp (nombre campos exps)
        (if (null? campos)
            (eopl:error 'scan&parse "new ~s requiere al menos un campo" nombre)
            (validar-lista-expresiones! exps)))
      (field-exp (e campo) (validar-expresion! e)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Literales y variables carecen de subexpresiones y se aceptan.
- **Paso inductivo.** En let, primitivas, letrec y new se exige al menos un elemento. Para cada constructor se revisan sus hijos, incluidos cuerpos, pruebas, ramas y manejadores. Por inducción una infracción anidada se propaga al padre.
- **Terminación.** Cada hijo es un subárbol propio y las listas son finitas.

**Conclusión:** `validar-expresion!` satisface la postcondición bajo la precondición indicada.

---

### 2.21 Corrección de `validar-programa-forma!`

**Especificación.**

- **Tipo:** `validar-programa-forma! : Programa -> Programa`
- **Pre-condición:** Programa analizado por SLLGEN.
- **Post-condición:** Conserva el árbol si cada declaración tiene campos y el cuerpo respeta las cardinalidades.

**Código.**

```racket
(define validar-programa-forma!
  (lambda (pgm)
    (cases programa pgm
      (un-programa (declaraciones cuerpo)
        (begin
          (for-each
           (lambda (declaracion)
             (cases decl-registro declaracion
               (decl-reg (nombre campos tipos)
                 (if (null? campos)
                     (eopl:error 'scan&parse "record ~s requiere al menos un campo" nombre)
                     #t))))
           declaraciones)
          (validar-expresion! cuerpo)
          pgm)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Sin declaraciones basta validar el cuerpo.
- **Casos restantes.** Cada declaración vacía causa error. Si todas pasan, la validación recursiva del cuerpo cubre también los constructores new. La última expresión devuelve el programa recibido.
- **Terminación.** Se inspeccionan finitas declaraciones y un árbol finito.

**Conclusión:** `validar-programa-forma!` satisface la postcondición bajo la precondición indicada.

---

### 2.22 Corrección de `scan&parse`

**Especificación.**

- **Tipo:** `scan&parse : Texto -> Programa`
- **Pre-condición:** Texto fuente finito.
- **Post-condición:** Acepta las producciones de TxLang-UV con sus cardinalidades y devuelve el AST correspondiente.

**Código.**

```racket
(define scan&parse
  (lambda (texto)
    (validar-programa-forma! (scan&parse/sllgen texto))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Un error léxico o gramatical impide pasar a la validación.
- **Casos restantes.** Si SLLGEN produce un árbol, la comprobación de forma elimina los casos vacíos que admite la gramática auxiliar. El árbol aceptado conserva cada constructor y sus hijos.
- **Terminación.** Las dos etapas terminan por consumo de tokens y descenso estructural.

**Conclusión:** `scan&parse` satisface la postcondición bajo la precondición indicada.

---

### 2.23 Corrección de `mostrar-datatypes`

**Especificación.**

- **Tipo:** `mostrar-datatypes : () -> Lista de definiciones`
- **Pre-condición:** Especificaciones del módulo bien formadas.
- **Post-condición:** Enumera los tipos de datos derivados de la gramática.

**Código.**

```racket
(define mostrar-datatypes
  (lambda ()
    (sllgen:list-define-datatypes
     especificacion-lexica
     especificacion-gramatical)))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Cada producción aporta su variante con los campos asociados.
- **Casos restantes.** SLLGEN reúne las variantes del mismo no terminal. Al procesar todas las producciones se cubren programa, declaración, tipo, expresión y primitiva.
- **Terminación.** Se recorren especificaciones finitas sin ejecutar programas.

**Conclusión:** `mostrar-datatypes` satisface la postcondición bajo la precondición indicada.

---

### 2.24 Corrección de `texto-de-cadena`

**Especificación.**

- **Tipo:** `texto-de-cadena : Texto -> Texto`
- **Pre-condición:** Cadena de Racket.
- **Post-condición:** Quita exclusivamente las dos comillas exteriores cuando existen.

**Código.**

```racket
(define texto-de-cadena
  (lambda (s)
    (let ((n (string-length s)))
      (if (and (>= n 2)
               (char=? (string-ref s 0) #\")
               (char=? (string-ref s (- n 1)) #\"))
          (substring s 1 (- n 1))
          s))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Con menos de dos caracteres o sin ambos delimitadores se devuelve la entrada.
- **Casos restantes.** Con ambos extremos entrecomillados, el intervalo desde el índice uno hasta el último índice excluido contiene exactamente el interior, incluso si está vacío.
- **Terminación.** Se inspeccionan dos extremos y se copia un intervalo finito.

**Conclusión:** `texto-de-cadena` satisface la postcondición bajo la precondición indicada.

---

### 2.25 Corrección de `caracter-de-token`

**Especificación.**

- **Tipo:** `caracter-de-token : Texto -> Char`
- **Pre-condición:** Token válido de carácter o representación interna no vacía.
- **Post-condición:** Recupera el carácter representado.

**Código.**

```racket
(define caracter-de-token
  (lambda (s)
    (if (and (= (string-length s) 3)
             (char=? (string-ref s 0) #\'))
        (string-ref s 1)
        (string-ref s 0))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si el token de tres posiciones empieza por comilla simple se elige la posición central.
- **Casos restantes.** En la representación sin delimitadores el dato ocupa la primera posición, que se obtiene directamente.
- **Terminación.** Solo se consulta la longitud y posiciones fijas.

**Conclusión:** `caracter-de-token` satisface la postcondición bajo la precondición indicada.

---

### 2.26 Corrección de `unir-con`

**Especificación.**

- **Tipo:** `unir-con : Lista(Texto) × Texto -> Texto`
- **Pre-condición:** Lista finita.
- **Post-condición:** Intercala el separador exactamente entre elementos contiguos.

**Código.**

```racket
(define unir-con
  (lambda (lista separador)
    (cond
      ((null? lista) "")
      ((null? (cdr lista)) (car lista))
      (else
       (string-append
        (car lista)
        separador
        (unir-con (cdr lista) separador))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** La lista vacía produce el texto vacío y una lista unitaria produce su único texto.
- **Paso inductivo.** Con dos o más elementos se escribe la cabeza y un separador. La cola ya contiene por inducción las separaciones restantes, sin separador final.
- **Terminación.** La longitud disminuye en uno.

**Conclusión:** `unir-con` satisface la postcondición bajo la precondición indicada.

---

### 2.27 Corrección de `unparse`

**Especificación.**

- **Tipo:** `unparse : Programa -> Texto`
- **Pre-condición:** AST aceptado por el parser con literales de representación finita.
- **Post-condición:** El texto reconstruido satisface $\operatorname{scan\&parse}(\operatorname{unparse}(a))=a$.

**Código.**

```racket
(define unparse
  (lambda (pgm)
    (cases programa pgm
      (un-programa (decls cuerpo)
        (unir-con
         (append
          (map unparse-decl-registro decls)
          (list (unparse-expresion cuerpo)))
         "\n")))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Sin declaraciones se imprime únicamente la expresión principal.
- **Casos restantes.** Cada declaración se reconstruye con sus tipos en orden. Se añade el cuerpo y se separan las partes con saltos de línea, que el analizador trata como espacios. La inducción sobre cada subárbol recupera los mismos hijos.
- **Terminación.** La lista de declaraciones es finita y cada impresión desciende por el árbol.

**Conclusión:** `unparse` satisface la postcondición bajo la precondición indicada.

---

### 2.28 Corrección de `unparse-decl-registro`

**Especificación.**

- **Tipo:** `unparse-decl-registro : Declaración -> Texto`
- **Pre-condición:** Campos y tipos paralelos, no vacíos.
- **Post-condición:** Reconstruye la declaración record con su nombre y campos.

**Código.**

```racket
(define unparse-decl-registro
  (lambda (decl)
    (cases decl-registro decl
      (decl-reg (nombre campos tipos)
        (string-append
         "record "
         (symbol->string nombre)
         " { "
         (unparse-parametros campos tipos)
         " }")))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Con un campo se obtiene un único par nombre y tipo entre llaves.
- **Casos restantes.** Los pares restantes se añaden en orden separados por comas. El prefijo record y las llaves delimitan inequívocamente la producción.
- **Terminación.** La lista es finita y cada tipo tiene tamaño finito.

**Conclusión:** `unparse-decl-registro` satisface la postcondición bajo la precondición indicada.

---

### 2.29 Corrección de `unparse-tipo`

**Especificación.**

- **Tipo:** `unparse-tipo : Tipo -> Texto`
- **Pre-condición:** Tipo sintáctico del programa.
- **Post-condición:** Produce la sintaxis concreta del mismo tipo.

**Código.**

```racket
(define unparse-tipo
  (lambda (t)
    (cases tipo t
      (int-tipo () "int")
      (float-tipo () "float")
      (bool-tipo () "bool")
      (string-tipo () "string")
      (char-tipo () "char")
      (unit-tipo () "unit")
      (ref-tipo (t1)
        (string-append "ref(" (unparse-tipo t1) ")"))
      (proc-tipo (args ret)
        (string-append
         "("
         (unir-con (map unparse-tipo args) ", ")
         " -> "
         (unparse-tipo ret)
         ")"))
      (registro-tipo (nombre)
        (symbol->string nombre)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Los tipos básicos y los nombres de registro se imprimen con su denominación.
- **Paso inductivo.** Una referencia rodea su subtipo con ref y paréntesis. Un procedimiento imprime los argumentos en orden, la flecha y el retorno. La hipótesis sobre los componentes recupera la firma incluso sin parámetros.
- **Terminación.** Cada llamada recursiva usa un subtipo propio.

**Conclusión:** `unparse-tipo` satisface la postcondición bajo la precondición indicada.

---

### 2.30 Corrección de `unparse-parametros`

**Especificación.**

- **Tipo:** `unparse-parametros : Lista(Id) × Lista(Tipo) -> Texto`
- **Pre-condición:** Listas de igual longitud.
- **Post-condición:** Imprime los pares de identificador y tipo en orden.

**Código.**

```racket
(define unparse-parametros
  (lambda (ids tipos)
    (unir-con
     (map
      (lambda (id t)
        (string-append
         (symbol->string id)
         ": "
         (unparse-tipo t)))
      ids
      tipos)
     ", ")))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Sin parámetros la unión resulta vacía.
- **Casos restantes.** El recorrido empareja el identificador y el tipo del mismo índice con dos puntos. La unión separa los pares con comas sin alterar sus posiciones.
- **Terminación.** El número de pares y el tamaño de cada tipo son finitos.

**Conclusión:** `unparse-parametros` satisface la postcondición bajo la precondición indicada.

---

### 2.31 Corrección de `unparse-ligaduras`

**Especificación.**

- **Tipo:** `unparse-ligaduras : Lista(Id) × Lista(Exp) -> Texto`
- **Pre-condición:** Listas paralelas del mismo tamaño.
- **Post-condición:** Reconstruye las asignaciones sintácticas de let o new.

**Código.**

```racket
(define unparse-ligaduras
  (lambda (ids exps)
    (unir-con
     (map
      (lambda (id e)
        (string-append
         (symbol->string id)
         " = "
         (unparse-expresion e)))
      ids
      exps)
     ", ")))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Una pareja produce el nombre, el signo igual y la expresión reconstruida.
- **Casos restantes.** El recorrido simultáneo conserva los índices, y la unión con comas separa las parejas. Por inducción cada lado derecho conserva su árbol.
- **Terminación.** El recorrido consume parejas y las expresiones son subárboles propios.

**Conclusión:** `unparse-ligaduras` satisface la postcondición bajo la precondición indicada.

---

### 2.32 Corrección de `unparse-primitiva`

**Especificación.**

- **Tipo:** `unparse-primitiva : Primitiva -> Texto`
- **Pre-condición:** Variante de primitiva válida.
- **Post-condición:** Recupera el lexema original del operador.

**Código.**

```racket
(define unparse-primitiva
  (lambda (prim)
    (cases primitiva prim
      (suma-prim () "+")
      (resta-prim () "-")
      (mult-prim () "*")
      (div-prim () "/")
      (mod-prim () "%")
      (mayor-prim () ">")
      (menor-prim () "<")
      (mayor-igual-prim () ">=")
      (menor-igual-prim () "<=")
      (igual-prim () "==")
      (diferente-prim () "!=")
      (and-prim () "and")
      (or-prim () "or")
      (not-prim () "not")
      (concat-prim () "concat")
      (length-prim () "length")
      (to-string-prim () "to-string")
      (to-number-prim () "to-number")
      (print-prim () "print"))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Los constructores aritméticos y relacionales seleccionan sus símbolos respectivos.
- **Casos restantes.** Los lógicos, de cadenas, de conversión y de salida seleccionan las palabras reservadas de su producción. Cada variante tiene un único lexema.
- **Terminación.** La selección tiene 19 casos sin llamadas recursivas.

**Conclusión:** `unparse-primitiva` satisface la postcondición bajo la precondición indicada.

---

### 2.33 Corrección de `decimal-flotante`

**Especificación.**

- **Tipo:** `decimal-flotante : Float -> Texto`
- **Pre-condición:** Flotante finito representable por el lenguaje.
- **Post-condición:** Expresa el número en notación decimal sin exponente.

**Código.**

```racket
(define decimal-flotante
  (lambda (n)
    (let* ((texto (number->string n))
           (fin (string-length texto)))
      (let buscar ((i 0))
        (cond
          ((= i fin) texto)
          ((char=? (string-ref texto i) #\e)
           (let* ((inicio (if (negative? n) 1 0))
                  (exponente (string->number (substring texto (+ i 1) fin)))
                  (punto (+ 1 exponente))
                  (digitos (string-append
                            (substring texto inicio (+ inicio 1))
                            (substring texto (min i (+ inicio 2)) i)))
                  (largo (string-length digitos)))
             (string-append
              (substring texto 0 inicio)
              (cond
                ((<= punto 0)
                 (string-append "0." (make-string (- punto) #\0) digitos))
                ((>= punto largo)
                 (string-append digitos (make-string (- punto largo) #\0) ".0"))
                (else (string-append (substring digitos 0 punto) "."
                                     (substring digitos punto largo)))))))
          (else (buscar (+ i 1))))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si no aparece exponente, se conserva la representación decimal.
- **Casos restantes.** Con exponente se retira el punto de la mantisa y se coloca tras $1+e$ dígitos. Si la posición cae fuera se agregan ceros a izquierda o derecha. Así se conserva el valor posicional y el signo, con parte decimal explícita.
- **Terminación.** El índice avanza hasta el exponente o el fin del texto y los rellenos tienen longitud finita.

**Conclusión:** `decimal-flotante` satisface la postcondición bajo la precondición indicada.

---

### 2.34 Corrección de `unparse-expresion`

**Especificación.**

- **Tipo:** `unparse-expresion : Exp -> Texto`
- **Pre-condición:** Expresión obtenida del parser con literales finitos.
- **Post-condición:** Reconstruye una expresión cuyo análisis recupera los mismos constructores.

**Código.**

```racket
(define unparse-expresion
  (lambda (exp)
    (cases expresion exp

      ;; Literales
      (lit-exp (n)
        (number->string n))

      (flot-exp (n)
        (decimal-flotante n))

      (cadena-exp (c)
        (string-append "\"" (texto-de-cadena c) "\""))

      (car-exp (c)
        (string-append "'" (string (caracter-de-token c)) "'"))

      (true-exp () "true")
      (false-exp () "false")
      (unit-exp () "unit")

      ;; Variables
      (var-exp (id)
        (symbol->string id))

      ;; Let
      (let-exp (ids exps cuerpo)
        (string-append
         "let "
         (unparse-ligaduras ids exps)
         " in "
         (unparse-expresion cuerpo)
         " end"))

      ;; Referencias
      (ref-exp (e)
        (string-append
         "ref("
         (unparse-expresion e)
         ")"))

      (deref-exp (e)
        (string-append
         "deref("
         (unparse-expresion e)
         ")"))

      ;; Asignacion
      (set-exp (e1 e2)
        (string-append
         "set "
         (unparse-expresion e1)
         " := "
         (unparse-expresion e2)))

      ;; Secuencia
      (begin-exp (primera resto)
        (string-append
         "begin "
         (unir-con
          (map unparse-expresion (cons primera resto))
          "; ")
         " end"))

      ;; Condicional
      (if-exp (prueba rama-then elif-pruebas elif-ramas rama-else)
        (string-append
         "if "
         (unparse-expresion prueba)
         " then "
         (unparse-expresion rama-then)

         (apply string-append
                (map
                 (lambda (p r)
                   (string-append
                    " elif "
                    (unparse-expresion p)
                    " then "
                    (unparse-expresion r)))
                 elif-pruebas
                 elif-ramas))

         " else "
         (unparse-expresion rama-else)
         " end"))

      ;; Ciclo while
      (while-exp (prueba cuerpo)
        (string-append
         "while "
         (unparse-expresion prueba)
         " do "
         (unparse-expresion cuerpo)
         " end"))

      ;; Primitivas
      (prim-exp (prim args)
        (string-append
         (unparse-primitiva prim)
         "("
         (unir-con (map unparse-expresion args) ", ")
         ")"))

      ;; Procedimientos
      (proc-exp (ids tipos cuerpo)
        (string-append
         "proc ("
         (unparse-parametros ids tipos)
         ") "
         (unparse-expresion cuerpo)
         " end"))

      ;; Aplicacion
      (apply-exp (rator rands)
        (string-append
         "apply "
         (unparse-expresion rator)
         " ("
         (unir-con (map unparse-expresion rands) ", ")
         ")"))

      ;; Recursion
      (letrec-exp (tipos-ret nombres ids-lista tipos-lista cuerpos cuerpo)
        (string-append
         "letrec "
         (unir-con
          (map
           (lambda (t nombre ids tipos c)
             (string-append
              (unparse-tipo t)
              " "
              (symbol->string nombre)
              " ("
              (unparse-parametros ids tipos)
              ") = "
              (unparse-expresion c)))
           tipos-ret
           nombres
           ids-lista
           tipos-lista
           cuerpos)
          " ")
         " in "
         (unparse-expresion cuerpo)
         " end"))

      ;; Transacciones (segunda entrega)
      (atomic-exp (cuerpo m manejador)
        (string-append
         "atomic "
         (unparse-expresion cuerpo)
         " onfail ("
         (symbol->string m)
         ") "
         (unparse-expresion manejador)
         " end"))

      (abort-exp (e)
        (string-append
         "abort("
         (unparse-expresion e)
         ")"))

      ;; Registros (segunda entrega)
      (new-exp (nombre campos exps)
        (string-append
         "new "
         (symbol->string nombre)
         " { "
         (unparse-ligaduras campos exps)
         " }"))

      (field-exp (e campo)
        (string-append
         "field("
         (unparse-expresion e)
         ", "
         (symbol->string campo)
         ")")))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Literales y variables conservan sus tokens o una escritura numérica equivalente.
- **Paso inductivo.** Para let, proc y letrec se reponen ligaduras, firmas y cuerpos. En begin, if y while los delimitadores distinguen las ramas y el orden. Primitivas, referencias, aplicación y registros conservan operandos y nombres. En atomic se reponen cuerpo, identificador y manejador, y en abort el argumento. Por inducción, al analizar cada hijo se obtiene el subárbol original.
- **Terminación.** Cada recorrido recursivo usa un hijo propio o una lista finita de hijos.

**Conclusión:** `unparse-expresion` satisface la postcondición bajo la precondición indicada.

---

### 2.35 Corrección de `extender-amb`

**Especificación.**

- **Tipo:** `extender-amb : Lista(Id) × Lista(Valor) × Amb -> Amb`
- **Pre-condición:** Ambiente válido y listas finitas.
- **Post-condición:** Añade un marco de ligaduras paralelas o rechaza longitudes diferentes.

**Código.**

```racket
(define extender-amb
  (lambda (ids vals amb)
    (if (= (length ids) (length vals))
        (amb-extendido ids vals amb)
        (eopl:error 'extender-amb
                    "la cantidad de identificadores y valores no coincide"))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Con tamaños distintos quedaría un nombre o valor sin pareja y se señala error.
- **Casos restantes.** Con tamaños iguales, el nuevo marco conserva ambas listas y el ambiente anterior. La búsqueda por índice recupera el valor correspondiente antes de consultar al padre.
- **Terminación.** Se cuentan dos listas finitas y se construye un marco.

**Conclusión:** `extender-amb` satisface la postcondición bajo la precondición indicada.

---

### 2.36 Corrección de `extender-amb-rec`

**Especificación.**

- **Tipo:** `extender-amb-rec : Lista(Id) × Lista(Lista(Id)) × Lista(Exp) × Amb -> Amb`
- **Pre-condición:** Ambiente válido y listas finitas.
- **Post-condición:** Instala las funciones de un letrec en un mismo marco.

**Código.**

```racket
(define extender-amb-rec
  (lambda (nombres ids-lista cuerpos amb)
    (if (and (= (length nombres) (length ids-lista))
             (= (length nombres) (length cuerpos)))
        (amb-rec nombres ids-lista cuerpos amb)
        (eopl:error 'extender-amb-rec
                    "las listas de funciones recursivas no coinciden"))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Una diferencia entre cantidades de nombres, parámetros y cuerpos causa error.
- **Casos restantes.** La igualdad de tamaños permite asociar a cada nombre una firma y un cuerpo. La búsqueda crea la clausura sobre este mismo marco, por lo que incluye también las otras funciones.
- **Terminación.** Se comparan tres longitudes sin evaluar los cuerpos.

**Conclusión:** `extender-amb-rec` satisface la postcondición bajo la precondición indicada.

---

### 2.37 Corrección de `inicializar-almacen!`

**Especificación.**

- **Tipo:** `inicializar-almacen! : () -> Efecto`
- **Pre-condición:** Inicio de un programa independiente.
- **Post-condición:** Establece un almacén lógico vacío y sin transacciones.

**Código.**

```racket
(define inicializar-almacen!
  (lambda ()
    (set! almacen (make-vector 10 #f))
    (set! siguiente-posicion 0)
    (set! pila-transacciones '())))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** El vector nuevo tiene diez posiciones físicas libres.
- **Casos restantes.** Al fijar el índice libre en cero ninguna dirección previa es válida. La pila vacía impide reutilizar bitácoras anteriores.
- **Terminación.** El vector inicial tiene tamaño fijo y se realizan tres asignaciones.

**Conclusión:** `inicializar-almacen!` satisface la postcondición bajo la precondición indicada.

---

### 2.38 Corrección de `aumentar-capacidad!`

**Especificación.**

- **Tipo:** `aumentar-capacidad! : () -> Efecto`
- **Pre-condición:** Vector de capacidad positiva N y tamaño lógico a lo sumo N.
- **Post-condición:** Duplica la capacidad conservando las celdas y sus direcciones.

**Código.**

```racket
(define aumentar-capacidad!
  (lambda ()
    (let* ((capacidad-actual (vector-length almacen))
           (nueva-capacidad (* capacidad-actual 2))
           (nuevo-almacen (make-vector nueva-capacidad #f)))

      (letrec
          ((copiar
            (lambda (posicion)
              (if (< posicion capacidad-actual)
                  (begin
                    (vector-set!
                     nuevo-almacen
                     posicion
                     (vector-ref almacen posicion))
                    (copiar (+ posicion 1)))
                  #t))))

        (copiar 0))

      (set! almacen nuevo-almacen))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Antes de copiar el prefijo de longitud cero coincide en ambos vectores.
- **Paso inductivo.** Si coinciden las primeras i posiciones, copiar la posición i extiende la igualdad hasta i más uno. Al llegar a N se sustituye el vector sin cambiar el índice libre.
- **Terminación.** La diferencia entre N y el cursor disminuye en cada paso.

**Conclusión:** `aumentar-capacidad!` satisface la postcondición bajo la precondición indicada.

---

### 2.39 Corrección de `nuevo-ref`

**Especificación.**

- **Tipo:** `nuevo-ref : Valor -> Posición`
- **Pre-condición:** Almacén inicializado con n celdas ocupadas.
- **Post-condición:** Devuelve $n$, guarda el valor en esa nueva dirección y deja $n+1$ celdas ocupadas.

**Código.**

```racket
(define nuevo-ref
  (lambda (valor)
    (if (= siguiente-posicion (vector-length almacen))
        (aumentar-capacidad!)
        #t)

    (let ((posicion siguiente-posicion))
      (vector-set! almacen posicion valor)
      (set! siguiente-posicion (+ siguiente-posicion 1))
      posicion)))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si el vector está lleno se amplía preservando el prefijo. Si tiene espacio se conserva.
- **Casos restantes.** En ambos casos n queda disponible. Escribir allí respeta todas las posiciones menores y avanzar el índice impide que la siguiente reserva reutilice la misma celda.
- **Terminación.** A lo sumo se copia un vector finito y se escribe una posición.

**Conclusión:** `nuevo-ref` satisface la postcondición bajo la precondición indicada.

---

### 2.40 Corrección de `obtener-ref`

**Especificación.**

- **Tipo:** `obtener-ref : Posición -> Valor`
- **Pre-condición:** Posición entera exacta y almacén inicializado.
- **Post-condición:** Lee el contenido de una dirección válida sin cambiar el estado.

**Código.**

```racket
(define obtener-ref
  (lambda (posicion)
    (if (and (integer? posicion)
             (>= posicion 0)
             (< posicion siguiente-posicion))
        (vector-ref almacen posicion)
        (eopl:error
         'obtener-ref
         "Referencia invalida: ~s"
         posicion))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Un índice negativo o al menos igual al tamaño lógico provoca error.
- **Casos restantes.** En el intervalo ocupado el índice coincide con la dirección física. La lectura muestra el último valor escrito, incluso dentro de una transacción.
- **Terminación.** La comprobación de rango y la lectura son directas.

**Conclusión:** `obtener-ref` satisface la postcondición bajo la precondición indicada.

---

### 2.41 Corrección de `cantidad-referencias`

**Especificación.**

- **Tipo:** `cantidad-referencias : () -> Natural`
- **Pre-condición:** El prefijo ocupado termina en la siguiente posición libre.
- **Post-condición:** Devuelve el tamaño lógico del almacén.

**Código.**

```racket
(define cantidad-referencias
  (lambda ()
    siguiente-posicion))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Sin reservas el índice libre es cero.
- **Casos restantes.** Tras reservar o revertir, las posiciones válidas son las anteriores al índice libre. Contarlas equivale a leer ese índice.
- **Terminación.** Solo se lee una variable.

**Conclusión:** `cantidad-referencias` satisface la postcondición bajo la precondición indicada.

---

### 2.42 Corrección de `en-transaccion?`

**Especificación.**

- **Tipo:** `en-transaccion? : () -> Bool`
- **Pre-condición:** Pila de marcos bien formada.
- **Post-condición:** Indica si existe un bloque abierto.

**Código.**

```racket
(define en-transaccion?
  (lambda ()
    (not (null? pila-transacciones))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La pila vacía satisface null? y su negación es falsa.
- **Casos restantes.** Una pila con cabeza contiene el marco activo y la negación es verdadera.
- **Terminación.** La consulta de vacío no recorre la pila.

**Conclusión:** `en-transaccion?` satisface la postcondición bajo la precondición indicada.

---

### 2.43 Corrección de `profundidad-transacciones`

**Especificación.**

- **Tipo:** `profundidad-transacciones : () -> Natural`
- **Pre-condición:** Pila finita.
- **Post-condición:** Cuenta los marcos abiertos.

**Código.**

```racket
(define profundidad-transacciones
  (lambda ()
    (length pila-transacciones)))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La longitud de la pila vacía es cero.
- **Casos restantes.** Cada apertura añade una cabeza y cada cierre la quita. La longitud coincide así con el número de aperturas aún sin cerrar.
- **Terminación.** La longitud recorre una pila finita.

**Conclusión:** `profundidad-transacciones` satisface la postcondición bajo la precondición indicada.

---

### 2.44 Corrección de `posicion-registrada?`

**Especificación.**

- **Tipo:** `posicion-registrada? : Posición × Bitácora -> Bool`
- **Pre-condición:** Lista finita de pares de posición y valor.
- **Post-condición:** Determina si el diario contiene la posición.

**Código.**

```racket
(define posicion-registrada?
  (lambda (posicion bitacora)
    (cond
      ((null? bitacora) #f)
      ((= (car (car bitacora)) posicion) #t)
      (else (posicion-registrada? posicion (cdr bitacora))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** El diario vacío devuelve falso.
- **Paso inductivo.** Si la clave inicial coincide hay testigo. Si difiere, existe una entrada buscada exactamente cuando está en la cola.
- **Terminación.** Se excluye un par por llamada.

**Conclusión:** `posicion-registrada?` satisface la postcondición bajo la precondición indicada.

---

### 2.45 Corrección de `abrir-transaccion!`

**Especificación.**

- **Tipo:** `abrir-transaccion! : () -> Efecto`
- **Pre-condición:** El tamaño lógico y la pila son válidos.
- **Post-condición:** Añade una cima con límite n y bitácora vacía.

**Código.**

```racket
(define abrir-transaccion!
  (lambda ()
    (set! pila-transacciones
          (cons (una-transaccion siguiente-posicion '())
                pila-transacciones))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** En ausencia de padre se obtiene un único marco sin escrituras.
- **Casos restantes.** Con padre, cons deja intacta la pila anterior. Toda posición previa queda por debajo del nuevo límite y las reservas futuras quedan fuera del prefijo que se restaurará.
- **Terminación.** Se lee un índice y se añade un marco.

**Conclusión:** `abrir-transaccion!` satisface la postcondición bajo la precondición indicada.

---

### 2.46 Corrección de `sacar-transaccion!`

**Especificación.**

- **Tipo:** `sacar-transaccion! : Símbolo -> Marco`
- **Pre-condición:** Pila finita y nombre de la operación.
- **Post-condición:** Extrae y devuelve la cima o señala que no hay transacción.

**Código.**

```racket
(define sacar-transaccion!
  (lambda (quien)
    (if (en-transaccion?)
        (let ((cima (car pila-transacciones)))
          (set! pila-transacciones (cdr pila-transacciones))
          cima)
        (eopl:error quien "No hay ninguna transaccion abierta"))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La pila vacía se rechaza antes de leer la cabeza.
- **Casos restantes.** En una pila no vacía se guarda la cabeza y se instala la cola. Se devuelve el marco guardado, con los antecesores aún en orden.
- **Terminación.** Se ejecuta una sola extracción.

**Conclusión:** `sacar-transaccion!` satisface la postcondición bajo la precondición indicada.

---

### 2.47 Corrección de `confirmar-transaccion!`

**Especificación.**

- **Tipo:** `confirmar-transaccion! : () -> Efecto`
- **Pre-condición:** Una transacción abierta con bitácora válida.
- **Post-condición:** Cierra la cima conservando las escrituras y la posibilidad de revertir el padre.

**Código.**

```racket
(define confirmar-transaccion!
  (lambda ()
    (cases transaccion (sacar-transaccion! 'confirmar-transaccion!)
      (una-transaccion (limite bitacora-hija)
        (if (en-transaccion?)
            (cases transaccion (car pila-transacciones)
              (una-transaccion (limite-padre bitacora-padre)
                (set! pila-transacciones
                      (cons (una-transaccion
                             limite-padre
                             (heredar-bitacora (reverse bitacora-hija)
                                               limite-padre
                                               bitacora-padre))
                            (cdr pila-transacciones)))))
            #t)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si se extrajo el único marco no hay antecesor que deba conservar el historial.
- **Casos restantes.** Con padre, invertir la bitácora de la hija y anteponer las entradas elegibles mantiene el orden inverso de primera escritura. Por 2.8 se conserva el valor más antiguo y se excluyen celdas nuevas del padre. Ninguna rama escribe el vector.
- **Terminación.** La extracción es directa y la inversión y herencia recorren listas finitas.

**Conclusión:** `confirmar-transaccion!` satisface la postcondición bajo la precondición indicada.

---

### 2.48 Corrección de `expval->campo`

**Especificación.**

- **Tipo:** `expval->campo : Valor × Id -> Valor`
- **Pre-condición:** En cada registro los nombres son únicos y corresponden a sus valores.
- **Post-condición:** Obtiene el valor asociado al nombre sin copiar ni desreferenciar celdas.

**Código.**

```racket
(define expval->campo
  (lambda (valor campo)
    (cases expval valor
      (registro-val (nombre campos valores)
        (let buscar ((ids campos) (vs valores))
          (cond
            ((null? ids)
             (eopl:error 'field "El campo ~s no existe en ~s" campo nombre))
            ((eqv? campo (car ids)) (car vs))
            (else (buscar (cdr ids) (cdr vs))))))
      (else (eopl:error 'field "Se esperaba un registro, se recibio ~s" valor)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Una variante distinta de registro o el agotamiento de los nombres produce error.
- **Paso inductivo.** Si coincide la cabeza se devuelve el valor paralelo. En otro caso descartar ambas cabezas preserva las parejas restantes. Por inducción se recupera el mismo campo en cualquier orden de construcción.
- **Terminación.** Cada paso elimina un identificador.

**Conclusión:** `expval->campo` satisface la postcondición bajo la precondición indicada.

---

### 2.49 Corrección de `campos->texto`

**Especificación.**

- **Tipo:** `campos->texto : Lista(Id) × Lista(Valor) -> Texto`
- **Pre-condición:** Listas paralelas de un registro finito.
- **Post-condición:** Imprime cada campo con su valor en el orden recibido.

**Código.**

```racket
(define campos->texto
  (lambda (campos valores)
    (if (null? campos)
        ""
        (string-append (symbol->string (car campos)) " = "
                       (expval->texto (car valores))
                       (if (null? (cdr campos)) "" ", ")
                       (campos->texto (cdr campos) (cdr valores))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin campos se devuelve texto vacío.
- **Paso inductivo.** Se imprime la primera pareja. Solo si queda otra se inserta una coma. La hipótesis sobre las colas emparejadas garantiza el resto de la representación.
- **Terminación.** Disminuye la lista y cada registro anidado es un subvalor propio.

**Conclusión:** `campos->texto` satisface la postcondición bajo la precondición indicada.

---

### 2.50 Corrección de `expval->texto`

**Especificación.**

- **Tipo:** `expval->texto : Valor -> Texto`
- **Pre-condición:** Valor expresado de estructura finita.
- **Post-condición:** Da la representación externa del valor usada por correr, print y to-string.

**Código.**

```racket
(define expval->texto
  (lambda (valor)
    (cases expval valor

      (num-val (numero)
        (number->string numero))

      (bool-val (booleano)
        (if booleano "true" "false"))

      (string-val (cadena)
        cadena)

      (char-val (caracter)
        (string caracter))

      (proc-val (parametros cuerpo ambiente)
        "<procedimiento>")

      (registro-val (nombre campos valores)
        (string-append (symbol->string nombre) " {"
                       (campos->texto campos valores) "}"))

      (ref-val (posicion)
        (string-append
         "<referencia:"
         (number->string posicion)
         ">"))

      (unit-val ()
        "unit"))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Números, booleanos, cadenas, caracteres y unit se traducen según su variante.
- **Paso inductivo.** Una referencia muestra la dirección y una clausura su etiqueta. Un registro añade el nombre y las llaves al texto de sus campos. Las referencias nunca se siguen, aun si apuntan al registro.
- **Terminación.** Solo se desciende recursivamente por los campos de subregistros finitos.

**Conclusión:** `expval->texto` satisface la postcondición bajo la precondición indicada.

---

### 2.51 Corrección de `aplicar-proc`

**Especificación.**

- **Tipo:** `aplicar-proc : Valor × Lista(Valor) -> Valor`
- **Pre-condición:** Argumentos ya evaluados y clausuras con ambiente válido.
- **Post-condición:** Evalúa el cuerpo en el ambiente capturado extendido con los parámetros.

**Código.**

```racket
(define aplicar-proc
  (lambda (funcion argumentos)
    (cases expval funcion
      (proc-val (parametros cuerpo amb-clausura)
        (if (= (length parametros) (length argumentos))
            (value-of
             cuerpo
             (extender-amb parametros argumentos amb-clausura))
            (eopl:error
             'apply
             "Cantidad incorrecta de argumentos. Esperados: ~s; recibidos: ~s"
             (length parametros)
             (length argumentos))))

      (else
       (eopl:error
        'apply
        "Se esperaba un procedimiento, se recibio: ~s"
        funcion)))))
```

**Estrategia de demostración:** análisis de las evaluaciones finitas y de las salidas del control normal.

**Demostración.**

- **Primer caso.** Un operador ajeno a proc-val o una aridad diferente detiene la llamada con error.
- **Casos restantes.** Con aridad correcta, cada parámetro ocupa el índice de su argumento. El ambiente padre es el de definición, así que las variables libres mantienen el alcance léxico. Una referencia conserva su posición. La evaluación del cuerpo da el resultado de la llamada.
- **Terminación.** La preparación es finita. El retorno depende del cuerpo y, si hay recursión, de una cota decreciente para las llamadas.

**Conclusión:** `aplicar-proc` satisface la postcondición bajo la precondición indicada.

---

### 2.52 Corrección de `verificar-aridad`

**Especificación.**

- **Tipo:** `verificar-aridad : Símbolo × Lista(Valor) × Natural -> Bool`
- **Pre-condición:** Lista finita y aridad esperada.
- **Post-condición:** Acepta exactamente el número de argumentos exigido en ejecución.

**Código.**

```racket
(define verificar-aridad
  (lambda (nombre argumentos cantidad)
    (if (= (length argumentos) cantidad)
        #t
        (eopl:error
         nombre
         "Se esperaban ~s argumentos y llegaron ~s"
         cantidad
         (length argumentos)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La igualdad entre longitud y cantidad devuelve verdadero.
- **Casos restantes.** Si sobran o faltan argumentos se informa el nombre y ambas cantidades antes de acceder a posiciones inexistentes.
- **Terminación.** Se calcula la longitud de una lista finita.

**Conclusión:** `verificar-aridad` satisface la postcondición bajo la precondición indicada.

---

### 2.53 Corrección de `comparar`

**Especificación.**

- **Tipo:** `comparar : Símbolo × Operación × Lista(Valor) -> Valor`
- **Pre-condición:** Operación relacional sobre números.
- **Post-condición:** Devuelve el booleano de la comparación ordenada de los dos operandos.

**Código.**

```racket
(define comparar
  (lambda (nombre operacion argumentos)
    (begin
      (verificar-aridad nombre argumentos 2)

      (let ((a (expval->num (car argumentos)))
            (b (expval->num (cadr argumentos))))

        (bool-val (operacion a b))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La verificación de aridad y los extractores rechazan una cantidad o variante incorrecta.
- **Casos restantes.** Con dos números se aplica la relación al primero y al segundo en ese orden. El constructor booleano conserva el resultado, incluida la igualdad en las comparaciones no estrictas.
- **Terminación.** La comprobación y las dos extracciones son finitas.

**Conclusión:** `comparar` satisface la postcondición bajo la precondición indicada.

---

### 2.54 Corrección de `valores-iguales?`

**Especificación.**

- **Tipo:** `valores-iguales? : Valor × Valor -> Bool`
- **Pre-condición:** Valores bien tipados con registros completos y finitos.
- **Post-condición:** Decide la igualdad definida por el lenguaje.

**Código.**

```racket
(define valores-iguales?
  (lambda (a b)
    (cases expval a

      (num-val (n)
        (cases expval b
          (num-val (m) (= n m))
          (else #f)))

      (bool-val (n)
        (cases expval b
          (bool-val (m) (eq? n m))
          (else #f)))

      (string-val (n)
        (cases expval b
          (string-val (m) (string=? n m))
          (else #f)))

      (char-val (n)
        (cases expval b
          (char-val (m) (char=? n m))
          (else #f)))

      (ref-val (n)
        (cases expval b
          (ref-val (m) (= n m))
          (else #f)))

      (unit-val ()
        (cases expval b
          (unit-val () #t)
          (else #f)))

      ;; Igualdad de registros
      (registro-val (nombre campos valores)
        (cases expval b
          (registro-val (otro-nombre otros-campos otros-valores)
            (and (eqv? nombre otro-nombre)
                 (let comparar ((ids campos) (vs valores))
                   (or (null? ids)
                       (and (valores-iguales? (car vs) (expval->campo b (car ids)))
                            (comparar (cdr ids) (cdr vs)))))))
          (else #f)))

      (proc-val (p c e)
        #f))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Los datos simples se comparan por contenido, las referencias por posición y unit consigo mismo. Las clausuras nunca se consideran iguales.
- **Paso inductivo.** Para registros de igual nombre, cada valor se compara con el campo del mismo nombre del otro registro. Por inducción sobre los campos, el resultado es verdadero si todas las parejas lo son. Un nombre distinto o variantes diferentes dan falso.
- **Terminación.** Disminuyen los campos por visitar y el tamaño de los subvalores. No se recorren ambientes ni celdas.

**Conclusión:** `valores-iguales?` satisface la postcondición bajo la precondición indicada.

---

### 2.55 Corrección de `igualdad`

**Especificación.**

- **Tipo:** `igualdad : Lista(Valor) × Bool -> Valor`
- **Pre-condición:** Argumentos comparables y bandera de negación.
- **Post-condición:** Devuelve el resultado de igualdad o su negación como bool-val.

**Código.**

```racket
(define igualdad
  (lambda (argumentos negar?)
    (begin
      (verificar-aridad 'igualdad argumentos 2)

      (let ((resultado
             (valores-iguales?
              (car argumentos)
              (cadr argumentos))))

        (bool-val
         (if negar?
             (not resultado)
             resultado))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La aridad incorrecta detiene el cálculo.
- **Casos restantes.** Con dos argumentos se calcula una sola comparación. La bandera falsa conserva ese resultado y la verdadera lo invierte, como exige la desigualdad.
- **Terminación.** Se efectúa una comparación finita de valores.

**Conclusión:** `igualdad` satisface la postcondición bajo la precondición indicada.

---

### 2.56 Corrección de `aplicar-primitiva`

**Especificación.**

- **Tipo:** `aplicar-primitiva : Primitiva × Lista(Valor) -> Valor`
- **Pre-condición:** Argumentos evaluados según la firma del operador.
- **Post-condición:** Produce el resultado de la primitiva, su efecto de salida o el error de dominio correspondiente.

**Código.**

```racket
(define aplicar-primitiva
  (lambda (operador argumentos)

    (cases primitiva operador

      (suma-prim ()
        (aritmetica '+ + argumentos))

      (resta-prim ()
        (aritmetica '- - argumentos))

      (mult-prim ()
        (aritmetica '* * argumentos))

      (div-prim ()
        (aritmetica '/ / argumentos))

      (mod-prim ()
        (begin
          (verificar-aridad '% argumentos 2)
          (let ((a (expval->num (car argumentos)))
                (b (expval->num (cadr argumentos))))
            (if (or (not (and (integer? a) (exact? a)))
                    (not (and (integer? b) (exact? b))))
                (eopl:error '% "Se requieren enteros")
                (if (= b 0)
                    (eopl:error '% "Division por cero")
                    (num-val (remainder a b)))))))

      (mayor-prim ()
        (comparar '> > argumentos))

      (menor-prim ()
        (comparar '< < argumentos))

      (mayor-igual-prim ()
        (comparar '>= >= argumentos))

      (menor-igual-prim ()
        (comparar '<= <= argumentos))

      (igual-prim ()
        (igualdad argumentos #f))

      (diferente-prim ()
        (igualdad argumentos #t))

      (and-prim ()
        (begin
          (verificar-aridad 'and argumentos 2)
          (bool-val
           (and
            (expval->bool (car argumentos))
            (expval->bool (cadr argumentos))))))

      (or-prim ()
        (begin
          (verificar-aridad 'or argumentos 2)
          (bool-val
           (or
            (expval->bool (car argumentos))
            (expval->bool (cadr argumentos))))))

      (not-prim ()
        (begin
          (verificar-aridad 'not argumentos 1)
          (bool-val
           (not (expval->bool (car argumentos))))))

      (concat-prim ()
        (begin
          (verificar-aridad 'concat argumentos 2)
          (string-val
           (string-append
            (expval->string (car argumentos))
            (expval->string (cadr argumentos))))))

      (length-prim ()
        (begin
          (verificar-aridad 'length argumentos 1)
          (num-val
           (string-length
            (expval->string (car argumentos))))))

      (to-string-prim ()
        (begin
          (verificar-aridad 'to-string argumentos 1)
          (string-val
           (expval->texto (car argumentos)))))

      (to-number-prim ()
        (begin
          (verificar-aridad 'to-number argumentos 1)
          (let ((texto (expval->string (car argumentos))))
            (if (texto-entero? texto)
                (num-val (string->number texto))
                (eopl:error
                 'to-number
                 "Se esperaba el texto de un entero y se encontro ~s"
                 texto)))))

      (print-prim ()
        (begin
          (verificar-aridad 'print argumentos 1)
          (display (expval->texto (car argumentos)))
          (newline)
          (unit-val))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Las cuatro operaciones aritméticas usan 2.5. El resto exige dos enteros exactos y divisor distinto de cero. Las relaciones conservan el orden y la desigualdad invierte la igualdad.
- **Casos restantes.** Las tres operaciones lógicas operan sobre booleanos. La concatenación y la longitud usan el contenido de las cadenas. La conversión a texto representa el valor y la numérica acepta el lenguaje de 2.6. print escribe el texto y un salto de línea antes de devolver unit. Cada rama comprueba la aridad.
- **Terminación.** Los 19 casos consumen datos finitos y no reevalúan argumentos. Se supone que la salida está disponible.

**Conclusión:** `aplicar-primitiva` satisface la postcondición bajo la precondición indicada.

---

### 2.57 Corrección de `inicializar-escapes!`

**Especificación.**

- **Tipo:** `inicializar-escapes! : () -> Efecto`
- **Pre-condición:** Comienzo de la ejecución con pila de transacciones vacía.
- **Post-condición:** Deja la pila de continuaciones vacía.

**Código.**

```racket
(define inicializar-escapes!
  (lambda ()
    (set! pila-escapes '())))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si ya estaba vacía la asignación mantiene su estado.
- **Casos restantes.** Si había continuaciones de una ejecución previa se pierde el acceso a todas ellas, restableciendo la correspondencia con la pila del almacén.
- **Terminación.** Una asignación reemplaza la lista completa.

**Conclusión:** `inicializar-escapes!` satisface la postcondición bajo la precondición indicada.

---

### 2.58 Corrección de `evaluar-atomic`

**Especificación.**

- **Tipo:** `evaluar-atomic : Exp × Id × Exp × Amb -> Valor`
- **Pre-condición:** Pilas sincronizadas y cuerpo y manejador de tipos compatibles.
- **Post-condición:** Devuelve el cuerpo al confirmar o el manejador después de revertir.

**Código.**

```racket
(define evaluar-atomic
  (lambda (cuerpo manejador-id manejador amb)
    (let ((resultado
           (call-with-current-continuation
            (lambda (escape)
              (begin
                (abrir-transaccion!)
                (set! pila-escapes (cons escape pila-escapes))
                (let ((valor (value-of cuerpo amb)))
                  (begin
                    (set! pila-escapes (cdr pila-escapes))
                    (confirmar-transaccion!)
                    (cuerpo-terminado valor))))))))
      (cases resultado-atomic resultado
        (cuerpo-terminado (valor) valor)
        (cuerpo-abortado (mensaje)
          (value-of
           manejador
           (extender-amb (list manejador-id)
                         (list (string-val mensaje))
                         amb)))))))
```

**Estrategia de demostración:** análisis de las evaluaciones finitas y de las salidas del control normal.

**Demostración.**

- **Primer caso.** Al entrar se crean el marco y su escape. Si el cuerpo devuelve un valor, se retira ese escape, se confirma la cima y se extrae el valor de cuerpo-terminado.
- **Casos restantes.** Un aborto transfiere el mensaje mediante cuerpo-abortado tras restaurar el estado de entrada por 3.3. El manejador extiende el ambiente con la cadena. Como la hija ya se cerró, un nuevo aborto alcanza al padre. Un error ordinario no selecciona el manejador.
- **Terminación.** La administración de pilas es finita. Hay retorno normal si el cuerpo termina normalmente o aborta y el manejador termina normalmente.

**Conclusión:** `evaluar-atomic` satisface la postcondición bajo la precondición indicada.

---

### 2.59 Corrección de `ejecutar-abort`

**Especificación.**

- **Tipo:** `ejecutar-abort : Valor -> Sin retorno normal`
- **Pre-condición:** Mensaje evaluado y pilas sincronizadas.
- **Post-condición:** Interrumpe el cuerpo activo más interno o informa de un aborto fuera de bloque.

**Código.**

```racket
(define ejecutar-abort
  (lambda (valor)
    (let ((mensaje (expval->string valor)))
      (if (or (null? pila-escapes) (not (en-transaccion?)))
          (eopl:error
           'abort
           "abort fuera de un bloque atomic: ~a"
           mensaje)
          (let ((escape (car pila-escapes)))
            (begin
              (set! pila-escapes (cdr pila-escapes))
              (revertir-transaccion!)
              (escape (cuerpo-abortado mensaje))))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** El extractor exige cadena. Si falta una cima se produce error sin intentar un salto.
- **Casos restantes.** Con ambas cimas se guarda el escape, se retira de su pila y se revierte el marco correspondiente. Invocar la continuación con el mensaje omite el resto del cuerpo y llega al manejador correcto.
- **Terminación.** La reversión recorre un diario y un intervalo finitos. El salto ocurre una vez y no regresa a esta llamada.

**Conclusión:** `ejecutar-abort` satisface la postcondición bajo la precondición indicada.

---

### 2.60 Corrección de `value-of`

**Especificación.**

- **Tipo:** `value-of : Exp × Amb -> Valor`
- **Pre-condición:** Expresión validada, ambiente concordante y almacén bien formado.
- **Post-condición:** En toda evaluación normal produce el valor y los efectos de la semántica de TxLang-UV.

**Código.**

```racket
(define value-of
  (lambda (exp amb)

    (cases expresion exp

      ;; Literales
      (lit-exp (n)
        (num-val n))

      (flot-exp (n)
        (num-val n))

      (cadena-exp (c)
        (string-val (texto-de-cadena c)))

      (car-exp (c)
        (char-val (caracter-de-token c)))

      (true-exp ()
        (bool-val #t))

      (false-exp ()
        (bool-val #f))

      (unit-exp ()
        (unit-val))


      ;; Variables
      (var-exp (id)
        (buscar-amb amb id))


      ;; Ligaduras let
      (let-exp (ids exps cuerpo)
        (value-of
         cuerpo
         (extender-amb
          ids
          (evaluar-lista exps amb)
          amb)))


      ;; Referencias
      (ref-exp (e)
        (ref-val
         (nuevo-ref (value-of e amb))))

      (deref-exp (e)
        (obtener-ref
         (expval->ref (value-of e amb))))

      (set-exp (e1 e2)
        (let ((referencia
               (expval->ref (value-of e1 amb)))
              (valor
               (value-of e2 amb)))
          (begin
            (actualizar-ref! referencia valor)
            (unit-val))))


      ;; Secuenciacion
      (begin-exp (primera resto)
        (evaluar-secuencia
         (cons primera resto)
         amb))


      ;; Condicional
      (if-exp (prueba rama-then elif-pruebas elif-ramas rama-else)
        (if (prueba->bool (value-of prueba amb) 'if)
            (value-of rama-then amb)
            (evaluar-elifs
             elif-pruebas
             elif-ramas
             rama-else
             amb)))


      ;; Ciclo
      (while-exp (prueba cuerpo)
        (ejecutar-while prueba cuerpo amb))


      ;; Primitivas
      (prim-exp (prim argumentos)
        (aplicar-primitiva
         prim
         (evaluar-lista argumentos amb)))


      ;; Procedimientos
      (proc-exp (ids tipos cuerpo)
        (proc-val ids cuerpo amb))


      ;; Aplicacion
      (apply-exp (rator rands)
        (let ((funcion (value-of rator amb))
              (argumentos (evaluar-lista rands amb)))
          (aplicar-proc funcion argumentos)))


      ;; Recursion
      (letrec-exp (tipos-ret nombres ids-lista tipos-lista cuerpos cuerpo)
        (value-of
         cuerpo
         (extender-amb-rec
          nombres
          ids-lista
          cuerpos
          amb)))


;; Transacciones
      (atomic-exp (cuerpo manejador-id manejador)
        (evaluar-atomic cuerpo manejador-id manejador amb))

      (abort-exp (e)
        (ejecutar-abort (value-of e amb)))


      ;; Registros
      (new-exp (nombre campos valores)
        (registro-val nombre campos (evaluar-lista valores amb)))

      (field-exp (e campo)
        (expval->campo (value-of e amb) campo)))))
```

**Estrategia de demostración:** análisis de las evaluaciones finitas y de las salidas del control normal.

**Demostración.**

- **Primer caso.** Por inducción sobre la altura de la derivación finita, los literales construyen su valor, la variable consulta el marco más cercano y proc captura el ambiente sin ejecutar su cuerpo.
- **Casos restantes.** En let se evalúan los lados derechos en el marco exterior y en letrec se instala el marco recursivo. La secuencia conserva el último valor, el condicional selecciona una rama y el ciclo sigue 2.4. Las primitivas y llamadas reciben valores ya calculados. Las referencias reservan, leen o escriben, con unit al asignar. new empareja nombres y resultados y field selecciona por nombre. atomic y abort siguen 3.3. En cada caso las subevaluaciones efectivas tienen derivaciones menores y transmiten sus efectos en orden.
- **Terminación.** La inducción prueba corrección parcial. El descenso del AST basta para los recorridos estructurales. En while y llamadas recursivas hace falta además una ejecución finita, por ejemplo mediante una variante natural decreciente.

**Conclusión:** `value-of` satisface la postcondición bajo la precondición indicada.

---

### 2.61 Corrección de `tipo-aborto?`

**Especificación.**

- **Tipo:** `tipo-aborto? : Tipo -> Bool`
- **Pre-condición:** Tipo producido por el chequeador.
- **Post-condición:** Reconoce el objeto interno de tipo de aborto.

**Código.**

```racket
(define tipo-aborto? (lambda (t) (eq? t tipo-aborto)))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La identidad con el objeto reservado produce verdadero.
- **Casos restantes.** Los demás tipos son objetos distintos. El nombre reservado empieza por un carácter que el analizador no admite al inicio de un identificador.
- **Terminación.** Se compara una identidad.

**Conclusión:** `tipo-aborto?` satisface la postcondición bajo la precondición indicada.

---

### 2.62 Corrección de `posicion-tipo`

**Especificación.**

- **Tipo:** `posicion-tipo : Id × Lista(Id) -> Índice o #f`
- **Pre-condición:** Lista finita de nombres.
- **Post-condición:** Devuelve la primera posición del nombre o #f.

**Código.**

```racket
(define posicion-tipo
  (lambda (id ids)
    (letrec ((buscar (lambda (resto n)
                       (cond ((null? resto) #f)
                             ((eqv? id (car resto)) n)
                             (else (buscar (cdr resto) (+ n 1)))))))
      (buscar ids 0))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin elementos no existe una posición válida.
- **Paso inductivo.** El contador empieza en cero y solo avanza tras una desigualdad. La primera coincidencia devuelve por tanto el índice mínimo.
- **Terminación.** La lista restante pierde una cabeza.

**Conclusión:** `posicion-tipo` satisface la postcondición bajo la precondición indicada.

---

### 2.63 Corrección de `extender-amb-tipos`

**Especificación.**

- **Tipo:** `extender-amb-tipos : Lista(Id) × Lista(Tipo) × AmbTipos -> AmbTipos`
- **Pre-condición:** Ambiente de tipos válido.
- **Post-condición:** Asocia identificadores con los tipos del mismo índice en un marco nuevo.

**Código.**

```racket
(define extender-amb-tipos
  (lambda (ids tipos amb)
    (if (= (length ids) (length tipos))
        (amb-tipos-extendido ids tipos amb)
        (eopl:error 'extender-amb-tipos
                    "La cantidad de identificadores y tipos no coincide"))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Longitudes desiguales producirían asociaciones incompletas y se rechazan.
- **Casos restantes.** Con tamaños iguales se conservan las parejas y el enlace al ambiente anterior. La búsqueda local prevalece en caso de ocultamiento.
- **Terminación.** Se cuentan dos listas finitas.

**Conclusión:** `extender-amb-tipos` satisface la postcondición bajo la precondición indicada.

---

### 2.64 Corrección de `buscar-tipo`

**Especificación.**

- **Tipo:** `buscar-tipo : AmbTipos × Id -> Tipo`
- **Pre-condición:** Cadena finita de marcos paralelos.
- **Post-condición:** Recupera el tipo visible del nombre.

**Código.**

```racket
(define buscar-tipo
  (lambda (amb id)
    (cases ambiente-tipos amb
      (amb-tipos-vacio ()
        (eopl:error 'buscar-tipo "Identificador sin tipo: ~s" id))
      (amb-tipos-extendido (ids tipos anterior)
        (let ((p (posicion-tipo id ids)))
          (if p (list-ref tipos p) (buscar-tipo anterior id)))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** El ambiente vacío produce error de identificador sin tipo.
- **Paso inductivo.** Una posición local selecciona el tipo de ese índice. Si falta, la hipótesis sobre el padre devuelve la ligadura exterior más próxima o su error.
- **Terminación.** Disminuye el número de marcos.

**Conclusión:** `buscar-tipo` satisface la postcondición bajo la precondición indicada.

---

### 2.65 Corrección de `tipo->texto`

**Especificación.**

- **Tipo:** `tipo->texto : Tipo -> Texto`
- **Pre-condición:** Tipo interno finito.
- **Post-condición:** Representa el tipo para consultas y diagnósticos.

**Código.**

```racket
(define tipo->texto
  (lambda (t)
    (if (tipo-aborto? t) "abort"
        (cases tipo t
          (int-tipo () "int") (float-tipo () "float")
          (bool-tipo () "bool") (string-tipo () "string")
          (char-tipo () "char") (unit-tipo () "unit")
          (ref-tipo (contenido) (string-append "ref(" (tipo->texto contenido) ")"))
          (proc-tipo (args resultado)
            (string-append "(" (tipos->texto args) " -> "
                           (tipo->texto resultado) ")"))
          (registro-tipo (nombre) (symbol->string nombre))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** El objeto de aborto se imprime como abort. Los tipos básicos y nominales producen su nombre.
- **Paso inductivo.** Las referencias incluyen el tipo interno y las firmas unen parámetros y resultado con una flecha. Por inducción se conservan todos los niveles de anidamiento.
- **Terminación.** Cada tipo compuesto remite a componentes propios.

**Conclusión:** `tipo->texto` satisface la postcondición bajo la precondición indicada.

---

### 2.66 Corrección de `tipos->texto`

**Especificación.**

- **Tipo:** `tipos->texto : Lista(Tipo) -> Texto`
- **Pre-condición:** Lista finita de tipos.
- **Post-condición:** Representa los parámetros en orden separados por comas.

**Código.**

```racket
(define tipos->texto
  (lambda (tipos)
    (cond ((null? tipos) "")
          ((null? (cdr tipos)) (tipo->texto (car tipos)))
          (else (string-append (tipo->texto (car tipos)) ", "
                               (tipos->texto (cdr tipos)))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** La lista vacía produce texto vacío y la unitaria imprime su elemento.
- **Paso inductivo.** Para dos o más se imprime el primero y una coma. El resultado inductivo sobre la cola incorpora los restantes sin coma final.
- **Terminación.** La longitud disminuye y cada componente es finito.

**Conclusión:** `tipos->texto` satisface la postcondición bajo la precondición indicada.

---

### 2.67 Corrección de `lista-tipos-iguales?`

**Especificación.**

- **Tipo:** `lista-tipos-iguales? : Lista(Tipo) × Lista(Tipo) -> Bool`
- **Pre-condición:** Listas finitas.
- **Post-condición:** Determina si coinciden longitud y tipo en cada índice.

**Código.**

```racket
(define lista-tipos-iguales?
  (lambda (unos otros)
    (cond ((and (null? unos) (null? otros)) #t)
          ((or (null? unos) (null? otros)) #f)
          ((tipo-igual? (car unos) (car otros))
           (lista-tipos-iguales? (cdr unos) (cdr otros)))
          (else #f))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Dos listas vacías coinciden. Si solo una se acaba, las longitudes difieren.
- **Paso inductivo.** Con dos cabezas, la igualdad exige que ambas coincidan y que las colas sean iguales. Por inducción se comprueban todas las posiciones.
- **Terminación.** Cada paso quita un elemento de ambas listas.

**Conclusión:** `lista-tipos-iguales?` satisface la postcondición bajo la precondición indicada.

---

### 2.68 Corrección de `tipo-igual?`

**Especificación.**

- **Tipo:** `tipo-igual? : Tipo × Tipo -> Bool`
- **Pre-condición:** Tipos finitos.
- **Post-condición:** Decide la igualdad estructural, con registros nominales.

**Código.**

```racket
(define tipo-igual?
  (lambda (uno otro)
    (cond ((or (tipo-aborto? uno) (tipo-aborto? otro))
           (and (tipo-aborto? uno) (tipo-aborto? otro)))
          (else
           (cases tipo uno
             (int-tipo () (cases tipo otro (int-tipo () #t) (else #f)))
             (float-tipo () (cases tipo otro (float-tipo () #t) (else #f)))
             (bool-tipo () (cases tipo otro (bool-tipo () #t) (else #f)))
             (string-tipo () (cases tipo otro (string-tipo () #t) (else #f)))
             (char-tipo () (cases tipo otro (char-tipo () #t) (else #f)))
             (unit-tipo () (cases tipo otro (unit-tipo () #t) (else #f)))
             (ref-tipo (t) (cases tipo otro
                             (ref-tipo (u) (tipo-igual? t u)) (else #f)))
             (proc-tipo (args resultado) (cases tipo otro
                                          (proc-tipo (otros otro-resultado)
                                            (and (lista-tipos-iguales? args otros)
                                                 (tipo-igual? resultado otro-resultado)))
                                          (else #f)))
             (registro-tipo (nombre) (cases tipo otro
                                        (registro-tipo (otro-nombre)
                                          (eqv? nombre otro-nombre))
                                        (else #f))))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** El tipo de aborto solo es igual a sí mismo. Los primitivos exigen la misma variante y los registros el mismo nombre.
- **Paso inductivo.** Las referencias comparan los contenidos y los procedimientos comparan parámetros en orden y resultado. La hipótesis sobre los subtipos da la equivalencia completa. Variantes distintas fallan.
- **Terminación.** Disminuye el número de constructores pendientes.

**Conclusión:** `tipo-igual?` satisface la postcondición bajo la precondición indicada.

---

### 2.69 Corrección de `tipo-numerico?`

**Especificación.**

- **Tipo:** `tipo-numerico? : Tipo -> Bool`
- **Pre-condición:** Tipo interno válido.
- **Post-condición:** Acepta int, float y el tipo de aborto en contexto numérico.

**Código.**

```racket
(define tipo-numerico?
  (lambda (t)
    (if (tipo-aborto? t) #t
        (cases tipo t (int-tipo () #t) (float-tipo () #t) (else #f)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** El tipo de aborto se admite porque no entrega un operando normal.
- **Casos restantes.** Entre las variantes restantes solo int-tipo y float-tipo producen verdadero.
- **Terminación.** Una prueba de identidad y una selección finita.

**Conclusión:** `tipo-numerico?` satisface la postcondición bajo la precondición indicada.

---

### 2.70 Corrección de `exigir-tipo`

**Especificación.**

- **Tipo:** `exigir-tipo : Tipo × Tipo × Símbolo -> Tipo`
- **Pre-condición:** Tipos encontrado y esperado válidos.
- **Post-condición:** Devuelve el tipo esperado si el encontrado es compatible y comunica la discrepancia en otro caso.

**Código.**

```racket
(define exigir-tipo
  (lambda (encontrado esperado quien)
    (if (tipo-compatible? encontrado esperado) esperado
        (eopl:error quien "Se esperaba tipo ~a y se encontro ~a"
                    (tipo->texto esperado) (tipo->texto encontrado)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si se cumple la relación de 2.10 se conserva el tipo requerido por el contexto.
- **Casos restantes.** Si falla, el mensaje imprime primero el tipo esperado y luego el encontrado, atribuidos a la operación recibida.
- **Terminación.** La compatibilidad y la impresión recorren tipos finitos.

**Conclusión:** `exigir-tipo` satisface la postcondición bajo la precondición indicada.

---

### 2.71 Corrección de `unificar-tipos`

**Especificación.**

- **Tipo:** `unificar-tipos : Tipo × Tipo × Símbolo -> Tipo`
- **Pre-condición:** Dos tipos válidos.
- **Post-condición:** Selecciona el mayor de dos tipos comparables o informa incompatibilidad.

**Código.**

```racket
(define unificar-tipos
  (lambda (uno otro quien)
    (cond ((tipo-compatible? uno otro) otro)
          ((tipo-compatible? otro uno) uno)
          (else (eopl:error quien "Se esperaba tipo ~a y se encontro ~a"
                            (tipo->texto uno) (tipo->texto otro))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si el primero es compatible con el segundo se elige el segundo, incluso cuando el primero es el tipo de aborto.
- **Casos restantes.** Si solo se cumple el sentido inverso se elige el primero. Si ninguno se cumple se rechaza la combinación, sin conversión implícita.
- **Terminación.** Se comprueba la relación a lo sumo dos veces.

**Conclusión:** `unificar-tipos` satisface la postcondición bajo la precondición indicada.

---

### 2.72 Corrección de `sin-duplicados?`

**Especificación.**

- **Tipo:** `sin-duplicados? : Lista(Id) -> Bool`
- **Pre-condición:** Lista finita de nombres.
- **Post-condición:** Decide si cada nombre aparece a lo sumo una vez.

**Código.**

```racket
(define sin-duplicados?
  (lambda (elementos)
    (cond ((null? elementos) #t)
          ((posicion-tipo (car elementos) (cdr elementos)) #f)
          (else (sin-duplicados? (cdr elementos))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** La lista vacía carece de repeticiones.
- **Paso inductivo.** Si la cabeza aparece en la cola hay duplicación. De lo contrario todas las posibles repeticiones quedan en la cola y la hipótesis decide el caso.
- **Terminación.** Cada búsqueda es finita y se descarta una cabeza.

**Conclusión:** `sin-duplicados?` satisface la postcondición bajo la precondición indicada.

---

### 2.73 Corrección de `buscar-registro`

**Especificación.**

- **Tipo:** `buscar-registro : Lista(Declaración) × Id × Símbolo -> Declaración`
- **Pre-condición:** Lista finita de declaraciones.
- **Post-condición:** Localiza la primera declaración del nombre solicitado.

**Código.**

```racket
(define buscar-registro
  (lambda (registros nombre quien)
    (cond ((null? registros)
           (eopl:error quien "El tipo de registro ~s no esta declarado" nombre))
          (else
           (cases decl-registro (car registros)
             (decl-reg (nombre-declarado campos tipos)
               (if (eqv? nombre nombre-declarado) (car registros)
                   (buscar-registro (cdr registros) nombre quien))))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin declaraciones se señala el tipo desconocido.
- **Paso inductivo.** Si el nombre de la cabeza coincide se devuelve esa declaración. Si difiere, suprimirla conserva las opciones de encontrar el nombre.
- **Terminación.** Queda una declaración menos.

**Conclusión:** `buscar-registro` satisface la postcondición bajo la precondición indicada.

---

### 2.74 Corrección de `campos-y-tipos`

**Especificación.**

- **Tipo:** `campos-y-tipos : Declaración -> Par de listas`
- **Pre-condición:** Declaración construida con nombres y tipos paralelos.
- **Post-condición:** Entrega las dos listas manteniendo sus índices.

**Código.**

```racket
(define campos-y-tipos
  (lambda (registro)
    (cases decl-registro registro
      (decl-reg (nombre campos tipos) (cons campos tipos)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** El constructor decl-reg contiene nombre, campos y tipos. La extracción separa los dos últimos.
- **Casos restantes.** El par guarda los campos en car y los tipos en cdr. Ninguna operación reordena las listas, así que cada índice conserva su asociación.
- **Terminación.** Solo se descompone un constructor y se crea un par.

**Conclusión:** `campos-y-tipos` satisface la postcondición bajo la precondición indicada.

---

### 2.75 Corrección de `tipo-campo`

**Especificación.**

- **Tipo:** `tipo-campo : Declaración × Id × Símbolo -> Tipo`
- **Pre-condición:** Registro validado.
- **Post-condición:** Obtiene el tipo declarado para el campo indicado.

**Código.**

```racket
(define tipo-campo
  (lambda (registro campo quien)
    (let* ((datos (campos-y-tipos registro))
           (p (posicion-tipo campo (car datos))))
      (if p (list-ref (cdr datos) p)
          (eopl:error quien "El campo ~s no existe en el registro" campo)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si no hay índice para ese nombre se informa que el campo no existe.
- **Casos restantes.** Un índice encontrado, incluso cero, selecciona el mismo índice en la lista de tipos. Las listas paralelas garantizan su existencia.
- **Terminación.** La búsqueda y el acceso recorren listas finitas.

**Conclusión:** `tipo-campo` satisface la postcondición bajo la precondición indicada.

---

### 2.76 Corrección de `validar-tipo-declarado!`

**Especificación.**

- **Tipo:** `validar-tipo-declarado! : Tipo × Lista(Declaración) -> Validación`
- **Pre-condición:** Tipo escrito en el programa y tabla finita de registros.
- **Post-condición:** Comprueba que todos los nombres de registro del tipo estén declarados.

**Código.**

```racket
(define validar-tipo-declarado!
  (lambda (t registros)
    (cases tipo t
      (int-tipo () #t) (float-tipo () #t) (bool-tipo () #t)
      (string-tipo () #t) (char-tipo () #t) (unit-tipo () #t)
      (ref-tipo (contenido) (validar-tipo-declarado! contenido registros))
      (proc-tipo (args resultado)
        (begin (validar-tipos-declarados! args registros)
               (validar-tipo-declarado! resultado registros)))
      (registro-tipo (nombre) (buscar-registro registros nombre 'tipo)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Un tipo básico se admite directamente. Un nombre de registro exige una declaración con ese nombre.
- **Paso inductivo.** En una referencia se inspecciona el contenido. En una firma se validan todos los argumentos y el resultado. Por inducción quedan cubiertos todos los nombres anidados.
- **Terminación.** Se desciende por subtipos y la búsqueda nominal no expande los campos del registro.

**Conclusión:** `validar-tipo-declarado!` satisface la postcondición bajo la precondición indicada.

---

### 2.77 Corrección de `validar-tipos-declarados!`

**Especificación.**

- **Tipo:** `validar-tipos-declarados! : Lista(Tipo) × Lista(Declaración) -> Validación`
- **Pre-condición:** Lista finita de anotaciones.
- **Post-condición:** Verifica la validez de todas las anotaciones respecto de las mismas declaraciones.

**Código.**

```racket
(define validar-tipos-declarados!
  (lambda (tipos registros)
    (if (null? tipos) #t
        (begin (validar-tipo-declarado! (car tipos) registros)
               (validar-tipos-declarados! (cdr tipos) registros)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Una lista sin anotaciones se acepta.
- **Paso inductivo.** La validación de la cabeza comprueba sus tipos internos y la inducción sobre la cola cubre los demás sin cambiar la tabla de nombres.
- **Terminación.** Disminuye la cantidad de anotaciones.

**Conclusión:** `validar-tipos-declarados!` satisface la postcondición bajo la precondición indicada.

---

### 2.78 Corrección de `validar-declaraciones!`

**Especificación.**

- **Tipo:** `validar-declaraciones! : Lista(Declaración) -> Validación`
- **Pre-condición:** Declaraciones analizadas sintácticamente.
- **Post-condición:** Garantiza nombres de registro únicos, campos sin repetir y tipos declarados.

**Código.**

```racket
(define validar-declaraciones!
  (lambda (registros)
    (let ((nombres (map (lambda (registro)
                          (cases decl-registro registro
                            (decl-reg (nombre campos tipos) nombre)))
                        registros)))
      (if (sin-duplicados? nombres)
          (validar-campos-registros! registros registros)
          (eopl:error 'chequear-programa "Hay registros declarados mas de una vez")))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si dos declaraciones tienen el mismo nombre se informa el conflicto.
- **Casos restantes.** Con nombres únicos se revisa cada declaración frente a la lista completa. Así se pueden resolver también nombres declarados más adelante.
- **Terminación.** La extracción de nombres, la prueba de unicidad y la revisión de campos recorren datos finitos.

**Conclusión:** `validar-declaraciones!` satisface la postcondición bajo la precondición indicada.

---

### 2.79 Corrección de `validar-campos-registros!`

**Especificación.**

- **Tipo:** `validar-campos-registros! : Lista(Declaración) × Lista(Declaración) -> Validación`
- **Pre-condición:** Las pendientes pertenecen al conjunto de declaraciones disponibles.
- **Post-condición:** Valida cada conjunto de campos y sus anotaciones.

**Código.**

```racket
(define validar-campos-registros!
  (lambda (pendientes todos)
    (if (null? pendientes) #t
        (cases decl-registro (car pendientes)
          (decl-reg (nombre campos tipos)
            (if (sin-duplicados? campos)
                (begin (validar-tipos-declarados! tipos todos)
                       (validar-campos-registros! (cdr pendientes) todos))
                (eopl:error 'chequear-programa
                            "El registro ~s tiene campos repetidos" nombre)))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin registros pendientes la comprobación termina con éxito.
- **Paso inductivo.** Una repetición en la primera declaración falla. Si sus nombres son únicos se validan los tipos contra la tabla completa. La hipótesis sobre las pendientes restantes completa la revisión.
- **Terminación.** Se consume una declaración y cada lista de campos es finita.

**Conclusión:** `validar-campos-registros!` satisface la postcondición bajo la precondición indicada.

---

### 2.80 Corrección de `tipos-de-expresiones`

**Especificación.**

- **Tipo:** `tipos-de-expresiones : Lista(Exp) × AmbTipos × Lista(Declaración) -> Lista(Tipo)`
- **Pre-condición:** Expresiones de un árbol finito.
- **Post-condición:** Obtiene los tipos en el orden de las expresiones usando el mismo ambiente.

**Código.**

```racket
(define tipos-de-expresiones
  (lambda (exps amb registros)
    (if (null? exps) '()
        (cons (tipo-de-expresion (car exps) amb registros)
              (tipos-de-expresiones (cdr exps) amb registros)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** La lista vacía da una lista de tipos vacía.
- **Paso inductivo.** El tipo de la primera expresión ocupa la primera posición. La cola se revisa en el ambiente original, así que ninguna ligadura paralela queda visible antes de tiempo.
- **Terminación.** Se consume una expresión y el cálculo interno desciende por su árbol.

**Conclusión:** `tipos-de-expresiones` satisface la postcondición bajo la precondición indicada.

---

### 2.81 Corrección de `hay-aborto?`

**Especificación.**

- **Tipo:** `hay-aborto? : Lista(Tipo) -> Bool`
- **Pre-condición:** Lista finita.
- **Post-condición:** Detecta la presencia directa del tipo de aborto.

**Código.**

```racket
(define hay-aborto?
  (lambda (tipos)
    (cond ((null? tipos) #f) ((tipo-aborto? (car tipos)) #t)
          (else (hay-aborto? (cdr tipos))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin tipos la respuesta es falsa.
- **Paso inductivo.** Si la cabeza es el objeto de aborto hay testigo. De lo contrario la cola contiene todos los candidatos. Una firma cuyo resultado es aborto sigue siendo una firma.
- **Terminación.** La búsqueda consume un elemento por llamada.

**Conclusión:** `hay-aborto?` satisface la postcondición bajo la precondición indicada.

---

### 2.82 Corrección de `exigir-aridad`

**Especificación.**

- **Tipo:** `exigir-aridad : Símbolo × Lista(Tipo) × Natural -> Bool`
- **Pre-condición:** Lista finita de argumentos y cantidad requerida.
- **Post-condición:** Valida estáticamente la cantidad exacta de operandos.

**Código.**

```racket
(define exigir-aridad
  (lambda (nombre args cantidad)
    (if (= (length args) cantidad) #t
        (eopl:error nombre "Se esperaban ~s argumentos y llegaron ~s"
                    cantidad (length args)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si la longitud coincide se devuelve verdadero.
- **Casos restantes.** Una diferencia impide emparejar operandos y parámetros y se informa la cantidad requerida y la recibida.
- **Terminación.** La longitud se calcula sobre una lista finita.

**Conclusión:** `exigir-aridad` satisface la postcondición bajo la precondición indicada.

---

### 2.83 Corrección de `tipo-numerico-binario`

**Especificación.**

- **Tipo:** `tipo-numerico-binario : Símbolo × Lista(Tipo) -> Tipo`
- **Pre-condición:** Dos tipos de operandos.
- **Post-condición:** Determina el tipo numérico común sin mezclar int y float, admitiendo aborto.

**Código.**

```racket
(define tipo-numerico-binario
  (lambda (nombre args)
    (let ((uno (car args)) (otro (cadr args)))
      (cond ((not (tipo-numerico? uno))
             (eopl:error nombre "Se esperaba tipo numerico y se encontro ~a"
                         (tipo->texto uno)))
            ((not (tipo-numerico? otro))
             (eopl:error nombre "Se esperaba tipo numerico y se encontro ~a"
                         (tipo->texto otro)))
            ((tipo-aborto? uno) otro)
            ((tipo-aborto? otro) uno)
            ((tipo-igual? uno otro) uno)
            (else (eopl:error nombre
                              "Los operandos numericos deben tener el mismo tipo: ~a y ~a"
                              (tipo->texto uno) (tipo->texto otro)))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Un tipo ajeno a los numéricos y al aborto se rechaza. Si uno es aborto se toma el otro para la comprobación.
- **Casos restantes.** Con dos tipos numéricos normales solo se admite igualdad. La comprobación exterior de la primitiva propaga el aborto cuando corresponde.
- **Terminación.** Solo se examinan dos tipos finitos.

**Conclusión:** `tipo-numerico-binario` satisface la postcondición bajo la precondición indicada.

---

### 2.84 Corrección de `tipo-de-primitiva`

**Especificación.**

- **Tipo:** `tipo-de-primitiva : Primitiva × Lista(Tipo) -> Tipo`
- **Pre-condición:** Tipos de los argumentos ya calculados.
- **Post-condición:** Verifica la firma y obtiene el resultado de la operación antes de propagar abortos de operandos.

**Código.**

```racket
(define tipo-de-primitiva
  (lambda (prim args)
    (cases primitiva prim
      (suma-prim () (begin (exigir-aridad '+ args 2) (tipo-numerico-binario '+ args)))
      (resta-prim () (begin (exigir-aridad '- args 2) (tipo-numerico-binario '- args)))
      (mult-prim () (begin (exigir-aridad '* args 2) (tipo-numerico-binario '* args)))
      (div-prim () (begin (exigir-aridad '/ args 2) (tipo-numerico-binario '/ args)))
      (mod-prim () (begin (exigir-aridad '% args 2)
                           (exigir-tipo (car args) (int-tipo) '%)
                           (exigir-tipo (cadr args) (int-tipo) '%) (int-tipo)))
      (mayor-prim () (begin (exigir-aridad '> args 2) (tipo-numerico-binario '> args) (bool-tipo)))
      (menor-prim () (begin (exigir-aridad '< args 2) (tipo-numerico-binario '< args) (bool-tipo)))
      (mayor-igual-prim () (begin (exigir-aridad '>= args 2) (tipo-numerico-binario '>= args) (bool-tipo)))
      (menor-igual-prim () (begin (exigir-aridad '<= args 2) (tipo-numerico-binario '<= args) (bool-tipo)))
      (igual-prim () (begin (exigir-aridad '== args 2)
                             (unificar-tipos (car args) (cadr args) '==) (bool-tipo)))
      (diferente-prim () (begin (exigir-aridad '!= args 2)
                                 (unificar-tipos (car args) (cadr args) '!=) (bool-tipo)))
      (and-prim () (begin (exigir-aridad 'and args 2)
                           (exigir-tipo (car args) (bool-tipo) 'and)
                           (exigir-tipo (cadr args) (bool-tipo) 'and) (bool-tipo)))
      (or-prim () (begin (exigir-aridad 'or args 2)
                          (exigir-tipo (car args) (bool-tipo) 'or)
                          (exigir-tipo (cadr args) (bool-tipo) 'or) (bool-tipo)))
      (not-prim () (begin (exigir-aridad 'not args 1)
                           (exigir-tipo (car args) (bool-tipo) 'not) (bool-tipo)))
      (concat-prim () (begin (exigir-aridad 'concat args 2)
                              (exigir-tipo (car args) (string-tipo) 'concat)
                              (exigir-tipo (cadr args) (string-tipo) 'concat) (string-tipo)))
      (length-prim () (begin (exigir-aridad 'length args 1)
                              (exigir-tipo (car args) (string-tipo) 'length) (int-tipo)))
      (to-string-prim () (begin (exigir-aridad 'to-string args 1) (string-tipo)))
      (to-number-prim () (begin (exigir-aridad 'to-number args 1)
                                 (exigir-tipo (car args) (string-tipo) 'to-number)
                                 (int-tipo)))
      (print-prim () (begin (exigir-aridad 'print args 1) (unit-tipo))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Cada rama verifica la aridad. Las operaciones aritméticas exigen tipos numéricos comunes y el resto exige enteros. Comparaciones e igualdad producen bool tras validar sus operandos.
- **Casos restantes.** Las operaciones lógicas exigen booleanos. concat y length reciben cadenas y producen cadena y entero respectivamente. to-string admite cualquier valor, to-number exige cadena y da int, y print da unit. Una firma incorrecta detiene el análisis.
- **Terminación.** Se selecciona una de 19 ramas con comprobaciones finitas.

**Conclusión:** `tipo-de-primitiva` satisface la postcondición bajo la precondición indicada.

---

### 2.85 Corrección de `tipo-de-secuencia`

**Especificación.**

- **Tipo:** `tipo-de-secuencia : Lista(Exp) × AmbTipos × Lista(Declaración) -> Tipo`
- **Pre-condición:** Lista no vacía de expresiones.
- **Post-condición:** Revisa toda la secuencia y da el último tipo salvo que un elemento tenga tipo de aborto.

**Código.**

```racket
(define tipo-de-secuencia
  (lambda (exps amb registros)
    (let ((primero (tipo-de-expresion (car exps) amb registros)))
      (if (null? (cdr exps)) primero
          (let ((resto (tipo-de-secuencia (cdr exps) amb registros)))
            (if (tipo-aborto? primero) tipo-aborto resto))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Un elemento único determina el tipo.
- **Paso inductivo.** Se calcula primero el tipo de la cabeza y luego el de la cola, aun si la cabeza aborta. Si esta aborta se devuelve su tipo. Si no, el resultado inductivo de la cola ya refleja todo aborto posterior.
- **Terminación.** El sufijo disminuye hasta un único elemento.

**Conclusión:** `tipo-de-secuencia` satisface la postcondición bajo la precondición indicada.

---

### 2.86 Corrección de `tipo-rama-elif`

**Especificación.**

- **Tipo:** `tipo-rama-elif : Lista(Exp) × Lista(Exp) × Exp × AmbTipos × Lista(Declaración) -> Tipo`
- **Pre-condición:** Pruebas y ramas paralelas con alternativa final.
- **Post-condición:** Verifica las condiciones y unifica los tipos de todas las alternativas.

**Código.**

```racket
(define tipo-rama-elif
  (lambda (pruebas ramas alternativa amb registros)
    (if (null? pruebas) (tipo-de-expresion alternativa amb registros)
        (begin
          (exigir-tipo (tipo-de-expresion (car pruebas) amb registros)
                        (bool-tipo) 'elif)
          (unificar-tipos (tipo-de-expresion (car ramas) amb registros)
                           (tipo-rama-elif (cdr pruebas) (cdr ramas)
                                            alternativa amb registros)
                           'if)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin pruebas se devuelve el tipo de else.
- **Paso inductivo.** Se exige compatibilidad booleana a la primera prueba y se unifica el tipo de su rama con el resultado inductivo del sufijo. Un conflicto rechaza el condicional.
- **Terminación.** Se consume un par de prueba y rama.

**Conclusión:** `tipo-rama-elif` satisface la postcondición bajo la precondición indicada.

---

### 2.87 Corrección de `verificar-argumentos!`

**Especificación.**

- **Tipo:** `verificar-argumentos! : Lista(Tipo) × Lista(Tipo) -> Validación`
- **Pre-condición:** Aridad verificada y listas paralelas.
- **Post-condición:** Exige compatibilidad de cada argumento con el parámetro de su posición.

**Código.**

```racket
(define verificar-argumentos!
  (lambda (args parametros)
    (if (null? args) #t
        (begin (exigir-tipo (car args) (car parametros) 'apply)
               (verificar-argumentos! (cdr args) (cdr parametros))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Dos listas agotadas no imponen más condiciones.
- **Paso inductivo.** Si falla el primer par se informa el conflicto. Si pasa, la hipótesis sobre ambas colas garantiza la compatibilidad en las demás posiciones.
- **Terminación.** Ambas listas pierden un elemento.

**Conclusión:** `verificar-argumentos!` satisface la postcondición bajo la precondición indicada.

---

### 2.88 Corrección de `tipos-procedimientos`

**Especificación.**

- **Tipo:** `tipos-procedimientos : Lista(Lista(Tipo)) × Lista(Tipo) × Lista(Declaración) -> Lista(Tipo)`
- **Pre-condición:** Firmas y retornos paralelos.
- **Post-condición:** Forma las firmas declaradas del grupo recursivo en orden.

**Código.**

```racket
(define tipos-procedimientos
  (lambda (tipos-lista retornos registros)
    (if (null? tipos-lista) '()
        (begin (validar-tipos-declarados! (car tipos-lista) registros)
               (validar-tipo-declarado! (car retornos) registros)
               (cons (proc-tipo (car tipos-lista) (car retornos))
                     (tipos-procedimientos (cdr tipos-lista) (cdr retornos)
                                           registros))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin listas de parámetros no hay firmas que crear.
- **Paso inductivo.** Se validan parámetros y retorno de la primera función. Su proc-tipo se antepone a las firmas restantes, calculadas por inducción sin consultar cuerpos.
- **Terminación.** Queda una firma menos y todas las anotaciones son finitas.

**Conclusión:** `tipos-procedimientos` satisface la postcondición bajo la precondición indicada.

---

### 2.89 Corrección de `verificar-cuerpos-rec!`

**Especificación.**

- **Tipo:** `verificar-cuerpos-rec! : Lista(Exp) × Lista(Lista(Id)) × Lista(Lista(Tipo)) × Lista(Tipo) × AmbTipos × Lista(Declaración) -> Validación`
- **Pre-condición:** Listas paralelas y marco recursivo con todas las firmas.
- **Post-condición:** Comprueba que cada cuerpo produzca un tipo compatible con su retorno declarado.

**Código.**

```racket
(define verificar-cuerpos-rec!
  (lambda (cuerpos ids-lista tipos-lista retornos amb-rec registros)
    (if (null? cuerpos) #t
        (begin
          (exigir-tipo (tipo-de-expresion
                        (car cuerpos)
                        (extender-amb-tipos (car ids-lista) (car tipos-lista) amb-rec)
                        registros)
                       (car retornos) 'letrec)
          (verificar-cuerpos-rec! (cdr cuerpos) (cdr ids-lista)
                                  (cdr tipos-lista) (cdr retornos)
                                  amb-rec registros)))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin cuerpos pendientes se han satisfecho todos los retornos.
- **Paso inductivo.** Para la primera función se agregan sus parámetros al marco común. El tipo del cuerpo se contrasta con su retorno. La cola usa el mismo marco común, sin filtrar parámetros de una función a otra.
- **Terminación.** Cada llamada consume un cuerpo. Las llamadas recursivas del programa solo consultan firmas durante el chequeo.

**Conclusión:** `verificar-cuerpos-rec!` satisface la postcondición bajo la precondición indicada.

---

### 2.90 Corrección de `tipo-de-letrec`

**Especificación.**

- **Tipo:** `tipo-de-letrec : Lista(Tipo) × Lista(Id) × Lista(Lista(Id)) × Lista(Lista(Tipo)) × Lista(Exp) × Exp × AmbTipos × Lista(Declaración) -> Tipo`
- **Pre-condición:** Listas paralelas del constructor letrec-exp.
- **Post-condición:** Verifica la recursión mutua y obtiene el tipo del cuerpo principal.

**Código.**

```racket
(define tipo-de-letrec
  (lambda (retornos nombres ids-lista tipos-lista cuerpos cuerpo amb registros)
    (if (null? nombres)
        (eopl:error 'letrec "letrec requiere al menos una funcion")
        (let ((amb-rec (extender-amb-tipos
                        nombres (tipos-procedimientos tipos-lista retornos registros) amb)))
          (begin (verificar-cuerpos-rec! cuerpos ids-lista tipos-lista retornos
                                         amb-rec registros)
                 (tipo-de-expresion cuerpo amb-rec registros))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La ausencia de funciones se rechaza.
- **Casos restantes.** Primero se registran todas las firmas. Cada cuerpo puede entonces consultar cualquiera de ellas. Tras comprobar los retornos se analiza el cuerpo principal en ese marco y se devuelve su tipo.
- **Terminación.** Se recorren listas finitas y cuerpos sintácticos sin invocar las funciones del programa.

**Conclusión:** `tipo-de-letrec` satisface la postcondición bajo la precondición indicada.

---

### 2.91 Corrección de `verificar-campos-nuevo!`

**Especificación.**

- **Tipo:** `verificar-campos-nuevo! : Id × Lista(Id) × Lista(Exp) × Lista(Id) × Lista(Tipo) × AmbTipos × Lista(Declaración) -> Validación`
- **Pre-condición:** Nombres y expresiones paralelos, declaración válida.
- **Post-condición:** Comprueba existencia y compatibilidad de cada campo proporcionado.

**Código.**

```racket
(define verificar-campos-nuevo!
  (lambda (nombre campos exps campos-declarados tipos-declarados amb registros)
    (if (null? campos) #t
        (let ((p (posicion-tipo (car campos) campos-declarados)))
          (if p
              (begin
                (exigir-tipo (tipo-de-expresion (car exps) amb registros)
                             (list-ref tipos-declarados p) 'new)
                (verificar-campos-nuevo! nombre (cdr campos) (cdr exps)
                                          campos-declarados tipos-declarados amb registros))
              (eopl:error 'new "El campo ~s no existe en ~s" (car campos) nombre))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Sin campos pendientes no queda ninguna comparación.
- **Paso inductivo.** La posición del primer nombre determina su tipo declarado. Una ausencia o incompatibilidad causa error. Por inducción los restantes se verifican contra la misma declaración aunque cambie el orden.
- **Terminación.** Se consume una pareja nombre y expresión por paso.

**Conclusión:** `verificar-campos-nuevo!` satisface la postcondición bajo la precondición indicada.

---

### 2.92 Corrección de `tipo-de-nuevo`

**Especificación.**

- **Tipo:** `tipo-de-nuevo : Id × Lista(Id) × Lista(Exp) × AmbTipos × Lista(Declaración) -> Tipo`
- **Pre-condición:** Construcción analizada y declaraciones válidas.
- **Post-condición:** Acepta exactamente los campos declarados con tipos compatibles y devuelve el tipo nominal.

**Código.**

```racket
(define tipo-de-nuevo
  (lambda (nombre campos exps amb registros)
    (let* ((registro (buscar-registro registros nombre 'new))
           (datos (campos-y-tipos registro))
           (campos-declarados (car datos)) (tipos-declarados (cdr datos)))
      (begin
        (if (sin-duplicados? campos) #t
            (eopl:error 'new "Un campo se dio mas de una vez"))
        (if (= (length campos) (length campos-declarados)) #t
            (eopl:error 'new "Faltan campos o sobran campos en ~s" nombre))
        (verificar-campos-nuevo! nombre campos exps campos-declarados
                                  tipos-declarados amb registros)
        (registro-tipo nombre)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Un nombre desconocido, un campo repetido o un tamaño distinto se rechazan.
- **Casos restantes.** Si los nombres son distintos y pertenecen al conjunto declarado, la igualdad de cardinalidades implica que no falta ninguno. La revisión por nombre asegura la compatibilidad antes de construir el tipo nominal.
- **Terminación.** Las listas de campos son finitas y los valores se comprueban como subexpresiones.

**Conclusión:** `tipo-de-nuevo` satisface la postcondición bajo la precondición indicada.

---

### 2.93 Corrección de `tipo-de-expresion`

**Especificación.**

- **Tipo:** `tipo-de-expresion : Exp × AmbTipos × Lista(Declaración) -> Tipo`
- **Pre-condición:** Árbol finito con declaraciones válidas.
- **Post-condición:** Asigna el tipo según las reglas de 3.6 o informa la infracción sin ejecutar el programa.

**Código.**

```racket
(define tipo-de-expresion
  (lambda (exp amb registros)
    (cases expresion exp
      (lit-exp (n) (int-tipo)) (flot-exp (n) (float-tipo))
      (cadena-exp (c) (string-tipo)) (car-exp (c) (char-tipo))
      (true-exp () (bool-tipo)) (false-exp () (bool-tipo))
      (unit-exp () (unit-tipo)) (var-exp (id) (buscar-tipo amb id))
      (let-exp (ids exps cuerpo)
        (let ((tipos (tipos-de-expresiones exps amb registros)))
          (let* ((local (extender-amb-tipos ids tipos amb))
                 (resultado (tipo-de-expresion cuerpo local registros)))
            (if (hay-aborto? tipos) tipo-aborto resultado))))
      (ref-exp (e) (let ((t (tipo-de-expresion e amb registros)))
                     (if (tipo-aborto? t) tipo-aborto (ref-tipo t))))
      (deref-exp (e)
        (let ((t (tipo-de-expresion e amb registros)))
          (if (tipo-aborto? t) tipo-aborto
              (cases tipo t
                (ref-tipo (contenido) contenido)
                (else (eopl:error 'deref "Se esperaba tipo ref(T) y se encontro ~a"
                                  (tipo->texto t)))))))
      (set-exp (referencia valor)
        (let ((tr (tipo-de-expresion referencia amb registros))
              (tv (tipo-de-expresion valor amb registros)))
          (if (tipo-aborto? tr) tipo-aborto
              (cases tipo tr
                (ref-tipo (contenido)
                  (begin (exigir-tipo tv contenido 'set)
                         (if (tipo-aborto? tv) tipo-aborto (unit-tipo))))
                (else (eopl:error 'set "Se esperaba tipo ref(T) y se encontro ~a"
                                  (tipo->texto tr)))))))
      (begin-exp (primera resto) (tipo-de-secuencia (cons primera resto) amb registros))
      (if-exp (prueba entonces pruebas ramas alternativa)
        (begin (exigir-tipo (tipo-de-expresion prueba amb registros) (bool-tipo) 'if)
               (unificar-tipos (tipo-de-expresion entonces amb registros)
                                (tipo-rama-elif pruebas ramas alternativa amb registros) 'if)))
      (while-exp (prueba cuerpo)
        (begin (exigir-tipo (tipo-de-expresion prueba amb registros) (bool-tipo) 'while)
               (tipo-de-expresion cuerpo amb registros) (unit-tipo)))
      (prim-exp (prim args)
        (let* ((tipos (tipos-de-expresiones args amb registros))
               (resultado (tipo-de-primitiva prim tipos)))
          (if (hay-aborto? tipos) tipo-aborto resultado)))
      (proc-exp (ids tipos cuerpo)
        (begin (validar-tipos-declarados! tipos registros)
               (let ((tipo-cuerpo
                      (tipo-de-expresion cuerpo
                                          (extender-amb-tipos ids tipos amb)
                                          registros)))
                 (proc-tipo tipos tipo-cuerpo))))
      (apply-exp (rator rands)
        (let ((tr (tipo-de-expresion rator amb registros))
              (ta (tipos-de-expresiones rands amb registros)))
          (if (tipo-aborto? tr) tipo-aborto
              (cases tipo tr
                (proc-tipo (parametros resultado)
                  (begin (exigir-aridad 'apply ta (length parametros))
                         (verificar-argumentos! ta parametros)
                         (if (hay-aborto? ta) tipo-aborto resultado)))
                (else (eopl:error 'apply
                                  "Se esperaba un tipo de procedimiento y se encontro ~a"
                                  (tipo->texto tr)))))))
      (letrec-exp (retornos nombres ids-lista tipos-lista cuerpos cuerpo)
        (tipo-de-letrec retornos nombres ids-lista tipos-lista cuerpos cuerpo amb registros))
      (atomic-exp (cuerpo id manejador)
        (unificar-tipos (tipo-de-expresion cuerpo amb registros)
                         (tipo-de-expresion manejador
                                             (extender-amb-tipos (list id)
                                                                 (list (string-tipo)) amb)
                                             registros)
                         'atomic))
      (abort-exp (e) (begin (exigir-tipo (tipo-de-expresion e amb registros)
                                          (string-tipo) 'abort) tipo-aborto))
      (new-exp (nombre campos exps) (tipo-de-nuevo nombre campos exps amb registros))
      (field-exp (e campo)
        (let ((t (tipo-de-expresion e amb registros)))
          (if (tipo-aborto? t) tipo-aborto
              (cases tipo t
                (registro-tipo (nombre)
                  (tipo-campo (buscar-registro registros nombre 'field) campo 'field))
                (else (eopl:error 'field
                                  "Se esperaba un tipo de registro y se encontro ~a"
                                  (tipo->texto t))))))))))
```

**Estrategia de demostración:** análisis de casos e inducción sobre la estructura recorrida.

**Demostración.**

- **Caso base.** Por inducción sobre el árbol, los literales tienen su tipo básico y una variable obtiene el tipo de la ligadura visible.
- **Paso inductivo.** Para let y letrec se extiende el ambiente según su alcance. ref, deref y set verifican el contenido. begin revisa toda la secuencia, if unifica las alternativas y while exige condición booleana. Las primitivas y apply verifican aridad y tipos, proc forma una firma. atomic unifica cuerpo y manejador y abort exige cadena. new y field usan la declaración nominal. La hipótesis sobre los hijos y las reglas de propagación de 3.6 justifican cada resultado.
- **Terminación.** Se desciende por subárboles propios y listas finitas. Ni while itera ni letrec ejecuta cuerpos durante el análisis.

**Conclusión:** `tipo-de-expresion` satisface la postcondición bajo la precondición indicada.

---

### 2.94 Corrección de `tipo-del-arbol`

**Especificación.**

- **Tipo:** `tipo-del-arbol : Programa -> Tipo`
- **Pre-condición:** AST de programa válido sintácticamente.
- **Post-condición:** Obtiene el tipo de la expresión principal bajo las declaraciones del programa.

**Código.**

```racket
(define tipo-del-arbol
  (lambda (pgm)
    (cases programa pgm
      (un-programa (declaraciones cuerpo)
        (begin (validar-declaraciones! declaraciones)
               (tipo-de-expresion cuerpo (amb-tipos-vacio) declaraciones))))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Si falla la comprobación de registros no se analiza el cuerpo.
- **Casos restantes.** Con declaraciones válidas se parte del ambiente de tipos vacío y se proporciona la tabla completa al cuerpo. Su tipo es el del programa cerrado.
- **Terminación.** Se verifican declaraciones finitas y un árbol finito.

**Conclusión:** `tipo-del-arbol` satisface la postcondición bajo la precondición indicada.

---

### 2.95 Corrección de `chequear-programa`

**Especificación.**

- **Tipo:** `chequear-programa : Programa -> Programa`
- **Pre-condición:** AST producido por el parser.
- **Post-condición:** Devuelve el mismo árbol únicamente si supera el chequeo.

**Código.**

```racket
(define chequear-programa
  (lambda (pgm) (begin (tipo-del-arbol pgm) pgm)))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Un error en tipo-del-arbol interrumpe la secuencia antes de devolver el árbol.
- **Casos restantes.** Si se obtiene un tipo, la segunda expresión devuelve el argumento original. Ningún paso invoca al evaluador ni modifica el almacén.
- **Terminación.** El chequeo estructural termina antes del retorno directo.

**Conclusión:** `chequear-programa` satisface la postcondición bajo la precondición indicada.

---

### 2.96 Corrección de `interpretar`

**Especificación.**

- **Tipo:** `interpretar : Texto -> Valor`
- **Pre-condición:** Texto fuente finito.
- **Post-condición:** Analiza y verifica el programa antes de iniciar su ejecución en un ambiente vacío.

**Código.**

```racket
(define interpretar
  (lambda (texto)
    (let ((arbol (scan&parse texto)))
      (let ((arbol-validado (chequear-programa arbol)))
        (cases programa arbol-validado
          (un-programa (declaraciones expresion)
                       (begin
                         (inicializar-almacen!)
                         (inicializar-escapes!)
                         (value-of expresion (amb-vacio)))))))))
```

**Estrategia de demostración:** análisis de las evaluaciones finitas y de las salidas del control normal.

**Demostración.**

- **Primer caso.** Si falla la sintaxis o el tipado se interrumpe la secuencia antes de inicializar el almacén o producir salida del programa.
- **Casos restantes.** Con un árbol válido se reinician memoria y escapes. Las declaraciones ya fueron verificadas, por lo que basta evaluar el cuerpo en el ambiente vacío. Su resultado y sus efectos son los del programa.
- **Terminación.** Las fases estáticas son finitas. El retorno normal depende de la terminación de la evaluación.

**Conclusión:** `interpretar` satisface la postcondición bajo la precondición indicada.

---

### 2.97 Corrección de `correr`

**Especificación.**

- **Tipo:** `correr : Texto -> Texto`
- **Pre-condición:** Entrada para interpretar.
- **Post-condición:** Presenta como texto el resultado normal de la ejecución.

**Código.**

```racket
(define correr
  (lambda (texto)
    (expval->texto (interpretar texto))))
```

**Estrategia de demostración:** análisis de las evaluaciones finitas y de las salidas del control normal.

**Demostración.**

- **Primer caso.** Si interpretar falla o diverge no se llega a convertir un resultado.
- **Casos restantes.** Si devuelve un valor, expval->texto elige su representación por variante. La salida previa de print permanece separada del texto retornado.
- **Terminación.** La conversión de un valor finito termina después del retorno de interpretar.

**Conclusión:** `correr` satisface la postcondición bajo la precondición indicada.

---

### 2.98 Corrección de `tipo-del-programa`

**Especificación.**

- **Tipo:** `tipo-del-programa : Texto o Programa -> Texto`
- **Pre-condición:** Texto finito o árbol válido sintácticamente.
- **Post-condición:** Entrega el tipo externo del programa sin evaluar su cuerpo.

**Código.**

```racket
(define tipo-del-programa
  (lambda (entrada)
    (let ((pgm (if (string? entrada) (scan&parse entrada) entrada)))
      (tipo->texto (tipo-del-arbol pgm)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** Una cadena se analiza para obtener el árbol. Un programa ya analizado se usa directamente.
- **Casos restantes.** Ambas rutas confluyen en tipo-del-arbol. Si el chequeo tiene éxito, tipo->texto conserva la estructura del tipo obtenido. Un error se informa antes de formatear el resultado.
- **Terminación.** El análisis opcional, el chequeo y la representación final recorren entradas finitas.

**Conclusión:** `tipo-del-programa` satisface la postcondición bajo la precondición indicada.

---

### 2.99 Corrección de `expval->num`

**Especificación.**

- **Tipo:** `expval->num : Valor -> Número`
- **Pre-condición:** Valor del tipo de datos expval.
- **Post-condición:** Extrae el número sin cambiar su exactitud.

**Código.**

```racket
(define expval->num
  (lambda (valor)
    (cases expval valor
      (num-val (numero) numero)
      (else
       (eopl:error 'expval->num
                   "Se esperaba un numero, se recibio: ~s"
                   valor)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La variante num-val contiene los datos requeridos. La rama correspondiente recupera el número sin cambiar su exactitud.
- **Casos restantes.** Las variantes restantes conducen a eopl:error antes de utilizar un dato de otra clase.
- **Terminación.** El análisis de la variante no recorre estructuras internas.

**Conclusión:** `expval->num` satisface la postcondición bajo la precondición indicada.

---

### 2.100 Corrección de `expval->bool`

**Especificación.**

- **Tipo:** `expval->bool : Valor -> Bool`
- **Pre-condición:** Valor del tipo de datos expval.
- **Post-condición:** Extrae el booleano de la prueba.

**Código.**

```racket
(define expval->bool
  (lambda (valor)
    (cases expval valor
      (bool-val (booleano) booleano)
      (else
       (eopl:error 'expval->bool
                   "Se esperaba un booleano, se recibio: ~s"
                   valor)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La variante bool-val contiene los datos requeridos. La rama correspondiente recupera el booleano de la prueba.
- **Casos restantes.** Las variantes restantes conducen a eopl:error antes de utilizar un dato de otra clase.
- **Terminación.** El análisis de la variante no recorre estructuras internas.

**Conclusión:** `expval->bool` satisface la postcondición bajo la precondición indicada.

---

### 2.101 Corrección de `expval->string`

**Especificación.**

- **Tipo:** `expval->string : Valor -> Texto`
- **Pre-condición:** Valor del tipo de datos expval.
- **Post-condición:** Extrae la cadena sin las comillas del token.

**Código.**

```racket
(define expval->string
  (lambda (valor)
    (cases expval valor
      (string-val (cadena) cadena)
      (else
       (eopl:error 'expval->string
                   "Se esperaba una cadena, se recibio: ~s"
                   valor)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La variante string-val contiene los datos requeridos. La rama correspondiente recupera la cadena sin las comillas del token.
- **Casos restantes.** Las variantes restantes conducen a eopl:error antes de utilizar un dato de otra clase.
- **Terminación.** El análisis de la variante no recorre estructuras internas.

**Conclusión:** `expval->string` satisface la postcondición bajo la precondición indicada.

---

### 2.102 Corrección de `expval->char`

**Especificación.**

- **Tipo:** `expval->char : Valor -> Char`
- **Pre-condición:** Valor del tipo de datos expval.
- **Post-condición:** Extrae el carácter almacenado.

**Código.**

```racket
(define expval->char
  (lambda (valor)
    (cases expval valor
      (char-val (caracter) caracter)
      (else
       (eopl:error 'expval->char
                   "Se esperaba un caracter, se recibio: ~s"
                   valor)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La variante char-val contiene los datos requeridos. La rama correspondiente recupera el carácter almacenado.
- **Casos restantes.** Las variantes restantes conducen a eopl:error antes de utilizar un dato de otra clase.
- **Terminación.** El análisis de la variante no recorre estructuras internas.

**Conclusión:** `expval->char` satisface la postcondición bajo la precondición indicada.

---

### 2.103 Corrección de `expval->proc`

**Especificación.**

- **Tipo:** `expval->proc : Valor -> Lista`
- **Pre-condición:** Valor del tipo de datos expval.
- **Post-condición:** Extrae la lista de parámetros, cuerpo y ambiente capturado, en ese orden.

**Código.**

```racket
(define expval->proc
  (lambda (valor)
    (cases expval valor
      (proc-val (parametros cuerpo ambiente)
        (list parametros cuerpo ambiente))
      (else
       (eopl:error 'expval->proc
                   "Se esperaba un procedimiento, se recibio: ~s"
                   valor)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La variante proc-val contiene los datos requeridos. La rama correspondiente recupera la lista de parámetros, cuerpo y ambiente capturado, en ese orden.
- **Casos restantes.** Las variantes restantes conducen a eopl:error antes de utilizar un dato de otra clase.
- **Terminación.** El análisis de la variante no recorre estructuras internas.

**Conclusión:** `expval->proc` satisface la postcondición bajo la precondición indicada.

---

### 2.104 Corrección de `expval->ref`

**Especificación.**

- **Tipo:** `expval->ref : Valor -> Posición`
- **Pre-condición:** Valor del tipo de datos expval.
- **Post-condición:** Extrae la posición sin leer la celda.

**Código.**

```racket
(define expval->ref
  (lambda (valor)
    (cases expval valor
      (ref-val (posicion) posicion)
      (else
       (eopl:error 'expval->ref
                   "Se esperaba una referencia, se recibio: ~s"
                   valor)))))
```

**Estrategia de demostración:** análisis por casos según las condiciones de la función.

**Demostración.**

- **Primer caso.** La variante ref-val contiene los datos requeridos. La rama correspondiente recupera la posición sin leer la celda.
- **Casos restantes.** Las variantes restantes conducen a eopl:error antes de utilizar un dato de otra clase.
- **Terminación.** El análisis de la variante no recorre estructuras internas.

**Conclusión:** `expval->ref` satisface la postcondición bajo la precondición indicada.

---

## 3. Propiedades adicionales (si aplica)

Incluya en esta sección cualquier propiedad adicional que el
enunciado exija demostrar, por ejemplo:

- **Shadowing de ambientes** (`apply-env`): la ligadura más reciente
  tiene prioridad sobre las anteriores.
- **Secuencialidad de `let*`**: cada ligadura se evalúa en un
  ambiente que incluye las anteriores.
- **Equivalencia semántica** entre dos implementaciones (por ejemplo,
  representación basada en listas vs. basada en procedimientos de un
  mismo TAD).
- **Invariante del almacén**: si $\sigma' = \text{setref!}(\sigma, \ell, v)$,
  entonces $\sigma'(\ell) = v$ y $\sigma'(\ell') = \sigma(\ell')$ para todo
  $\ell' \neq \ell$. La operación que reserva una celda es la única que
  cambia la longitud del almacén.
- **Invariante de la transacción**: sea $\sigma_0$ el almacén al entrar a
  un bloque `atomic` y $\sigma$ el almacén en el momento de abortar. Si
  el registro de la transacción guarda, para cada celda $\ell$ escrita
  dentro del bloque, el valor $\sigma_0(\ell)$ que tenía al entrar, y la
  longitud $|\sigma_0|$, entonces revertir devuelve exactamente
  $\sigma_0$: las celdas registradas recuperan su valor, las que no se
  escribieron nunca cambiaron, y las creadas adentro (posiciones
  $\geq |\sigma_0|$) desaparecen. Demostrar por inducción sobre el
  número de escrituras del bloque, y tratar aparte el caso de una
  transacción hija que confirmó antes de que la padre abortara.
- **Paso por referencia**: el parámetro queda ligado a la misma
  referencia del argumento, de modo que una escritura dentro del
  procedimiento se observa fuera. Contrastar con el paso por valor
  sobre el mismo programa.
- **Solidez de un chequeador de tipos**: si $\Gamma \vdash e : t$ y el
  ambiente de valores $\rho$ concuerda con el ambiente de tipos
  $\Gamma$, entonces $\text{value-of}(e, \rho)$ es un valor de tipo
  $t$. Precisar primero qué significa la concordancia entre $\rho$ y
  $\Gamma$.

Cada propiedad debe enunciarse formalmente y demostrarse con el
mismo rigor que las funciones anteriores.

### 3.1 Shadowing y ligaduras paralelas del `let`

**Proposición.** Para todo $\rho$, $x$ y valores,
$([\,x = v\,]\,[\,x = w\,]\rho)(x) = v$; y en
`let x1 = e1, ..., xk = ek in e end` cada $e_i$ se evalúa en el
ambiente **exterior** $\rho$, no en uno que contenga a $x_1, \ldots, x_{i-1}$.

**Demostración.** La primera parte es el caso inductivo de 2.1 con
$x \in \vec{y}$: `buscar-amb` encuentra $x$ en el marco más externo y
no baja a $\rho'$. Para la segunda, `value-of` sobre `let-exp` calcula
`(evaluar-lista exps amb)` con el `amb` recibido (2.2) y solo después
construye `(extender-amb ids valores amb)`; ninguna $e_i$ ve el marco
nuevo. Es el `let` paralelo de EOPL, no el `let*` secuencial. Ejemplo
6 del informe de AST:
`let x = 1 in let x = 2, y = x in y end end` vale `1`.

**Observación.** En un mismo marco con identificadores repetidos,
`posicion` devuelve la primera aparición, así que
`let x = 1, x = 2 in x end` vale `1`. El enunciado no prohíbe la
repetición; el comportamiento queda determinado por el lema de 2.1.

### 3.2 Invariante del almacén

**Proposición.** Si $0 \leq \ell < n$ y
$\sigma' = \text{actualizar-ref!}(\sigma, \ell, v)$, entonces
$\sigma'(\ell) = v$, $\sigma'(\ell') = \sigma(\ell')$ para todo
$\ell' \neq \ell$ y $|\sigma'| = |\sigma|$. Si
$(\ell, \sigma') = \text{nuevo-ref}(\sigma, v)$, entonces
$\ell = |\sigma|$, $|\sigma'| = |\sigma| + 1$, $\sigma'(\ell) = v$ y
$\sigma'(\ell') = \sigma(\ell')$ para $\ell' < |\sigma|$.

**Demostración.** `actualizar-ref!` hace un único `vector-set!` en
$\ell$ (2.7) y no toca `siguiente-posicion`. `nuevo-ref` duplica la
capacidad si el vector está lleno (`aumentar-capacidad!` copia las
posiciones $0 \ldots$ capacidad$-1$ con un ciclo cuya cota es
capacidad$-$posición, así que las celdas existentes no cambian),
escribe en $n$ y suma 1 a $n$. Las únicas operaciones que cambian
$|\sigma|$ son `nuevo-ref` (la reserva, que siempre aumenta) y
`descartar-desde!`, que solo la llama `revertir-transaccion!` y que
devuelve $|\sigma|$ al límite de la transacción (sección 3.3). La
capacidad del vector no es parte del estado observable: solo importan
las posiciones $< n$.

### 3.3 Invariante de la transacción

Este es el resultado central: **al revertir, el almacén queda
idéntico al que había al entrar al bloque `atomic`.**

**Notación.** La pila es $\langle L_1, B_1 \rangle, \ldots, \langle L_t, B_t \rangle$
($t$ es la cima). Para cada marco $k$, $\sigma_k$ es el almacén en el
momento en que se abrió, así que $L_k = |\sigma_k|$. La **bitácora
efectiva** del marco $k$ junta su bitácora con las de los marcos
abiertos después, dando prioridad a la más antigua:

$$
E_k(\ell) =
\begin{cases}
B_j(\ell) & \text{si } j = \min\{\, i \geq k \mid \ell \in \text{dom}(B_i)\,\} \text{ existe} \\
\text{indefinido} & \text{si no}
\end{cases}
$$

**Invariante $I$.** Para todo marco $k$ de la pila:

1. $L_1 \leq L_2 \leq \cdots \leq L_t \leq |\sigma|$;
2. las posiciones de $B_k$ son distintas y $\text{dom}(B_k) \subseteq [0, L_k)$;
3. para todo $\ell < L_k$:
   $\sigma_k(\ell) = E_k(\ell)$ si $\ell \in \text{dom}(E_k)$, y
   $\sigma_k(\ell) = \sigma(\ell)$ si no.

En palabras: deshaciendo con las bitácoras de $k$ hacia arriba se
recupera, celda por celda, el almacén que había al abrir $k$.

**Teorema.** Si $I$ vale y se ejecuta `revertir-transaccion!` sobre la
cima $t$, el almacén resultante es exactamente $\sigma_t$: mismo
tamaño y mismo contenido en cada celda.

**Demostración del teorema.** En la cima, $E_t = B_t$ (no hay marcos
más arriba). Por 2.9, para cada $\ell \in \text{dom}(B_t)$ la celda
queda en $B_t(\ell) = E_t(\ell) = \sigma_t(\ell)$ por $I$.3. Para
$\ell < L_t$ fuera de $\text{dom}(B_t)$ la celda no se toca y
$\sigma(\ell) = \sigma_t(\ell)$ por $I$.3. Por $I$.2 no se escribe
ninguna celda $\geq L_t$. Finalmente `descartar-desde!` deja
$|\sigma| = L_t = |\sigma_t|$. Así el almacén coincide con $\sigma_t$
en tamaño y en todas las celdas. $\blacksquare$

**Lema: $I$ se conserva.** Inducción sobre el número de operaciones
del almacén ejecutadas desde que se abrió la primera transacción
(escrituras, reservas, aperturas, confirmaciones y reversiones). Al
principio la pila está vacía y $I$ vale trivialmente. Paso inductivo,
por casos según la operación:

- **Escritura en $\ell$** (`actualizar-ref!`, cima $t$). Es el caso
  principal de la inducción sobre el número de escrituras.
  - Si $\ell \geq L_t$: por $I$.1, $\ell \geq L_k$ para todo $k$, y
    $I$.3 no habla de $\ell$. Nada que probar.
  - Si $\ell < L_t$ y $\ell \in \text{dom}(B_t)$: no se registra nada.
    Para todo $k$ con $\ell < L_k$ se tiene $\ell \in \text{dom}(E_k)$
    (porque $B_t$ entra en $E_k$), así que $I$.3 no depende de
    $\sigma(\ell)$.
  - Si $\ell < L_t$ y $\ell \notin \text{dom}(B_t)$: se agrega
    $(\ell \,.\, \sigma(\ell))$ a $B_t$ **antes** de escribir (2.7).
    Para la cima, $\ell \notin \text{dom}(E_t)$ antes, y por $I$.3
    $\sigma(\ell) = \sigma_t(\ell)$: el valor registrado es el correcto.
    Para un marco $k < t$ con $\ell < L_k$: si $\ell$ ya estaba en
    $\text{dom}(E_k)$ por un $B_j$ con $j < t$, ese $B_j$ tiene
    prioridad y $E_k(\ell)$ no cambia; si no estaba, $I$.3 decía
    $\sigma_k(\ell) = \sigma(\ell)$, y ahora $E_k(\ell) = B_t(\ell) = \sigma(\ell) = \sigma_k(\ell)$. $I$.2 se mantiene porque
    $\ell < L_t$ y $\ell$ no estaba.
- **Reserva** (`nuevo-ref`): la celda nueva es $|\sigma| \geq L_k$
  para todo $k$, así que no afecta $I$.3; $|\sigma|$ crece, $I$.1 se
  mantiene.
- **Apertura** (`abrir-transaccion!`): nuevo marco
  $\langle |\sigma|, \emptyset \rangle$ con $\sigma_{t+1} = \sigma$.
  $I$.3 para él es $\sigma(\ell) = \sigma(\ell)$. Para los demás,
  $E_k$ no cambia porque $B_{t+1}$ es vacía. $I$.1: $L_{t+1} = |\sigma| \geq L_t$.
- **Reversión de la cima** (`revertir-transaccion!`): por el teorema
  el almacén vuelve a $\sigma_t$ y $|\sigma| = L_t \geq L_k$ ($I$.1).
  Para $k < t$ y $\ell < L_k$: si $\ell \in \text{dom}(E_k)$ sin
  contar $B_t$, nada cambia. Si $\ell$ solo estaba por $B_t$, ahora
  $\sigma(\ell) = B_t(\ell) = E_k(\ell) = \sigma_k(\ell)$ y $\ell$ sale
  de $\text{dom}(E_k)$, que es lo que pide $I$.3. Si no estaba en
  ninguno, la celda no se tocó.
- **Confirmación de una hija** (`confirmar-transaccion!` con padre
  $p = t - 1$). **Este es el caso que pide tratar aparte el
  enunciado.** El almacén no cambia. La nueva bitácora del padre es
  $B_p' = B_p \cup \{\,(\ell \,.\, v) \in B_t \mid \ell < L_p, \ell \notin \text{dom}(B_p)\,\}$
  (2.8), y el marco $t$ desaparece. Para todo $k \leq p$ y todo
  $\ell < L_k \leq L_p$, la nueva $E_k'(\ell)$ busca en
  $B_k, \ldots, B_{p-1}, B_p'$; como $B_p'$ contiene las entradas de
  $B_t$ con $\ell < L_p$ que $B_p$ no tenía, y en $E_k$ esas mismas
  entradas venían de $B_t$ con menor prioridad que $B_p$, se tiene
  $E_k'(\ell) = E_k(\ell)$ con el mismo dominio en $[0, L_k)$. $I$.3
  se conserva; $I$.2 por 2.8. Las entradas de $B_t$ con
  $L_p \leq \ell < L_t$ (celdas que el padre creó antes de abrir la
  hija) se descartan sin pérdida: el padre las borra al revertir.
- **Confirmación de la transacción exterior** (sin padre): la pila
  queda vacía y $I$ vale trivialmente; los cambios quedan
  definitivos.

$\blacksquare$

**Corolario (hija confirmada, padre aborta).** Si una hija confirma y
después el padre $p$ aborta, el almacén vuelve a $\sigma_p$,
deshaciendo también lo que escribió la hija: por el lema, tras la
confirmación $E_p$ ya incluye las entradas de la hija, y el teorema
aplica al padre. Programa (ejemplo 36 del informe de AST):

```text
let x = ref(0) in
  begin
    atomic
      begin
        atomic set x := 1 onfail (m) unit end;
        abort("padre")
      end
    onfail (m) unit
    end;
    deref(x)
  end
end
```

devuelve `0`.

**Lema (pilas sincronizadas).** Al entrar en la evaluación de cada expresión, durante una ejecución iniciada por `interpretar`,
$|\texttt{pila-escapes}| = |\texttt{pila-transacciones}|$ y el
$k$-ésimo escape es la continuación del `atomic` que abrió el
$k$-ésimo marco. Prueba: `evaluar-atomic` hace
`(abrir-transaccion!)` y empuja su escape juntos; al terminar bien
saca el escape y confirma juntos; `ejecutar-abort` saca el escape y
revierte juntos antes de saltar. Estas operaciones emparejadas no evalúan expresiones del programa entre los dos cambios de pila.
Por eso `abort` revierte siempre la transacción del `atomic` al que
salta. El manejador se evalúa **después** de que `call-with-current-continuation`
devuelve, cuando ambas pilas ya perdieron el marco de este bloque;
un `abort` dentro del manejador va, entonces, al `atomic` padre
(ejemplo 35 del informe de AST). Si `pila-escapes` está vacía,
`abort` levanta el error `abort fuera de un bloque atomic`.

Confirmación de una hija que escribió la celda 1 cuando el padre ya
tenía registrada la celda 0:

```mermaid
graph LR
  subgraph antes [Pila antes de confirmar la hija]
    P["marco padre: L=2, B={0→1}"]
    H["marco hija: L=2, B={1→1}"]
    H --> P
  end
  subgraph despues [Al confirmar la hija]
    P2["marco padre: L=2, B={0→1, 1→1}"]
  end
  antes -->|heredar-bitacora| despues
```

### 3.4 Efectos reversibles e irreversibles

**Proposición.** `revertir-transaccion!` restaura el almacén
(teorema 3.3) y nada más; en particular la salida de `print` no se
revierte.

**Demostración.** `print-prim` escribe con `display` y `newline` en el
puerto de salida de Racket, que no es parte de $\sigma$ ni de la
pila. Las únicas funciones que modifica `revertir-transaccion!` son
`almacen`, `siguiente-posicion` y `pila-transacciones`. Así, un
`print` dentro de un bloque que aborta ya se ejecutó y su texto queda
en la consola (anexo, ejemplo 8). Es la distinción del enunciado: el
almacén es un efecto **reversible** porque el intérprete lo controla
y puede registrar su estado anterior; la consola es un efecto
**irreversible** porque lo escrito ya salió del programa.

### 3.5 Paso de referencias como argumento

**Proposición.** TxLang-UV pasa los argumentos **por valor**, pero
una referencia es un valor (`ref-val` con una posición). Si un
procedimiento recibe una referencia $\ell$ y escribe en ella, la
escritura se observa fuera, porque el parámetro y el argumento
denotan la misma celda.

**Demostración.** En `apply-exp` los argumentos se evalúan con
`evaluar-lista` y `aplicar-proc` hace
`(extender-amb parametros argumentos amb-clausura)`: el parámetro $r$
queda ligado al mismo `ref-val` $\ell$. `set r := v` evalúa $r$ a
$\ell$ y llama `actualizar-ref!`, que cambia $\sigma(\ell)$ (3.2).
Desde afuera, `deref(c)` con $c$ ligado a $\ell$ lee el valor nuevo.

```text
let f = proc (r: ref(int)) set r := 9 end, c = ref(1) in
  begin apply f (c); deref(c) end
end
```

devuelve `9`. **Contraste con el paso de un `int`:** si el parámetro
es `x: int`, el procedimiento recibe una copia del número; como el
lenguaje no tiene asignación a identificadores (`set` exige
`ref(T)`), no hay forma de cambiar la variable del que llama. A
diferencia de la llamada por referencia de EOPL §4.3, donde el
ambiente liga cada identificador a una referencia y toda variable es
mutable, aquí la mutabilidad es explícita en el tipo: solo cambia lo
que tiene tipo `ref(T)`.

**Valores denotados = valores expresados.** Como los ambientes ligan
identificadores directamente a `expval` (sección 2.1) y no a
referencias, el conjunto de valores denotados es igual al de valores
expresados: `int`, `float`, `bool`, `string`, `char`, `unit`,
procedimientos, referencias y registros. Es la decisión que pide el
enunciado: hay un almacén (como en EXPLICIT-REFS, EOPL §4.2), pero
las variables no son celdas; las celdas solo se crean con `ref`.

### 3.6 Solidez del chequeador de tipos

**Reglas.** $\Gamma$ es el ambiente de tipos y $R$ las declaraciones
de registros; $\bot$ es el tipo de `abort` y $\preceq$ la relación de
2.10. Se omite $R$ salvo en los registros.

$$
\frac{}{\Gamma \vdash n : \texttt{int}}
\qquad
\frac{}{\Gamma \vdash f : \texttt{float}}
\qquad
\frac{}{\Gamma \vdash s : \texttt{string}}
\qquad
\frac{}{\Gamma \vdash c : \texttt{char}}
\qquad
\frac{b \in \{\texttt{true},\texttt{false}\}}{\Gamma \vdash b : \texttt{bool}}
\qquad
\frac{}{\Gamma \vdash \texttt{unit} : \texttt{unit}}
\qquad
\frac{\Gamma(x) = t}{\Gamma \vdash x : t}
$$

$$
\frac{\Gamma \vdash e_i : t_i \ (1 \leq i \leq k) \qquad \Gamma[\vec{x} : \vec{t}\,] \vdash e : t}
     {\Gamma \vdash \texttt{let } \vec{x} = \vec{e} \texttt{ in } e \texttt{ end} : t}
\qquad
\frac{\Gamma \vdash e : t}{\Gamma \vdash \texttt{ref}(e) : \texttt{ref}(t)}
\qquad
\frac{\Gamma \vdash e : \texttt{ref}(t)}{\Gamma \vdash \texttt{deref}(e) : t}
\qquad
\frac{\Gamma \vdash e_1 : \texttt{ref}(t) \qquad \Gamma \vdash e_2 : t' \qquad t' \preceq t}
     {\Gamma \vdash \texttt{set } e_1 \texttt{ := } e_2 : \texttt{unit}}
$$

$$
\frac{\Gamma \vdash e_i : t_i \ (1 \leq i \leq k)}
     {\Gamma \vdash \texttt{begin } e_1; \ldots; e_k \texttt{ end} : t_k}
\qquad
\frac{\Gamma \vdash p_i : t_i \quad t_i \preceq \texttt{bool} \qquad \Gamma \vdash r_i : s_i \qquad s = \sup_{\preceq}\{s_i\}}
     {\Gamma \vdash \texttt{if } p_0 \texttt{ then } r_0 \ \{\texttt{elif } p_i \texttt{ then } r_i\} \texttt{ else } r_e \texttt{ end} : s}
\qquad
\frac{\Gamma \vdash p : t \quad t \preceq \texttt{bool} \qquad \Gamma \vdash e : t'}
     {\Gamma \vdash \texttt{while } p \texttt{ do } e \texttt{ end} : \texttt{unit}}
$$

$$
\frac{\Gamma[\vec{x} : \vec{a}\,] \vdash e : r}
     {\Gamma \vdash \texttt{proc } (\vec{x} : \vec{a}) \ e \texttt{ end} : (\vec{a} \to r)}
\qquad
\frac{\Gamma \vdash f : (\vec{a} \to r) \qquad \Gamma \vdash e_i : t_i \quad t_i \preceq a_i \qquad |\vec{e}| = |\vec{a}|}
     {\Gamma \vdash \texttt{apply } f \ (\vec{e}) : r}
$$

$$
\frac{\Gamma' = \Gamma[\, g_j : (\vec{a}_j \to r_j)\,] \qquad \Gamma'[\vec{x}_j : \vec{a}_j\,] \vdash c_j : s_j \quad s_j \preceq r_j \qquad \Gamma' \vdash e : t}
     {\Gamma \vdash \texttt{letrec } \{ r_j \ g_j (\vec{x}_j : \vec{a}_j) = c_j \} \texttt{ in } e \texttt{ end} : t}
$$

$$
\frac{\Gamma \vdash e : t_1 \qquad \Gamma[m : \texttt{string}\,] \vdash h : t_2 \qquad t = \sup_{\preceq}\{t_1, t_2\}}
     {\Gamma \vdash \texttt{atomic } e \texttt{ onfail } (m) \ h \texttt{ end} : t}
\qquad
\frac{\Gamma \vdash e : t \quad t \preceq \texttt{string}}
     {\Gamma \vdash \texttt{abort}(e) : \bot}
$$

$$
\frac{R(P) = \{c_i : t_i\} \qquad (c'_j)_j \text{ es permutación de } (c_i)_i \qquad \Gamma \vdash e_j : t'_j \quad t'_j \preceq t_{c'_j}}
     {\Gamma \vdash \texttt{new } P \ \{ c'_j = e_j \} : P}
\qquad
\frac{\Gamma \vdash e : P \qquad R(P) \ni c : t}
     {\Gamma \vdash \texttt{field}(e, c) : t}
$$

**Primitivas** ($\nu \in \{\texttt{int}, \texttt{float}\}$; los dos
operandos deben tener **el mismo** tipo numérico):

$$
\frac{\Gamma \vdash e_1 : \nu \quad \Gamma \vdash e_2 : \nu}{\Gamma \vdash \odot(e_1, e_2) : \nu}\ \odot \in \{+,-,*,/\}
\qquad
\frac{\Gamma \vdash e_1 : \texttt{int} \quad \Gamma \vdash e_2 : \texttt{int}}{\Gamma \vdash \%(e_1, e_2) : \texttt{int}}
\qquad
\frac{\Gamma \vdash e_1 : \nu \quad \Gamma \vdash e_2 : \nu}{\Gamma \vdash \lessgtr(e_1, e_2) : \texttt{bool}}\ \lessgtr \in \{<,>,\leq,\geq\}
$$

$$
\frac{\Gamma \vdash e_1 : t \quad \Gamma \vdash e_2 : u \quad (t\preceq u \lor u\preceq t)}{\Gamma \vdash \texttt{==}(e_1, e_2) : \texttt{bool}}
\qquad
\frac{\Gamma \vdash e_1 : \texttt{bool} \quad \Gamma \vdash e_2 : \texttt{bool}}{\Gamma \vdash \texttt{and}(e_1, e_2) : \texttt{bool}}
\qquad
\frac{\Gamma \vdash e : \texttt{bool}}{\Gamma \vdash \texttt{not}(e) : \texttt{bool}}
$$

$$
\frac{\Gamma \vdash e_1 : \texttt{string} \quad \Gamma \vdash e_2 : \texttt{string}}{\Gamma \vdash \texttt{concat}(e_1, e_2) : \texttt{string}}
\qquad
\frac{\Gamma \vdash e : \texttt{string}}{\Gamma \vdash \texttt{length}(e) : \texttt{int}}
\qquad
\frac{\Gamma \vdash e : t}{\Gamma \vdash \texttt{to-string}(e) : \texttt{string}}
\qquad
\frac{\Gamma \vdash e : \texttt{string}}{\Gamma \vdash \texttt{to-number}(e) : \texttt{int}}
\qquad
\frac{\Gamma \vdash e : t}{\Gamma \vdash \texttt{print}(e) : \texttt{unit}}
$$

Las reglas de `!=` y `or` tienen las mismas premisas y el mismo tipo de
resultado que las de `==` y `and`, respectivamente. Las reglas anteriores
dan el resultado ordinario. Para los abortos se aplican estas precisiones:

- $\bot \preceq t$ expresa que una evaluación que aborta no entrega un
  valor incompatible con el contexto. No exime de comprobar el resto del
  programa. Por ejemplo, `begin abort("x"); +(true,1) end` se rechaza.
- En `let`, `begin`, primitivas y aplicaciones, un argumento o elemento
  que necesariamente aborta impide completar la evaluación normal.
  El chequeador propaga $\bot$ desde las ligaduras, los elementos de la
  secuencia, el operador o los argumentos, según corresponda. También lo
  propaga al crear o leer una referencia, al asignar y al seleccionar un
  campo si la evaluación necesaria tiene ese tipo.
- En `if` se unifican todas las ramas, incluido `else`. En `atomic` se
  unifican cuerpo y manejador. Si $t$ es el tipo que sí puede retornar,
  $\sup_{\preceq}\{\bot,t\}=t$. Por eso `if true then 1 else abort("x") end`
  y `atomic abort("x") onfail (m) 3 end` tienen tipo `int`.
- `proc () abort("x") end` tiene tipo $(\,\to\bot)$, pues crear la
  clausura no ejecuta su cuerpo. El ciclo conserva `unit` como tipo de
  retorno normal y `new` conserva el nombre del registro tras comprobar
  sus campos. El tipo estático no garantiza que haya retorno.

**Concordancia.** Sea $\Sigma$ el mapa de las posiciones ocupadas a sus
tipos, con $\operatorname{dom}(\Sigma)=\{0,\ldots,|\sigma|-1\}$. Para
cada tipo $t$, $V_\Sigma[t]$ contiene sus valores admisibles. En los
tipos básicos se usa el constructor correspondiente, distinguiendo los
enteros exactos de los flotantes. El tipo $\bot$ no contiene valores.

$$
V_\Sigma[\texttt{ref}(t)]=
\{\,\texttt{ref-val}(\ell)\mid 0\leq\ell<|\sigma|
\land \Sigma(\ell)=t\,\}.
$$

Un registro pertenece a su tipo nominal si contiene exactamente sus campos
y cada valor pertenece al tipo declarado para ese campo. Una clausura de
tipo $(\vec a\to r)$ conserva un ambiente que concuerda con el de su
definición y su cuerpo tiene tipo $s\preceq r$ al agregar los parámetros
$\vec a$. En un marco recursivo se comprueban las firmas y los cuerpos
bajo el mismo marco de tipos, sin desplegar llamadas recursivas.

Escribimos $V[t]$ cuando $\Sigma$ queda fijado por el contexto. La
concordancia del ambiente exige los mismos nombres visibles en $\rho$
y $\Gamma$, con $\rho(x)\in V_\Sigma[\Gamma(x)]$ para cada uno. La del
almacén exige $\sigma(\ell)\in V_\Sigma[\Sigma(\ell)]$ para cada
posición ocupada. Así, una dirección válida que guarda un entero no
puede usarse como referencia a un booleano.

**Teorema (solidez).** Si $\Gamma \vdash e : t$ y $\rho, \sigma$
concuerdan con $\Gamma, \Sigma$, entonces $\text{value-of}(e, \rho)$
hace una de estas cosas:

1. devuelve $v \in V[t]$ con un almacén que concuerda con una
   extensión de $\Sigma$ (si $t = \bot$, este caso no ocurre);
2. salta, por `abort`, al `atomic` más cercano;
3. no termina (un `while` o una recursión sin cota);
4. levanta uno de los errores de ejecución que los tipos no
   descartan: división o resto por cero, `to-number` con un texto
   fuera de $E$ (2.6), o `abort` sin `atomic` alrededor.

Nunca ocurre un error de tipo en ejecución: ni `expval->num` sobre un
booleano, ni una prueba de `if` no booleana, ni `deref` de algo que no
es referencia, ni un campo inexistente.

**Demostración.** Para cada ejecución finita se razona por inducción en
la altura de su derivación de evaluación, partiendo del juicio de tipo.
La hipótesis se aplica a las subevaluaciones efectivamente realizadas,
incluidos los cuerpos de funciones llamadas. Una subevaluación normal
transmite al paso siguiente el almacén y su tipado extendido. Un error
o salto interrumpe los pasos pendientes, salvo el manejo explícito de
`abort` en `atomic`. Una ejecución infinita corresponde al tercer caso.

- *Literales y variables:* el valor es del tipo por construcción y,
  para $x$, por la concordancia y 2.1.
- *`let` y `begin`: las ligaduras se evalúan en el ambiente exterior y sus valores concuerdan con el marco añadido. La secuencia transmite el estado en orden y devuelve el último valor si todos los pasos retornan.
- *`proc` y `letrec`: la clausura conserva el ambiente de definición. En el grupo recursivo cada cuerpo se comprueba con todas las firmas visibles. Consultar un nombre reconstruye la clausura con ese mismo marco.
- *`while`: una prueba falsa devuelve `unit` y conserva los efectos de la prueba. Una verdadera evalúa el cuerpo y repite con el nuevo estado, como se demuestra en 2.4.
- *`ref` y `deref`: reservar extiende el tipado con la posición libre y el tipo del valor inicial. Leer una dirección de tipo referencia devuelve el contenido del tipo que le asigna el mapa de celdas.
- *`new` y `field`: la comprobación nominal asocia cada nombre único con un valor del tipo declarado. La búsqueda conserva esa asociación incluso cuando los campos llegan en otro orden.
- *`if`:* cada prueba que retorna normalmente entrega un `bool`,
  así que `expval->bool` no falla (2.3), y la rama elegida da un
  valor de tipo $s_i \preceq s$.
- *`set`:* $e_1$ da $\ell$ con $\Sigma(\ell) = t$ y $e_2$ da un valor
  de $t$; la escritura mantiene la concordancia del almacén (3.2).
  Esto falla si $\preceq$ fuera covariante en `ref` (contraejemplo en
  2.10); por eso la regla es invariante allí.
- *`apply`:* por hipótesis de inducción $f$ da una clausura con
  parámetros $\vec{a}$ y los argumentos están en $V[a_i]$; el ambiente
  extendido concuerda con $\Gamma[\vec{x} : \vec{a}\,]$, y la hipótesis
  sobre el cuerpo da un valor de tipo $s \preceq r$.
- *`atomic`:* si el cuerpo termina, el valor es de $t_1 \preceq t$. Si
  el cuerpo aborta, por 3.3 el almacén vuelve a $\sigma_t$, que concuerda con
  $\Sigma$, y el manejador se evalúa con $m \in V[\texttt{string}]$, así
  que da un valor de $t_2 \preceq t$.
- *`abort`:* tipo $\bot$; por el lema de pilas sincronizadas salta al
  `atomic` más cercano, o levanta el error del punto 4 si no hay
  ninguno.
- *Primitivas:* cada operando está en el $V$ que exige la regla, así
  que los `expval->...` de `aplicar-primitiva` no fallan; los únicos
  errores posibles son los del punto 4.

**Comprobación.** `chequear-programa` se ejecuta en `interpretar`
**antes** de `value-of`, así que un programa mal tipado no se evalúa
ni imprime nada. Los cinco casos con diagnóstico de tipo esperado de
`pruebas-txlang.rkt` muestran el error de cada regla, por ejemplo
`set: Se esperaba tipo bool y se encontro int` (anexo, ejemplo 9).

### 3.7 Decisiones de diseño

- **Léxico.** Espacios, comentarios `// ...` hasta el fin de línea y
  `#| ... |#` se descartan (este último no admite `|` adentro, por la
  forma de las expresiones regulares de SLLGEN). Un `-` pegado a
  dígitos forma un solo número (`-7`, `-2.5`); la resta es `-` seguido
  de `(`. Las cadenas van entre comillas dobles y no tienen secuencias
  de escape; los caracteres se escriben `'a'`. `to-string` y
  `to-number` son tokens con guion.
- **Representación de las cadenas.** El token conserva las comillas
  (`"\"hola\""`); `texto-de-cadena` las quita al evaluar y el valor es
  un `string` de Racket dentro de `string-val`. `length` es
  `string-length`, `concat` es `string-append` y `==` usa `string=?`.
  `to-string` de un valor usa `expval->texto`, la misma función que
  imprime los resultados.
- **Primitivas numéricas.** `int` y `float` no se mezclan: los dos
  operandos de `+ - * /` y de las relacionales deben tener el mismo
  tipo (`+(1, 2.0)` se rechaza). `/` entre enteros trunca hacia cero y
  entre flotantes es real; `%` solo acepta enteros. Dividir por cero
  es un error de ejecución, también con `0.0` (2.5).
- **Relacionales e igualdad: casos límite.** `<=(2.5, 2.5)` es
  `true`; `>(-1, -2)` es `true`. `==` y `!=` exigen tipos comparables según 2.10 en
  ambos lados (`==(1, 1.0)` se rechaza). Las referencias se comparan
  por posición: `==(ref(1), ref(1))` es `false` pero `==(r, r)` es
  `true`. Los registros se comparan campo por campo y los
  procedimientos nunca son iguales.
- **Ambiente frente a EOPL §4.2.** El TAD tiene tres variantes:
  `amb-vacio`, `amb-extendido` (listas paralelas de identificadores y
  valores, un marco por `let` o llamada) y `amb-rec` (para `letrec`).
  Como en EXPLICIT-REFS, el ambiente liga identificadores a valores y
  la mutación pasa por un almacén separado; a diferencia de la
  representación de EOPL, un marco tiene varias ligaduras a la vez.
- **Almacén frente a EOPL §4.3.** El almacén es un vector que duplica
  su capacidad, con `siguiente-posicion` como tamaño lógico (3.2).
  No se usa llamada por referencia implícita: las variables no son celdas
  (3.5). Las celdas creadas dentro de una transacción que aborta se
  liberan al bajar `siguiente-posicion` al límite (3.3).
- **Ambientes recursivos (`letrec`).** `amb-rec` guarda nombres,
  parámetros y cuerpos, y construye la clausura **cuando se busca** el
  nombre, cerrándola sobre el propio marco recursivo (2.1). Así todas
  las funciones de un mismo `letrec` se ven entre sí (recursión
  mutua) sin crear ciclos en la estructura del ambiente. En el
  chequeador, los tipos declarados de todas las funciones entran al
  ambiente de tipos antes de chequear los cuerpos.
- **`unparse`.** Recorre el AST con un `cases` por constructor y
  produce texto en la sintaxis concreta, incluidos tipos y
  anotaciones de tipo. Su especificación es
  `scan&parse(unparse(a)) = a` para todo AST `a` obtenido del parser con literales finitos; se demuestra por
  inducción estructural sobre `a`, con un caso por constructor en el
  que cada subárbol se imprime en la posición que le da la gramática,
  y se comprobó en los 42 ejemplos del informe de AST y en las
  pruebas de ida y vuelta de `pruebas-txlang.rkt`.
- **Pruebas.** `pruebas-txlang.rkt` tiene 62 pruebas: las 2 del
  docente, programas de las dos entregas con su salida esperada
  (incluidos casos límite: división por cero, `to-number` inválido,
  reversión de celdas creadas adentro, hija que aborta, hija que
  confirma y padre que aborta, y `abort` dentro de un manejador) y 5
  programas mal tipados con el error esperado. `pruebas-registros.rkt`
  cubre los registros, incluidos campos faltantes o sobrantes, y
  `ejemplos-anexo.rkt` corre los 10 ejemplos del anexo.

---

## 4. Referencias

- Friedman, D. P., & Wand, M. *Essentials of Programming Languages*,
  3.ª ed., MIT Press, 2008. Secciones 1.2 y 1.3 (recursión
  estructural y su corrección), 2.2 y 3.2 (ambientes), 3.4
  (`letrec`), 4.2 (EXPLICIT-REFS), 4.3 (IMPLICIT-REFS) y 7.3
  (chequeo de tipos).
- Enunciado del proyecto final: *Construcción interpretador TxLang-UV*,
  C. A. Delgado S., Universidad del Valle, 2026.
- Documentación de Racket: `#lang eopl`
  (https://docs.racket-lang.org/eopl/) y
  `call-with-current-continuation`
  (https://docs.racket-lang.org/reference/cont.html).
