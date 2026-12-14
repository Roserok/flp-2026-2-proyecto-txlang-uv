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
Las funciones se analizan en el orden en que las usa el intérprete:
ambiente, evaluación, primitivas, almacén y transacciones, y tipos.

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
; posicion : simbolo × (list-of simbolo) -> (int | #f)
; Proposito: indice de la primera aparicion de id en lista, o #f.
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

; buscar-amb : ambiente × simbolo -> expval
; Proposito: valor ligado a id en amb, o error si no esta ligado.
(define buscar-amb
  (lambda (amb id)
    (cases ambiente amb
      (amb-vacio ()
        (eopl:error 'buscar-amb "variable no ligada: ~s" id))
      (amb-extendido (ids vals amb-anterior)
        (let ((pos (posicion id ids)))
          (if pos
              (list-ref vals pos)
              (buscar-amb amb-anterior id))))
      (amb-rec (nombres ids-lista cuerpos amb-anterior)
        (let ((pos (posicion id nombres)))
          (if pos
              (proc-val (list-ref ids-lista pos) (list-ref cuerpos pos) amb)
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

### 2.2 Corrección de `evaluar-lista` y `evaluar-secuencia`

**Especificación.**

- **Tipo:** `evaluar-lista : (list-of expresion) × ambiente -> (list-of expval)`;
  `evaluar-secuencia : (list-of expresion) × ambiente -> expval`.
- **Pre-condición:** para `evaluar-secuencia`, la lista no es vacía
  (`begin-exp` siempre tiene `primera`; el intérprete llama con
  `(cons primera resto)`).
- **Post-condición:** con $(e_1, \ldots, e_k)$ y $\rho$,
  `evaluar-lista` devuelve $(v_1, \ldots, v_k)$ con
  $v_i = \text{value-of}(e_i, \rho)$ evaluadas **de izquierda a
  derecha**, de modo que los efectos sobre el almacén y la consola
  ocurren en ese orden. `evaluar-secuencia` hace lo mismo y devuelve
  $v_k$.

**Código.**

```racket
(define evaluar-lista
  (lambda (expresiones amb)
    (if (null? expresiones)
        '()
        (let ((primero (value-of (car expresiones) amb)))
          (cons primero
                (evaluar-lista (cdr expresiones) amb))))))

(define evaluar-secuencia
  (lambda (expresiones amb)
    (if (null? (cdr expresiones))
        (value-of (car expresiones) amb)
        (begin
          (value-of (car expresiones) amb)
          (evaluar-secuencia (cdr expresiones) amb)))))
```

**Demostración.** Recursión estructural sobre la lista.

- *Caso base de `evaluar-lista`* ($k = 0$): devuelve `'()`, la lista
  vacía de valores, sin efectos.
- *Caso inductivo de `evaluar-lista`* ($k \geq 1$): el `let` evalúa
  $e_1$ **antes** de entrar al cuerpo, así que $v_1$ y sus efectos
  ocurren primero. Por hipótesis de inducción la llamada sobre
  $(e_2, \ldots, e_k)$ devuelve $(v_2, \ldots, v_k)$ en orden, sobre el
  almacén que dejó $e_1$. El `cons` da $(v_1, \ldots, v_k)$. El `let`
  es necesario: el orden de evaluación de los argumentos de `cons` no
  lo fija el lenguaje.
- *Caso base de `evaluar-secuencia`* ($k = 1$): devuelve
  $\text{value-of}(e_1, \rho) = v_1 = v_k$.
- *Caso inductivo de `evaluar-secuencia`* ($k \geq 2$): `begin` evalúa
  $e_1$, descarta su valor y, por hipótesis de inducción, la llamada
  sobre $(e_2, \ldots, e_k)$ evalúa el resto en orden y devuelve $v_k$.
- **Terminación.** La longitud de la lista decrece en 1 en cada
  llamada. (La terminación de cada $\text{value-of}(e_i, \rho)$ es la
  de la expresión misma; esta función no agrega ciclos.)

**Conclusión:** las dos funciones son correctas respecto a su
especificación. `let-exp`, `prim-exp`, `apply-exp` y `new-exp` usan
`evaluar-lista`, así que todas sus subexpresiones se evalúan en el
ambiente $\rho$ recibido y de izquierda a derecha; en particular las
ligaduras de un `let` no se ven entre sí (sección 3.1).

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
(define prueba->bool
  (lambda (valor quien)
    (expval->bool valor)))

(define evaluar-elifs
  (lambda (pruebas ramas rama-else amb)
    (cond
      ((null? pruebas)
       (value-of rama-else amb))
      ((prueba->bool (value-of (car pruebas) amb) 'elif)
       (value-of (car ramas) amb))
      (else
       (evaluar-elifs (cdr pruebas) (cdr ramas) rama-else amb)))))
```

**Demostración.** Recursión estructural sobre `pruebas`.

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
- **Terminación.** La longitud de `pruebas` decrece en 1.

`if-exp` evalúa su prueba principal con la misma `prueba->bool` y
delega en esta función, así que el `if` completo elige la primera rama
verdadera. Con el chequeador, el caso de error no ocurre: la regla
de `if` exige `bool` en cada prueba (sección 3.6).

**Conclusión:** `evaluar-elifs` es correcta respecto a su
especificación.

---

### 2.4 Corrección de `ejecutar-while`

**Especificación.**

- **Tipo:** `ejecutar-while : expresion × expresion × ambiente -> expval`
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

Sea $P(s)=(b,s')$ la evaluación normal de la prueba y $C(s')$ el estado después del cuerpo.
El estado $s_j$ corresponde al comienzo de la prueba tras $j$ vueltas
completas. El invariante es

$$
\operatorname{Inv}(j,s)\equiv s=s_j \land
\forall i<j,\ \exists s'_i:\ P(s_i)=(\mathrm{true},s'_i)
\land C(s'_i)=s_{i+1}.
$$

- **Caso base.** Con $j=0$ el estado es $s_0$ y no hay pruebas anteriores.
- **Salida.** Si $P(s_j)=(\mathrm{false},s'_j)$ se devuelve `unit` en
  $s'_j$, conservando incluso los efectos de la última condición.
- **Paso inductivo.** Si $P(s_j)=(\mathrm{true},s'_j)$, el cuerpo parte
  de $s'_j$ y la llamada recursiva recibe $s_{j+1}=C(s'_j)$. Se conserva
  el invariante. Si una evaluación aborta o falla, no se inicia la
  siguiente vuelta.
- **Terminación.** Si cada evaluación requerida termina normalmente y
  existe $\mu(s_j)\in\mathbb N$ tal que $\mu(s_{j+1})<\mu(s_j)$ en cada
  vuelta, solo puede haber un número finito de vueltas. En la prueba de
  `pruebas-txlang.rkt` con `c` inicializada en 0 y límite 3, la medida
  $\mu(s)=\max(0,3-\sigma(\ell_c))$ disminuye en uno por vuelta. Al
  terminar, la celda contiene 3.

Por ejemplo, en `while begin set x := 1; false end do unit end`, con
`x` ligada a una referencia entera, la condición deja 1 en la celda
aunque el cuerpo se ejecute cero veces.

**Conclusión:** el ciclo es parcialmente correcto. Bajo las hipótesis
de terminación anteriores devuelve `unit` al encontrar la primera
prueba falsa.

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

**Demostración** (por casos; no hay recursión):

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
(define solo-digitos?
  (lambda (caracteres)
    (and (not (null? caracteres))
         (letrec ((todos
                   (lambda (cs)
                     (or (null? cs)
                         (and (char<=? #\0 (car cs) #\9)
                              (todos (cdr cs)))))))
           (todos caracteres)))))

(define texto-entero?
  (lambda (texto)
    (let ((caracteres (string->list texto)))
      (if (and (not (null? caracteres))
               (char=? (car caracteres) #\-))
          (solo-digitos? (cdr caracteres))
          (solo-digitos? caracteres)))))
```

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

### 2.7 Corrección de `actualizar-ref!` y `registrar-escritura!`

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
                             (cons (cons posicion (vector-ref almacen posicion))
                                   bitacora))
                            (cdr pila-transacciones)))
                #t)))
        #t)))

(define actualizar-ref!
  (lambda (posicion valor)
    (if (and (integer? posicion)
             (>= posicion 0)
             (< posicion siguiente-posicion))
        (begin
          (registrar-escritura! posicion)
          (vector-set! almacen posicion valor)
          valor)
        (eopl:error 'actualizar-ref! "Referencia invalida: ~s" posicion))))
```

**Demostración** (por casos):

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
       (heredar-bitacora (cdr entradas) limite-padre
                         (cons (car entradas) bitacora-padre)))
      (else
       (heredar-bitacora (cdr entradas) limite-padre bitacora-padre)))))
```

`confirmar-transaccion!` saca la cima y, si queda un padre, lo
reemplaza por
`(una-transaccion limite-padre (heredar-bitacora (reverse bitacora-hija) limite-padre bitacora-padre))`;
si no queda padre, la bitácora se descarta.

**Demostración.** Recursión estructural sobre `entradas`, con
acumulador.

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
confirmó (ejemplo 27 del informe de AST, resultado `0`). La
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

(define restaurar-bitacora!
  (lambda (bitacora)
    (if (null? bitacora)
        #t
        (begin
          (vector-set! almacen (car (car bitacora)) (cdr (car bitacora)))
          (restaurar-bitacora! (cdr bitacora))))))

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

**Demostración.** Recursión estructural sobre `encontrado`.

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

### 2.11 Corrección de `scan&parse`

**Especificación.**

- **Tipo:** `scan&parse : string -> programa`
- **Pre-condición:** Texto fuente finito.
- **Post-condición:** Acepta las producciones de TxLang-UV con sus cardinalidades y devuelve el AST correspondiente.

**Código.**

```racket
(define scan&parse
  (lambda (texto)
    (validar-programa-forma! (scan&parse/sllgen texto))))
```

**Estrategia de demostración:** inducción sobre las producciones de la gramática y
comprobación de las listas que deben tener al menos un elemento.

**Demostración.**

- **Caso base.** Para el texto `42`, el analizador reconoce un entero,
  construye `lit-exp` y lo incluye en `un-programa` sin declaraciones.
  La validación no modifica el árbol.
- **Caso inductivo.** Si los hijos de una producción se reconocen
  correctamente, SLLGEN los entrega al constructor de esa producción
  en el orden de la gramática. La validación recorre las declaraciones
  y el cuerpo. Rechaza listas obligatorias vacías en `record`, `new`,
  `let`, `letrec` y las primitivas, incluso en expresiones anidadas.
  Por ejemplo, `record P {} unit` se rechaza antes del chequeo de tipos.
- **Terminación.** El analizador consume tokens de una entrada finita.
  La gramática no tiene recursión izquierda y la validación desciende
  por subárboles propios o consume elementos de listas finitas.

**Conclusión:** `scan&parse` devuelve el árbol de la entrada admitida
o señala el error sin evaluar el programa.

---

### 2.12 Corrección de `unparse`

**Especificación.**

- **Tipo:** `unparse : programa -> string`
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

**Estrategia de demostración:** inducción estructural sobre el programa y sus
subárboles. Sea $U$ la reconstrucción y $P$ el análisis sintáctico.

**Demostración.**

- **Caso base.** Sin declaraciones y con un literal como cuerpo, la
  lista que recibe `unir-con` contiene solo el texto del literal.
  Al analizarlo se recuperan el constructor y el valor originales.
- **Caso inductivo.** Supóngase que $P$ recupera cada subárbol a
  partir de su texto en la posición gramatical correspondiente.
  `unparse-decl-registro` conserva nombres, campos y tipos. En el cuerpo,
  `unparse-expresion` repone los delimitadores de cada constructor y
  conserva el orden de sus operandos. Por ejemplo, en `atomic` separa
  cuerpo y manejador con `onfail` y conserva el identificador ligado.
  El salto de línea entre declaraciones y cuerpo separa los tokens
  sin añadir nodos. Se recuperan así la misma lista y el mismo cuerpo.
- **Terminación.** Se recorre una lista finita de declaraciones.
  Cada invocación recursiva de las funciones de impresión consume un
  elemento de una lista o trabaja con un subárbol de menor tamaño.

**Conclusión:** $P(U(a))=a$ para los árboles de la precondición. La
igualdad es estructural y admite cambios en espacios y comentarios.

---

### 2.13 Corrección de `value-of`

**Especificación.**

- **Tipo:** `value-of : expresion × ambiente -> expval`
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

**Estrategia de demostración:** inducción sobre la altura de una derivación finita
de evaluación. Escribimos $\langle e,\rho,s\rangle\Downarrow(v,s')$
cuando la expresión devuelve $v$ y transforma el estado $s$ en $s'$.

**Demostración.**

- **Caso base.** Los literales crean el valor de su variante, una
  variable obtiene la ligadura visible por 2.1 y `proc` conserva el
  ambiente de definición sin ejecutar el cuerpo. El estado no cambia.
- **Caso inductivo.** Cada subevaluación realizada tiene una derivación
  de menor altura. Aplicamos la hipótesis al estado que recibe cada una.
  - En `let` los valores se obtienen en el ambiente exterior antes de
    extenderlo. `letrec` instala las funciones en un marco común.
    `apply` extiende el ambiente capturado con los argumentos evaluados.
  - `begin` conserva el último valor. `if` y `elif` seleccionan la
    primera rama verdadera o la alternativa. `while` sigue el invariante
    de 2.4. Las primitivas reciben los valores obtenidos en orden.
  - `ref` reserva una posición, `deref` lee su contenido y `set` lo
    actualiza y devuelve `unit`. `new` asocia cada nombre con el valor
    del mismo índice y `field` recupera ese valor por nombre.
  - `atomic` confirma o ejecuta el manejador tras la reversión. `abort`
    interrumpe las subevaluaciones pendientes según 2.14 y 2.15.
- **Terminación.** Las listas y subárboles son finitos. La aplicación
  recursiva puede volver al mismo cuerpo y un ciclo puede repetir su
  prueba. Para garantizar el retorno se requiere además que las llamadas
  y las iteraciones terminen, por ejemplo mediante una medida natural
  estrictamente decreciente.

**Conclusión:** `value-of` es parcialmente correcta. En cada retorno
normal produce el valor y el estado final de la derivación.

---

### 2.14 Corrección de `evaluar-atomic`

**Especificación.**

- **Tipo:** `evaluar-atomic : Exp × Id × expresion × ambiente -> expval`
- **Pre-condición:** Pilas sincronizadas y cuerpo y manejador de tipos compatibles.
- **Post-condición:** Devuelve el valor del cuerpo al confirmar o el valor del manejador tras revertir.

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

**Estrategia de demostración:** análisis de las dos salidas del cuerpo y aplicación
del invariante transaccional de 3.3.

**Demostración.**

- **Confirmación.** Al entrar se abre un marco y se apila su
  continuación. Si el cuerpo devuelve $v$, se retira la continuación,
  se confirma el marco y `cuerpo-terminado` conserva $v$. El manejador
  no se evalúa. Si existe un padre, la herencia de 2.8 conserva los
  datos que necesitaría para revertir.
- **Aborto.** La continuación recibe `cuerpo-abortado` con el mensaje
  después de la reversión de 2.15. Si $\sigma_0$ era el almacén de
  entrada, el manejador empieza en $\sigma_0$ y en el ambiente
  $\rho[m\mapsto\texttt{string-val}(mensaje)]$. Su resultado determina
  el del bloque. Si vuelve a abortar, el escape de la hija ya salió de
  la pila. Un error ordinario no activa `onfail`.
- **Terminación.** Cada apertura y cierre opera sobre pilas y diarios
  finitos. El bloque devuelve un valor si el cuerpo termina normalmente
  o si aborta y su manejador termina normalmente.

**Conclusión:** `evaluar-atomic` conserva las escrituras al confirmar
y restaura el estado de entrada antes de ejecutar el manejador al abortar.

---

### 2.15 Corrección de `ejecutar-abort`

**Especificación.**

- **Tipo:** `ejecutar-abort : expval -> sin retorno normal`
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

**Estrategia de demostración:** análisis por casos según la existencia del marco
activo y la correspondencia entre ambas pilas.

**Demostración.**

- **Sin bloque activo.** El extractor exige una cadena. Si la pila
  de escapes está vacía o no hay transacción, `eopl:error` detiene la
  evaluación sin intentar extraer una cima inexistente.
- **Con bloque activo.** Por el lema de 3.3, el primer escape pertenece
  al último marco abierto. Se guarda ese escape, se desapila y se
  revierte el marco. Por 2.9 y 3.3, el almacén recupera las celdas y
  el tamaño de entrada. La invocación de la continuación con
  `cuerpo-abortado` transfiere el mensaje a ese bloque y omite el resto
  del cuerpo. En una pila de profundidad $d>0$ quedan $d-1$ marcos.
- **Terminación.** La extracción es directa y la reversión consume una
  bitácora y un intervalo finitos. La función termina su intervención
  con un error o un salto. La ejecución del manejador corresponde a 2.14.

**Conclusión:** `ejecutar-abort` nunca retorna un valor al punto que
solicitó el aborto.

---

### 2.16 Corrección de `tipo-de-expresion`

**Especificación.**

- **Tipo:** `tipo-de-expresion : expresion × ambiente-tipos × (list-of decl-registro) -> tipo`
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

**Estrategia de demostración:** inducción estructural sobre la expresión, con el
ambiente de tipos $\Gamma$ y las declaraciones de registros $R$.

**Demostración.**

- **Caso base.** Cada literal recibe el tipo de su constructor. Para
  una variable $x$, la búsqueda devuelve $\Gamma(x)$ o señala la
  ausencia de la ligadura.
- **Caso inductivo.** Suponemos que los hijos se comprueban correctamente
  bajo el ambiente que les corresponde.
  - `let` analiza las ligaduras en el ambiente exterior. `proc` agrega
    los parámetros y `letrec` instala todas las firmas antes de revisar
    los cuerpos. `apply` comprueba el operador, la aridad y cada argumento
    cuando dispone de una firma de procedimiento.
  - `ref` forma el tipo de referencia, `deref` recupera el contenido y
    `set` exige compatibilidad con ese contenido. `new` valida nombres,
    cantidad y tipos de los campos. `field` consulta el campo declarado.
  - `begin` revisa toda la secuencia. El condicional exige pruebas
    booleanas y unifica las ramas. `while` verifica prueba y cuerpo y
    recibe tipo `unit`. Las primitivas se someten a sus firmas.
  - `abort` exige un mensaje compatible con `string` y produce $\bot$.
    `atomic` comprueba el manejador bajo $\Gamma[m:\texttt{string}]$
    y unifica su resultado con el del cuerpo según 3.6.
- **Terminación.** Cada paso procesa subárboles propios o listas
  más cortas. Una llamada recursiva del programa consulta una firma
  ya instalada y el chequeo de `while` visita su cuerpo una sola vez.

**Conclusión:** `tipo-de-expresion` obtiene el tipo de la expresión
o informa el error correspondiente sin consultar el almacén ni ejecutar
el programa.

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
aplica al padre. Programa (ejemplo 27 del informe de AST):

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

**Lema (pilas sincronizadas).** En todo momento
$|\texttt{pila-escapes}| = |\texttt{pila-transacciones}|$ y el
$k$-ésimo escape es la continuación del `atomic` que abrió el
$k$-ésimo marco. Prueba: `evaluar-atomic` hace
`(abrir-transaccion!)` y empuja su escape juntos; al terminar bien
saca el escape y confirma juntos; `ejecutar-abort` saca el escape y
revierte juntos antes de saltar. Ninguna otra función toca las pilas.
Por eso `abort` revierte siempre la transacción del `atomic` al que
salta. El manejador se evalúa **después** de que `call-with-current-continuation`
devuelve, cuando ambas pilas ya perdieron el marco de este bloque;
un `abort` dentro del manejador va, entonces, al `atomic` padre
(ejemplo 26 del informe de AST). Si `pila-escapes` está vacía,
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
\frac{}{\Gamma \vdash \texttt{true} : \texttt{bool}}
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
\frac{R(P) = \{c_i : t_i\} \qquad \{c_i\} = \{c'_j\} \qquad \Gamma \vdash e_j : t'_j \quad t'_j \preceq t_{c'_j}}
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
\frac{\Gamma \vdash e_1 : t \quad \Gamma \vdash e_2 : t}{\Gamma \vdash \texttt{==}(e_1, e_2) : \texttt{bool}}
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

(`!=` y `or` son como `==` y `and`.) La relación $\bot\preceq t$ permite
usar una expresión que aborta donde se espera un valor de tipo $t$.

- En una secuencia, si una expresión tiene tipo $\bot$, el chequeador
  revisa también las expresiones restantes y asigna $\bot$ a la
  secuencia si las comprobaciones tienen éxito. También propaga
  $\bot$ desde las ligaduras de `let` y los argumentos de primitivas.
- En `if` se unifican los tipos de las ramas y en `atomic` los del
  cuerpo y el manejador. La unificación elige el mayor de dos tipos
  comparables y rechaza tipos incompatibles. Como $\sup_{\preceq}\{\bot,t\}=t$, tanto `if true then 1 else abort("x") end` como
  `atomic abort("x") onfail (m) 3 end` tienen tipo `int`.
- En `proc () abort("x") end` el tipo es $(\,\to\bot)$. Crear la
  clausura no ejecuta el cuerpo.

**Concordancia.** Sea $V[t]$ el conjunto de valores de tipo $t$:
$V[\texttt{int}]$ son los `num-val` con entero exacto,
$V[\texttt{float}]$ los `num-val` con flotante,
$V[\texttt{ref}(t)]$ las referencias válidas a celdas de tipo $t$:

$$
V[\texttt{ref}(t)]=\{\,\texttt{ref-val}(\ell)\mid
0\leq\ell<|\sigma| \land \Sigma(\ell)=t\,\}.
$$

El conjunto $V[(\vec{a} \to r)]$ contiene las clausuras cuyo cuerpo tiene tipo $s \preceq r$
bajo parámetros $\vec{a}$, etc. El ambiente $\rho$ **concuerda** con
$\Gamma$ y el almacén $\sigma$ con un tipado de celdas $\Sigma$ si
$\text{dom}(\rho) = \text{dom}(\Gamma)$, $\rho(x) \in V[\Gamma(x)]$ para
todo $x$ y $\sigma(\ell) \in V[\Sigma(\ell)]$ para todo $\ell < |\sigma|$.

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

**Esquema de la demostración.** Inducción sobre la derivación de
$\Gamma \vdash e : t$ (equivalentemente, sobre la estructura de
`tipo-de-expresion`, que sigue una cláusula por constructor). Casos
representativos:

- *Literales y variables:* el valor es del tipo por construcción y,
  para $x$, por la concordancia y 2.1.
- *`if`:* cada prueba que retorna normalmente produce un `bool`,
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
  salta, por 3.3 el almacén vuelve a $\sigma_t$, que concuerda con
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
ni imprime nada. Los cinco programas mal tipados de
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
  `true`; `>(-1, -2)` es `true`. `==` y `!=` exigen el mismo tipo en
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
  No se usa llamada por referencia: las variables no son celdas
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
  `scan&parse(unparse(a)) = a` para todo AST `a`; se demuestra por
  inducción estructural sobre `a`, con un caso por constructor en el
  que cada subárbol se imprime en la posición que le da la gramática,
  y se comprobó en los 33 ejemplos del informe de AST y en las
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
