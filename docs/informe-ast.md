# Informe de AST — Proyecto final: TxLang-UV

> **Plantilla de entrega.** Copie este archivo a `docs/informe-ast.md`
> dentro del repositorio del grupo y reemplace los marcadores
> `{{...}}` con su contenido. **No elimine las secciones
> obligatorias.** No se aceptan PDF, DOCX ni imágenes insertadas:
> todo el documento debe ser Markdown, las fórmulas en LaTeX
> (`$...$` / `$$...$$`) y los diagramas en Mermaid.

**Curso:** Fundamentos de Interpretación y Compilación de Lenguajes
de Programación — Universidad del Valle, Sede Tuluá.

**Integrantes del grupo:**

| Nombre | Código | Correo institucional |
|--------|--------|----------------------|
| Oliver De Jesus Arboleda Baez | 2459684 | oliver.arboleda@correounivalle.edu.co |
| Maria Fernanda Betancourt Montoya | 2459510 | maria.fernanda.betancourt@correounivalle.edu.co |
| Kevin Andres Rosero Romo | 2459554 | rosero.kevin@correounivalle.edu.co |

---

## 1. Gramática considerada

Transcriba aquí la gramática BNF del lenguaje / estructura sobre la
cual se construyen los AST. Indique los nombres de los constructores
del datatype.

```bnf
<programa> ::= { <decl-registro> }* <expresion>
               un-programa(declaraciones, cuerpo)

<decl-registro> ::= "record" <identificador> "{" { <identificador> ":" <tipo> }+(,) "}"
                    decl-reg(nombre, campos, tipos)

<tipo> ::= "int"                                   int-tipo()
       ::= "float"                                 float-tipo()
       ::= "bool"                                  bool-tipo()
       ::= "string"                                string-tipo()
       ::= "char"                                  char-tipo()
       ::= "unit"                                  unit-tipo()
       ::= "ref" "(" <tipo> ")"                    ref-tipo(contenido)
       ::= "(" { <tipo> }*(,) "->" <tipo> ")"      proc-tipo(argumentos, resultado)
       ::= <identificador>                         registro-tipo(nombre)

<expresion> ::= <numero>                           lit-exp(numero)
            ::= <flotante>                         flot-exp(flotante)
            ::= <cadena>                           cadena-exp(cadena)
            ::= <caracter>                         car-exp(caracter)
            ::= "true"                             true-exp()
            ::= "false"                            false-exp()
            ::= "unit"                             unit-exp()
            ::= <identificador>                    var-exp(id)
            ::= "let" { <identificador> "=" <expresion> }+(,) "in" <expresion> "end"
                let-exp(ids, exps, cuerpo)
            ::= "ref" "(" <expresion> ")"          ref-exp(exp)
            ::= "deref" "(" <expresion> ")"        deref-exp(exp)
            ::= "set" <expresion> ":=" <expresion> set-exp(referencia, valor)
            ::= "begin" <expresion> { ";" <expresion> }* "end"
                begin-exp(primera, resto)
            ::= "if" <expresion> "then" <expresion>
                { "elif" <expresion> "then" <expresion> }* "else" <expresion> "end"
                if-exp(prueba, entonces, elif-pruebas, elif-ramas, sino)
            ::= "while" <expresion> "do" <expresion> "end"
                while-exp(prueba, cuerpo)
            ::= <primitiva> "(" { <expresion> }+(,) ")"
                prim-exp(prim, args)
            ::= "proc" "(" { <identificador> ":" <tipo> }*(,) ")" <expresion> "end"
                proc-exp(ids, tipos, cuerpo)
            ::= "apply" <expresion> "(" { <expresion> }*(,) ")"
                apply-exp(rator, rands)
            ::= "letrec" { <tipo> <identificador> "(" { <identificador> ":" <tipo> }*(,) ")"
                           "=" <expresion> }+ "in" <expresion> "end"
                letrec-exp(tipos-ret, nombres, ids-lista, tipos-lista, cuerpos, cuerpo)
            ::= "atomic" <expresion> "onfail" "(" <identificador> ")" <expresion> "end"
                atomic-exp(cuerpo, id, manejador)
            ::= "abort" "(" <expresion> ")"        abort-exp(exp)
            ::= "new" <identificador> "{" { <identificador> "=" <expresion> }+(,) "}"
                new-exp(nombre, campos, exps)
            ::= "field" "(" <expresion> "," <identificador> ")"
                field-exp(exp, campo)

<primitiva> ::= "+"  suma-prim()       ::= "-"  resta-prim()      ::= "*"  mult-prim()
            ::= "/"  div-prim()        ::= "%"  mod-prim()
            ::= ">"  mayor-prim()      ::= "<"  menor-prim()
            ::= ">=" mayor-igual-prim()::= "<=" menor-igual-prim()
            ::= "==" igual-prim()      ::= "!=" diferente-prim()
            ::= "and" and-prim()       ::= "or" or-prim()         ::= "not" not-prim()
            ::= "concat" concat-prim() ::= "length" length-prim()
            ::= "to-string" to-string-prim()  ::= "to-number" to-number-prim()
            ::= "print" print-prim()
```

La gramática está en `src/sintaxis.rkt` y los datatypes los genera SLLGEN
con `sllgen:make-define-datatypes`: `programa` (1 variante),
`decl-registro` (1), `tipo` (9), `expresion` (23) y `primitiva` (19). Los
nombres de los campos que se usan en las aristas de los árboles son los de
los constructores de arriba. Las repeticiones `{ }*` y `{ }+` se guardan
como listas; en los árboles cada elemento aparece con su posición, por
ejemplo `exps[0]`, y una lista sin elementos aparece como `lista vacia`.

Decisiones gramaticales:

- El acceso a un campo se escribe `field(e, campo)` y no `e.campo`, porque
  `<expresion> "." <identificador>` es recursiva por la izquierda y SLLGEN
  analiza de forma descendente con un solo símbolo de anticipación.
- La construcción de un registro empieza con `new`: sin esa palabra el
  analizador no puede distinguir entre una variable y una construcción
  hasta ver el símbolo que sigue al nombre.
- Un número negativo como `-7` es un solo token (`lit-exp` con `-7`); la
  resta es la primitiva `-` seguida de `(`, así que `-(10, 3)` y `-7` no
  se confunden.
- El comentario de bloque `#| ... |#` no admite `|` adentro: la
  especificación léxica de SLLGEN solo describe repeticiones de
  "cualquier carácter menos uno".
- La gramática acepta repeticiones vacías donde el enunciado exige al menos
  un elemento (primitivas, `let`, `letrec`, `record`, `new`); `scan&parse`
  valida esa cardinalidad después de analizar.

---

## 2. Ejemplos de AST

> Incluya **al menos el número de ejemplos solicitados por el
> enunciado**. Cada ejemplo debe presentar:
>
> 1. La expresión concreta (código fuente del lenguaje).
> 2. El AST representado como diagrama **Mermaid** (`graph TD` o
>    `flowchart TD`). Cada nodo debe estar etiquetado con el nombre
>    del constructor del AST (`let-exp`, `prim-exp`, `lit-exp`,
>    `var-exp`, etc.) y sus hijos conectados con aristas dirigidas.
> 3. Una breve explicación de la estructura obtenida.

### Ejemplo 1 — Literales: un entero

**Expresión concreta:**

```scheme
42
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["lit-exp"]
  n4["42"]
  n3 -->|"numero"| n4
  n1 -->|"cuerpo"| n3
```

**Explicación:** El programa no declara registros, así que `declaraciones` es una lista vacía y el cuerpo es un único `lit-exp` con el número 42. Es el árbol más pequeño posible: tipo `int`, valor `42`.

---

### Ejemplo 2 — Literales: un flotante negativo

**Expresión concreta:**

```scheme
-2.5
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["flot-exp"]
  n4["-2.5"]
  n3 -->|"flotante"| n4
  n1 -->|"cuerpo"| n3
```

**Explicación:** El signo forma parte del token: el escáner reconoce `-2.5` como un `flotante` completo, así que no aparece ninguna primitiva de resta. El nodo es `flot-exp` y el programa tiene tipo `float`.

---

### Ejemplo 3 — Literales: cadena, carácter, booleano, unit y un comentario

**Expresión concreta:**

```scheme
begin "hola"; 'a'; true; unit end // fin
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["begin-exp"]
  n4["cadena-exp"]
  n5["#quot;hola#quot;"]
  n4 -->|"cadena"| n5
  n3 -->|"primera"| n4
  n6["car-exp"]
  n7["'a'"]
  n6 -->|"caracter"| n7
  n3 -->|"resto[0]"| n6
  n8["true-exp"]
  n3 -->|"resto[1]"| n8
  n9["unit-exp"]
  n3 -->|"resto[2]"| n9
  n1 -->|"cuerpo"| n3
```

**Explicación:** `begin-exp` separa la primera expresión (`cadena-exp`) de las demás, que quedan en la lista `resto` en orden: `car-exp`, `true-exp` y `unit-exp`. El comentario `// fin` lo descarta el escáner y no deja nodo. El valor del bloque es el de la última expresión, `unit`.

---

### Ejemplo 4 — let: una ligadura

**Expresión concreta:**

```scheme
let x = 1 in x end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["x"]
  n3 -->|"ids[0]"| n4
  n5["lit-exp"]
  n6["1"]
  n5 -->|"numero"| n6
  n3 -->|"exps[0]"| n5
  n7["var-exp"]
  n8["x"]
  n7 -->|"id"| n8
  n3 -->|"cuerpo"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** `let-exp` guarda los identificadores en `ids` y sus expresiones en `exps`, en el mismo orden, y el cuerpo aparte. Aquí hay una ligadura `x = 1` y el cuerpo es `var-exp x`. Resultado: `1`.

---

### Ejemplo 5 — let: dos ligaduras

**Expresión concreta:**

```scheme
let a = 1, b = 2 in +(a, b) end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["a"]
  n3 -->|"ids[0]"| n4
  n5["b"]
  n3 -->|"ids[1]"| n5
  n6["lit-exp"]
  n7["1"]
  n6 -->|"numero"| n7
  n3 -->|"exps[0]"| n6
  n8["lit-exp"]
  n9["2"]
  n8 -->|"numero"| n9
  n3 -->|"exps[1]"| n8
  n10["prim-exp"]
  n11["suma-prim"]
  n10 -->|"prim"| n11
  n12["var-exp"]
  n13["a"]
  n12 -->|"id"| n13
  n10 -->|"args[0]"| n12
  n14["var-exp"]
  n15["b"]
  n14 -->|"id"| n15
  n10 -->|"args[1]"| n14
  n3 -->|"cuerpo"| n10
  n1 -->|"cuerpo"| n3
```

**Explicación:** Las dos ligaduras quedan en las listas paralelas `ids[0..1]` y `exps[0..1]`. El cuerpo es un `prim-exp` con la primitiva `suma-prim` y dos argumentos `var-exp`. Resultado: `3`.

---

### Ejemplo 6 — let: las ligaduras de un mismo let no se ven entre sí

**Expresión concreta:**

```scheme
let x = 1 in let x = 2, y = x in y end end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["x"]
  n3 -->|"ids[0]"| n4
  n5["lit-exp"]
  n6["1"]
  n5 -->|"numero"| n6
  n3 -->|"exps[0]"| n5
  n7["let-exp"]
  n8["x"]
  n7 -->|"ids[0]"| n8
  n9["y"]
  n7 -->|"ids[1]"| n9
  n10["lit-exp"]
  n11["2"]
  n10 -->|"numero"| n11
  n7 -->|"exps[0]"| n10
  n12["var-exp"]
  n13["x"]
  n12 -->|"id"| n13
  n7 -->|"exps[1]"| n12
  n14["var-exp"]
  n15["y"]
  n14 -->|"id"| n15
  n7 -->|"cuerpo"| n14
  n3 -->|"cuerpo"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** El `let-exp` interior está en el cuerpo del exterior. Sus dos expresiones (`lit-exp 2` y `var-exp x`) se evalúan en el ambiente exterior, donde `x` vale 1; por eso `y` queda ligado a 1 y no a 2. Resultado: `1`.

---

### Ejemplo 7 — Primitivas numéricas: suma

**Expresión concreta:**

```scheme
+(2, 3)
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["suma-prim"]
  n3 -->|"prim"| n4
  n5["lit-exp"]
  n6["2"]
  n5 -->|"numero"| n6
  n3 -->|"args[0]"| n5
  n7["lit-exp"]
  n8["3"]
  n7 -->|"numero"| n8
  n3 -->|"args[1]"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** Toda primitiva produce un `prim-exp` con dos campos: `prim`, el constructor del operador (`suma-prim`), y `args`, la lista de operandos. Los dos operandos son `int`, así que el resultado es `int`: `5`.

---

### Ejemplo 8 — Primitivas numéricas: expresiones anidadas

**Expresión concreta:**

```scheme
-(10, *(2, 3))
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["resta-prim"]
  n3 -->|"prim"| n4
  n5["lit-exp"]
  n6["10"]
  n5 -->|"numero"| n6
  n3 -->|"args[0]"| n5
  n7["prim-exp"]
  n8["mult-prim"]
  n7 -->|"prim"| n8
  n9["lit-exp"]
  n10["2"]
  n9 -->|"numero"| n10
  n7 -->|"args[0]"| n9
  n11["lit-exp"]
  n12["3"]
  n11 -->|"numero"| n12
  n7 -->|"args[1]"| n11
  n3 -->|"args[1]"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** El segundo argumento de la resta es otro `prim-exp` con `mult-prim`. El árbol refleja la notación prefija: no hace falta precedencia de operadores porque cada aplicación lleva sus paréntesis. Resultado: `10 - 6 = 4`.

---

### Ejemplo 9 — Primitivas numéricas: división entre flotantes

**Expresión concreta:**

```scheme
/(5.0, 2.0)
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["div-prim"]
  n3 -->|"prim"| n4
  n5["flot-exp"]
  n6["5.0"]
  n5 -->|"flotante"| n6
  n3 -->|"args[0]"| n5
  n7["flot-exp"]
  n8["2.0"]
  n7 -->|"flotante"| n8
  n3 -->|"args[1]"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** Misma forma que la suma, con `div-prim` y dos `flot-exp`. Como los dos operandos son `float`, la división es la real: resultado `2.5` de tipo `float` (entre enteros, `/` es la división entera).

---

### Ejemplo 10 — Relacionales: menor que

**Expresión concreta:**

```scheme
<(1, 2)
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["menor-prim"]
  n3 -->|"prim"| n4
  n5["lit-exp"]
  n6["1"]
  n5 -->|"numero"| n6
  n3 -->|"args[0]"| n5
  n7["lit-exp"]
  n8["2"]
  n7 -->|"numero"| n8
  n3 -->|"args[1]"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** `menor-prim` con dos `lit-exp`. Los operandos deben ser del mismo tipo numérico y el resultado es `bool`: `true`.

---

### Ejemplo 11 — Booleanas: and con una relacional y un not

**Expresión concreta:**

```scheme
and(>=(4, 4), not(false))
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["and-prim"]
  n3 -->|"prim"| n4
  n5["prim-exp"]
  n6["mayor-igual-prim"]
  n5 -->|"prim"| n6
  n7["lit-exp"]
  n8["4"]
  n7 -->|"numero"| n8
  n5 -->|"args[0]"| n7
  n9["lit-exp"]
  n10["4"]
  n9 -->|"numero"| n10
  n5 -->|"args[1]"| n9
  n3 -->|"args[0]"| n5
  n11["prim-exp"]
  n12["not-prim"]
  n11 -->|"prim"| n12
  n13["false-exp"]
  n11 -->|"args[0]"| n13
  n3 -->|"args[1]"| n11
  n1 -->|"cuerpo"| n3
```

**Explicación:** `and-prim` tiene dos argumentos: un `prim-exp` con `mayor-igual-prim` y otro con `not-prim`, que es unaria y por eso tiene un solo elemento en `args`. Resultado: `true`.

---

### Ejemplo 12 — Booleanas: or con igualdad y desigualdad

**Expresión concreta:**

```scheme
or(==(1, 2), !=(3, 4))
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["or-prim"]
  n3 -->|"prim"| n4
  n5["prim-exp"]
  n6["igual-prim"]
  n5 -->|"prim"| n6
  n7["lit-exp"]
  n8["1"]
  n7 -->|"numero"| n8
  n5 -->|"args[0]"| n7
  n9["lit-exp"]
  n10["2"]
  n9 -->|"numero"| n10
  n5 -->|"args[1]"| n9
  n3 -->|"args[0]"| n5
  n11["prim-exp"]
  n12["diferente-prim"]
  n11 -->|"prim"| n12
  n13["lit-exp"]
  n14["3"]
  n13 -->|"numero"| n14
  n11 -->|"args[0]"| n13
  n15["lit-exp"]
  n16["4"]
  n15 -->|"numero"| n16
  n11 -->|"args[1]"| n15
  n3 -->|"args[1]"| n11
  n1 -->|"cuerpo"| n3
```

**Explicación:** `or-prim` combina `igual-prim` y `diferente-prim`. Ambas exigen que sus dos operandos tengan el mismo tipo y devuelven `bool`. Resultado: `false or true = true`.

---

### Ejemplo 13 — Cadenas: concat

**Expresión concreta:**

```scheme
concat("ab", "cd")
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["concat-prim"]
  n3 -->|"prim"| n4
  n5["cadena-exp"]
  n6["#quot;ab#quot;"]
  n5 -->|"cadena"| n6
  n3 -->|"args[0]"| n5
  n7["cadena-exp"]
  n8["#quot;cd#quot;"]
  n7 -->|"cadena"| n8
  n3 -->|"args[1]"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** `concat-prim` con dos `cadena-exp`. El token de la cadena conserva las comillas tal como se escribió; el intérprete las quita al construir el `string-val`. Resultado: `abcd` de tipo `string`.

---

### Ejemplo 14 — Cadenas: length y to-string anidados

**Expresión concreta:**

```scheme
length(to-string(123))
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["length-prim"]
  n3 -->|"prim"| n4
  n5["prim-exp"]
  n6["to-string-prim"]
  n5 -->|"prim"| n6
  n7["lit-exp"]
  n8["123"]
  n7 -->|"numero"| n8
  n5 -->|"args[0]"| n7
  n3 -->|"args[0]"| n5
  n1 -->|"cuerpo"| n3
```

**Explicación:** `length-prim` recibe un `prim-exp` con `to-string-prim`, que a su vez recibe el `lit-exp 123`. `to-string` acepta cualquier tipo y devuelve `string`; `length` devuelve `int`. Resultado: `3`.

---

### Ejemplo 15 — Conversión y print

**Expresión concreta:**

```scheme
print(to-number("41"))
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["prim-exp"]
  n4["print-prim"]
  n3 -->|"prim"| n4
  n5["prim-exp"]
  n6["to-number-prim"]
  n5 -->|"prim"| n6
  n7["cadena-exp"]
  n8["#quot;41#quot;"]
  n7 -->|"cadena"| n8
  n5 -->|"args[0]"| n7
  n3 -->|"args[0]"| n5
  n1 -->|"cuerpo"| n3
```

**Explicación:** `print-prim` recibe el resultado de `to-number-prim` aplicado a la cadena `"41"`. `to-number` tiene tipo `(string -> int)` y `print` acepta cualquier tipo y devuelve `unit`. En consola aparece `41` y el valor del programa es `unit`.

---

### Ejemplo 16 — Condicional: if sin elif

**Expresión concreta:**

```scheme
if true then 1 else 2 end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["if-exp"]
  n4["true-exp"]
  n3 -->|"prueba"| n4
  n5["lit-exp"]
  n6["1"]
  n5 -->|"numero"| n6
  n3 -->|"entonces"| n5
  n7["lista vacia"]
  n3 -->|"elif-pruebas"| n7
  n8["lista vacia"]
  n3 -->|"elif-ramas"| n8
  n9["lit-exp"]
  n10["2"]
  n9 -->|"numero"| n10
  n3 -->|"sino"| n9
  n1 -->|"cuerpo"| n3
```

**Explicación:** `if-exp` tiene cinco campos. Sin ramas `elif`, `elif-pruebas` y `elif-ramas` son listas vacías. La prueba es `true-exp`, así que se toma la rama `entonces`. Resultado: `1`.

---

### Ejemplo 17 — Condicional: if con elif

**Expresión concreta:**

```scheme
if false then 1 elif true then 2 else 3 end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["if-exp"]
  n4["false-exp"]
  n3 -->|"prueba"| n4
  n5["lit-exp"]
  n6["1"]
  n5 -->|"numero"| n6
  n3 -->|"entonces"| n5
  n7["true-exp"]
  n3 -->|"elif-pruebas[0]"| n7
  n8["lit-exp"]
  n9["2"]
  n8 -->|"numero"| n9
  n3 -->|"elif-ramas[0]"| n8
  n10["lit-exp"]
  n11["3"]
  n10 -->|"numero"| n11
  n3 -->|"sino"| n10
  n1 -->|"cuerpo"| n3
```

**Explicación:** La rama `elif` se guarda partida en dos listas paralelas: la prueba en `elif-pruebas[0]` y su resultado en `elif-ramas[0]`. Las pruebas se evalúan en orden: `false`, luego `true`, y se devuelve `2`.

---

### Ejemplo 18 — Ciclo: while con memoria mutable

**Expresión concreta:**

```scheme
let i = ref(0) in while <(deref(i), 3) do set i := +(deref(i), 1) end end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["i"]
  n3 -->|"ids[0]"| n4
  n5["ref-exp"]
  n6["lit-exp"]
  n7["0"]
  n6 -->|"numero"| n7
  n5 -->|"exp"| n6
  n3 -->|"exps[0]"| n5
  n8["while-exp"]
  n9["prim-exp"]
  n10["menor-prim"]
  n9 -->|"prim"| n10
  n11["deref-exp"]
  n12["var-exp"]
  n13["i"]
  n12 -->|"id"| n13
  n11 -->|"exp"| n12
  n9 -->|"args[0]"| n11
  n14["lit-exp"]
  n15["3"]
  n14 -->|"numero"| n15
  n9 -->|"args[1]"| n14
  n8 -->|"prueba"| n9
  n16["set-exp"]
  n17["var-exp"]
  n18["i"]
  n17 -->|"id"| n18
  n16 -->|"referencia"| n17
  n19["prim-exp"]
  n20["suma-prim"]
  n19 -->|"prim"| n20
  n21["deref-exp"]
  n22["var-exp"]
  n23["i"]
  n22 -->|"id"| n23
  n21 -->|"exp"| n22
  n19 -->|"args[0]"| n21
  n24["lit-exp"]
  n25["1"]
  n24 -->|"numero"| n25
  n19 -->|"args[1]"| n24
  n16 -->|"valor"| n19
  n8 -->|"cuerpo"| n16
  n3 -->|"cuerpo"| n8
  n1 -->|"cuerpo"| n3
```

**Explicación:** `while-exp` guarda la condición y el cuerpo. La condición es un `prim-exp` que lee la celda con `deref-exp`, y el cuerpo es un `set-exp` que escribe en ella. Sin el almacén el ciclo no terminaría. El ciclo devuelve `unit`.

---

### Ejemplo 19 — Almacén: ref

**Expresión concreta:**

```scheme
ref(5)
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["ref-exp"]
  n4["lit-exp"]
  n5["5"]
  n4 -->|"numero"| n5
  n3 -->|"exp"| n4
  n1 -->|"cuerpo"| n3
```

**Explicación:** `ref-exp` con un `lit-exp`. Al evaluarse reserva una celda nueva con el valor 5 y devuelve la referencia. Tipo `ref(int)`; valor `<referencia:0>`, la primera celda del almacén.

---

### Ejemplo 20 — Almacén: deref

**Expresión concreta:**

```scheme
let c = ref(0) in deref(c) end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["c"]
  n3 -->|"ids[0]"| n4
  n5["ref-exp"]
  n6["lit-exp"]
  n7["0"]
  n6 -->|"numero"| n7
  n5 -->|"exp"| n6
  n3 -->|"exps[0]"| n5
  n8["deref-exp"]
  n9["var-exp"]
  n10["c"]
  n9 -->|"id"| n10
  n8 -->|"exp"| n9
  n3 -->|"cuerpo"| n8
  n1 -->|"cuerpo"| n3
```

**Explicación:** El `let-exp` liga `c` a la referencia que produce `ref-exp`, y el cuerpo es un `deref-exp` sobre `var-exp c`. El ambiente guarda la referencia; el contenido está en el almacén. Resultado: `0`.

---

### Ejemplo 21 — Almacén: set y deref en secuencia

**Expresión concreta:**

```scheme
let c = ref(0) in begin set c := 7; deref(c) end end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["c"]
  n3 -->|"ids[0]"| n4
  n5["ref-exp"]
  n6["lit-exp"]
  n7["0"]
  n6 -->|"numero"| n7
  n5 -->|"exp"| n6
  n3 -->|"exps[0]"| n5
  n8["begin-exp"]
  n9["set-exp"]
  n10["var-exp"]
  n11["c"]
  n10 -->|"id"| n11
  n9 -->|"referencia"| n10
  n12["lit-exp"]
  n13["7"]
  n12 -->|"numero"| n13
  n9 -->|"valor"| n12
  n8 -->|"primera"| n9
  n14["deref-exp"]
  n15["var-exp"]
  n16["c"]
  n15 -->|"id"| n16
  n14 -->|"exp"| n15
  n8 -->|"resto[0]"| n14
  n3 -->|"cuerpo"| n8
  n1 -->|"cuerpo"| n3
```

**Explicación:** El cuerpo es un `begin-exp`: primero un `set-exp` (campo `referencia` = `var-exp c`, campo `valor` = `lit-exp 7`) y luego un `deref-exp`. El identificador `c` no cambia; cambia el contenido de la celda. Resultado: `7`.

---

### Ejemplo 22 — Procedimientos: proc con un parámetro

**Expresión concreta:**

```scheme
proc (x: int) +(x, 1) end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["proc-exp"]
  n4["x"]
  n3 -->|"ids[0]"| n4
  n5["int-tipo"]
  n3 -->|"tipos[0]"| n5
  n6["prim-exp"]
  n7["suma-prim"]
  n6 -->|"prim"| n7
  n8["var-exp"]
  n9["x"]
  n8 -->|"id"| n9
  n6 -->|"args[0]"| n8
  n10["lit-exp"]
  n11["1"]
  n10 -->|"numero"| n11
  n6 -->|"args[1]"| n10
  n3 -->|"cuerpo"| n6
  n1 -->|"cuerpo"| n3
```

**Explicación:** `proc-exp` guarda los parámetros en `ids` y sus tipos declarados en `tipos` (listas paralelas), y el cuerpo. Su tipo es `(int -> int)`; su valor es una clausura que captura el ambiente de definición.

---

### Ejemplo 23 — Procedimientos: apply de un proc con dos parámetros

**Expresión concreta:**

```scheme
apply proc (x: int, y: int) *(x, y) end (3, 4)
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["apply-exp"]
  n4["proc-exp"]
  n5["x"]
  n4 -->|"ids[0]"| n5
  n6["y"]
  n4 -->|"ids[1]"| n6
  n7["int-tipo"]
  n4 -->|"tipos[0]"| n7
  n8["int-tipo"]
  n4 -->|"tipos[1]"| n8
  n9["prim-exp"]
  n10["mult-prim"]
  n9 -->|"prim"| n10
  n11["var-exp"]
  n12["x"]
  n11 -->|"id"| n12
  n9 -->|"args[0]"| n11
  n13["var-exp"]
  n14["y"]
  n13 -->|"id"| n14
  n9 -->|"args[1]"| n13
  n4 -->|"cuerpo"| n9
  n3 -->|"rator"| n4
  n15["lit-exp"]
  n16["3"]
  n15 -->|"numero"| n16
  n3 -->|"rands[0]"| n15
  n17["lit-exp"]
  n18["4"]
  n17 -->|"numero"| n18
  n3 -->|"rands[1]"| n17
  n1 -->|"cuerpo"| n3
```

**Explicación:** `apply-exp` tiene el operador en `rator` (aquí un `proc-exp` escrito en el lugar) y los argumentos en `rands`. Los argumentos se ligan a `x` y `y` en el ambiente de la clausura. Resultado: `12`.

---

### Ejemplo 24 — Procedimientos: una referencia como argumento

**Expresión concreta:**

```scheme
let duplicar = proc (r: ref(int)) set r := *(deref(r), 2) end in apply duplicar (ref(5)) end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["duplicar"]
  n3 -->|"ids[0]"| n4
  n5["proc-exp"]
  n6["r"]
  n5 -->|"ids[0]"| n6
  n7["ref-tipo"]
  n8["int-tipo"]
  n7 -->|"contenido"| n8
  n5 -->|"tipos[0]"| n7
  n9["set-exp"]
  n10["var-exp"]
  n11["r"]
  n10 -->|"id"| n11
  n9 -->|"referencia"| n10
  n12["prim-exp"]
  n13["mult-prim"]
  n12 -->|"prim"| n13
  n14["deref-exp"]
  n15["var-exp"]
  n16["r"]
  n15 -->|"id"| n16
  n14 -->|"exp"| n15
  n12 -->|"args[0]"| n14
  n17["lit-exp"]
  n18["2"]
  n17 -->|"numero"| n18
  n12 -->|"args[1]"| n17
  n9 -->|"valor"| n12
  n5 -->|"cuerpo"| n9
  n3 -->|"exps[0]"| n5
  n19["apply-exp"]
  n20["var-exp"]
  n21["duplicar"]
  n20 -->|"id"| n21
  n19 -->|"rator"| n20
  n22["ref-exp"]
  n23["lit-exp"]
  n24["5"]
  n23 -->|"numero"| n24
  n22 -->|"exp"| n23
  n19 -->|"rands[0]"| n22
  n3 -->|"cuerpo"| n19
  n1 -->|"cuerpo"| n3
```

**Explicación:** El parámetro `r` tiene el tipo `ref-tipo(int-tipo)`, que aparece como subárbol en `tipos[0]`. En `apply-exp`, `rands[0]` es un `ref-exp`: el procedimiento recibe la celda y escribe en ella con `set-exp`. Resultado: `unit`.

---

### Ejemplo 25 — letrec: una función

**Expresión concreta:**

```scheme
letrec int f (n: int) = n in apply f (1) end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["letrec-exp"]
  n4["int-tipo"]
  n3 -->|"tipos-ret[0]"| n4
  n5["f"]
  n3 -->|"nombres[0]"| n5
  n6["lista"]
  n3 -->|"ids-lista[0]"| n6
  n7["n"]
  n6 -->|"[0]"| n7
  n8["lista"]
  n3 -->|"tipos-lista[0]"| n8
  n9["int-tipo"]
  n8 -->|"[0]"| n9
  n10["var-exp"]
  n11["n"]
  n10 -->|"id"| n11
  n3 -->|"cuerpos[0]"| n10
  n12["apply-exp"]
  n13["var-exp"]
  n14["f"]
  n13 -->|"id"| n14
  n12 -->|"rator"| n13
  n15["lit-exp"]
  n16["1"]
  n15 -->|"numero"| n16
  n12 -->|"rands[0]"| n15
  n3 -->|"cuerpo"| n12
  n1 -->|"cuerpo"| n3
```

**Explicación:** `letrec-exp` usa listas paralelas por declaración: `tipos-ret[0]` (`int-tipo`), `nombres[0]` (`f`), `ids-lista[0]` y `tipos-lista[0]` (listas con los parámetros y sus tipos) y `cuerpos[0]`. El cuerpo del letrec es el `apply-exp`. Resultado: `1`.

---

### Ejemplo 26 — letrec: factorial recursivo

**Expresión concreta:**

```scheme
letrec int fact (n: int) = if ==(n, 0) then 1 else *(n, apply fact (-(n, 1))) end in apply fact (5) end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["letrec-exp"]
  n4["int-tipo"]
  n3 -->|"tipos-ret[0]"| n4
  n5["fact"]
  n3 -->|"nombres[0]"| n5
  n6["lista"]
  n3 -->|"ids-lista[0]"| n6
  n7["n"]
  n6 -->|"[0]"| n7
  n8["lista"]
  n3 -->|"tipos-lista[0]"| n8
  n9["int-tipo"]
  n8 -->|"[0]"| n9
  n10["if-exp"]
  n11["prim-exp"]
  n12["igual-prim"]
  n11 -->|"prim"| n12
  n13["var-exp"]
  n14["n"]
  n13 -->|"id"| n14
  n11 -->|"args[0]"| n13
  n15["lit-exp"]
  n16["0"]
  n15 -->|"numero"| n16
  n11 -->|"args[1]"| n15
  n10 -->|"prueba"| n11
  n17["lit-exp"]
  n18["1"]
  n17 -->|"numero"| n18
  n10 -->|"entonces"| n17
  n19["lista vacia"]
  n10 -->|"elif-pruebas"| n19
  n20["lista vacia"]
  n10 -->|"elif-ramas"| n20
  n21["prim-exp"]
  n22["mult-prim"]
  n21 -->|"prim"| n22
  n23["var-exp"]
  n24["n"]
  n23 -->|"id"| n24
  n21 -->|"args[0]"| n23
  n25["apply-exp"]
  n26["var-exp"]
  n27["fact"]
  n26 -->|"id"| n27
  n25 -->|"rator"| n26
  n28["prim-exp"]
  n29["resta-prim"]
  n28 -->|"prim"| n29
  n30["var-exp"]
  n31["n"]
  n30 -->|"id"| n31
  n28 -->|"args[0]"| n30
  n32["lit-exp"]
  n33["1"]
  n32 -->|"numero"| n33
  n28 -->|"args[1]"| n32
  n25 -->|"rands[0]"| n28
  n21 -->|"args[1]"| n25
  n10 -->|"sino"| n21
  n3 -->|"cuerpos[0]"| n10
  n34["apply-exp"]
  n35["var-exp"]
  n36["fact"]
  n35 -->|"id"| n36
  n34 -->|"rator"| n35
  n37["lit-exp"]
  n38["5"]
  n37 -->|"numero"| n38
  n34 -->|"rands[0]"| n37
  n3 -->|"cuerpo"| n34
  n1 -->|"cuerpo"| n3
```

**Explicación:** La llamada recursiva `apply fact (...)` está dentro de `cuerpos[0]`, en la rama `sino` del `if-exp`. El tipo declarado `int` entra al ambiente de tipos antes de chequear ese cuerpo, y eso permite la llamada. Resultado: `120`.

---

### Ejemplo 27 — letrec: recursión mutua

**Expresión concreta:**

```scheme
letrec bool par (n: int) = if ==(n, 0) then true else apply impar (-(n, 1)) end bool impar (n: int) = if ==(n, 0) then false else apply par (-(n, 1)) end in apply par (2) end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["letrec-exp"]
  n4["bool-tipo"]
  n3 -->|"tipos-ret[0]"| n4
  n5["bool-tipo"]
  n3 -->|"tipos-ret[1]"| n5
  n6["par"]
  n3 -->|"nombres[0]"| n6
  n7["impar"]
  n3 -->|"nombres[1]"| n7
  n8["lista"]
  n3 -->|"ids-lista[0]"| n8
  n9["n"]
  n8 -->|"[0]"| n9
  n10["lista"]
  n3 -->|"ids-lista[1]"| n10
  n11["n"]
  n10 -->|"[0]"| n11
  n12["lista"]
  n3 -->|"tipos-lista[0]"| n12
  n13["int-tipo"]
  n12 -->|"[0]"| n13
  n14["lista"]
  n3 -->|"tipos-lista[1]"| n14
  n15["int-tipo"]
  n14 -->|"[0]"| n15
  n16["if-exp"]
  n17["prim-exp"]
  n18["igual-prim"]
  n17 -->|"prim"| n18
  n19["var-exp"]
  n20["n"]
  n19 -->|"id"| n20
  n17 -->|"args[0]"| n19
  n21["lit-exp"]
  n22["0"]
  n21 -->|"numero"| n22
  n17 -->|"args[1]"| n21
  n16 -->|"prueba"| n17
  n23["true-exp"]
  n16 -->|"entonces"| n23
  n24["lista vacia"]
  n16 -->|"elif-pruebas"| n24
  n25["lista vacia"]
  n16 -->|"elif-ramas"| n25
  n26["apply-exp"]
  n27["var-exp"]
  n28["impar"]
  n27 -->|"id"| n28
  n26 -->|"rator"| n27
  n29["prim-exp"]
  n30["resta-prim"]
  n29 -->|"prim"| n30
  n31["var-exp"]
  n32["n"]
  n31 -->|"id"| n32
  n29 -->|"args[0]"| n31
  n33["lit-exp"]
  n34["1"]
  n33 -->|"numero"| n34
  n29 -->|"args[1]"| n33
  n26 -->|"rands[0]"| n29
  n16 -->|"sino"| n26
  n3 -->|"cuerpos[0]"| n16
  n35["if-exp"]
  n36["prim-exp"]
  n37["igual-prim"]
  n36 -->|"prim"| n37
  n38["var-exp"]
  n39["n"]
  n38 -->|"id"| n39
  n36 -->|"args[0]"| n38
  n40["lit-exp"]
  n41["0"]
  n40 -->|"numero"| n41
  n36 -->|"args[1]"| n40
  n35 -->|"prueba"| n36
  n42["false-exp"]
  n35 -->|"entonces"| n42
  n43["lista vacia"]
  n35 -->|"elif-pruebas"| n43
  n44["lista vacia"]
  n35 -->|"elif-ramas"| n44
  n45["apply-exp"]
  n46["var-exp"]
  n47["par"]
  n46 -->|"id"| n47
  n45 -->|"rator"| n46
  n48["prim-exp"]
  n49["resta-prim"]
  n48 -->|"prim"| n49
  n50["var-exp"]
  n51["n"]
  n50 -->|"id"| n51
  n48 -->|"args[0]"| n50
  n52["lit-exp"]
  n53["1"]
  n52 -->|"numero"| n53
  n48 -->|"args[1]"| n52
  n45 -->|"rands[0]"| n48
  n35 -->|"sino"| n45
  n3 -->|"cuerpos[1]"| n35
  n54["apply-exp"]
  n55["var-exp"]
  n56["par"]
  n55 -->|"id"| n56
  n54 -->|"rator"| n55
  n57["lit-exp"]
  n58["2"]
  n57 -->|"numero"| n58
  n54 -->|"rands[0]"| n57
  n3 -->|"cuerpo"| n54
  n1 -->|"cuerpo"| n3
```

**Explicación:** Dos declaraciones en el mismo `letrec-exp`: cada lista tiene dos elementos (`[0]` para `par`, `[1]` para `impar`). Cada cuerpo llama a la otra función; las dos se ven porque comparten el mismo ambiente recursivo. Resultado: `true`.

---

### Ejemplo 28 — Transacciones: atomic que confirma un literal

**Expresión concreta:**

```scheme
atomic 1 onfail (m) 0 end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["atomic-exp"]
  n4["lit-exp"]
  n5["1"]
  n4 -->|"numero"| n5
  n3 -->|"cuerpo"| n4
  n6["m"]
  n3 -->|"id"| n6
  n7["lit-exp"]
  n8["0"]
  n7 -->|"numero"| n8
  n3 -->|"manejador"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** `atomic-exp` tiene tres campos: el `cuerpo`, el identificador `id` del manejador (`m`) y el `manejador`. El cuerpo termina sin abortar, así que se confirma y el bloque vale lo que vale el cuerpo: `1`.

---

### Ejemplo 29 — Transacciones: atomic que confirma una escritura

**Expresión concreta:**

```scheme
let c = ref(0) in atomic set c := 5 onfail (m) unit end end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["c"]
  n3 -->|"ids[0]"| n4
  n5["ref-exp"]
  n6["lit-exp"]
  n7["0"]
  n6 -->|"numero"| n7
  n5 -->|"exp"| n6
  n3 -->|"exps[0]"| n5
  n8["atomic-exp"]
  n9["set-exp"]
  n10["var-exp"]
  n11["c"]
  n10 -->|"id"| n11
  n9 -->|"referencia"| n10
  n12["lit-exp"]
  n13["5"]
  n12 -->|"numero"| n13
  n9 -->|"valor"| n12
  n8 -->|"cuerpo"| n9
  n14["m"]
  n8 -->|"id"| n14
  n15["unit-exp"]
  n8 -->|"manejador"| n15
  n3 -->|"cuerpo"| n8
  n1 -->|"cuerpo"| n3
```

**Explicación:** El cuerpo del `atomic-exp` es un `set-exp`. Como no hay `abort`, la escritura queda en el almacén y la entrada que el registro de la transacción había guardado se descarta. El bloque devuelve `unit`.

---

### Ejemplo 30 — Transacciones: las lecturas ven lo tentativo

**Expresión concreta:**

```scheme
let c = ref(1) in atomic begin set c := 2; deref(c) end onfail (m) -1 end end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["c"]
  n3 -->|"ids[0]"| n4
  n5["ref-exp"]
  n6["lit-exp"]
  n7["1"]
  n6 -->|"numero"| n7
  n5 -->|"exp"| n6
  n3 -->|"exps[0]"| n5
  n8["atomic-exp"]
  n9["begin-exp"]
  n10["set-exp"]
  n11["var-exp"]
  n12["c"]
  n11 -->|"id"| n12
  n10 -->|"referencia"| n11
  n13["lit-exp"]
  n14["2"]
  n13 -->|"numero"| n14
  n10 -->|"valor"| n13
  n9 -->|"primera"| n10
  n15["deref-exp"]
  n16["var-exp"]
  n17["c"]
  n16 -->|"id"| n17
  n15 -->|"exp"| n16
  n9 -->|"resto[0]"| n15
  n8 -->|"cuerpo"| n9
  n18["m"]
  n8 -->|"id"| n18
  n19["lit-exp"]
  n20["-1"]
  n19 -->|"numero"| n20
  n8 -->|"manejador"| n19
  n3 -->|"cuerpo"| n8
  n1 -->|"cuerpo"| n3
```

**Explicación:** Dentro del `begin-exp` del cuerpo, `deref-exp` lee la celda después del `set-exp` de la misma transacción y ve el valor nuevo. El manejador `-1` es `lit-exp -1`. Resultado: `2`.

---

### Ejemplo 31 — Aborto: el manejador recibe el mensaje

**Expresión concreta:**

```scheme
atomic abort("fallo") onfail (m) m end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["atomic-exp"]
  n4["abort-exp"]
  n5["cadena-exp"]
  n6["#quot;fallo#quot;"]
  n5 -->|"cadena"| n6
  n4 -->|"exp"| n5
  n3 -->|"cuerpo"| n4
  n7["m"]
  n3 -->|"id"| n7
  n8["var-exp"]
  n9["m"]
  n8 -->|"id"| n9
  n3 -->|"manejador"| n8
  n1 -->|"cuerpo"| n3
```

**Explicación:** El cuerpo es un `abort-exp` con una `cadena-exp`. El manejador es `var-exp m`: al abortar, `m` queda ligado al mensaje y el bloque vale lo que vale el manejador: `fallo`.

---

### Ejemplo 32 — Aborto: la escritura se revierte

**Expresión concreta:**

```scheme
let c = ref(1) in begin atomic begin set c := 2; abort("x") end onfail (m) unit end; deref(c) end end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["c"]
  n3 -->|"ids[0]"| n4
  n5["ref-exp"]
  n6["lit-exp"]
  n7["1"]
  n6 -->|"numero"| n7
  n5 -->|"exp"| n6
  n3 -->|"exps[0]"| n5
  n8["begin-exp"]
  n9["atomic-exp"]
  n10["begin-exp"]
  n11["set-exp"]
  n12["var-exp"]
  n13["c"]
  n12 -->|"id"| n13
  n11 -->|"referencia"| n12
  n14["lit-exp"]
  n15["2"]
  n14 -->|"numero"| n15
  n11 -->|"valor"| n14
  n10 -->|"primera"| n11
  n16["abort-exp"]
  n17["cadena-exp"]
  n18["#quot;x#quot;"]
  n17 -->|"cadena"| n18
  n16 -->|"exp"| n17
  n10 -->|"resto[0]"| n16
  n9 -->|"cuerpo"| n10
  n19["m"]
  n9 -->|"id"| n19
  n20["unit-exp"]
  n9 -->|"manejador"| n20
  n8 -->|"primera"| n9
  n21["deref-exp"]
  n22["var-exp"]
  n23["c"]
  n22 -->|"id"| n23
  n21 -->|"exp"| n22
  n8 -->|"resto[0]"| n21
  n3 -->|"cuerpo"| n8
  n1 -->|"cuerpo"| n3
```

**Explicación:** El `begin-exp` exterior tiene el `atomic-exp` y después un `deref-exp`. Dentro del bloque, `set-exp` escribe 2 y luego `abort-exp` revierte la celda a 1. El `deref-exp` final lee 1. Resultado: `1`.

---

### Ejemplo 33 — Aborto: la celda creada adentro se descarta

**Expresión concreta:**

```scheme
atomic let t = ref(9) in abort("descartar") end onfail (m) length(m) end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["atomic-exp"]
  n4["let-exp"]
  n5["t"]
  n4 -->|"ids[0]"| n5
  n6["ref-exp"]
  n7["lit-exp"]
  n8["9"]
  n7 -->|"numero"| n8
  n6 -->|"exp"| n7
  n4 -->|"exps[0]"| n6
  n9["abort-exp"]
  n10["cadena-exp"]
  n11["#quot;descartar#quot;"]
  n10 -->|"cadena"| n11
  n9 -->|"exp"| n10
  n4 -->|"cuerpo"| n9
  n3 -->|"cuerpo"| n4
  n12["m"]
  n3 -->|"id"| n12
  n13["prim-exp"]
  n14["length-prim"]
  n13 -->|"prim"| n14
  n15["var-exp"]
  n16["m"]
  n15 -->|"id"| n16
  n13 -->|"args[0]"| n15
  n3 -->|"manejador"| n13
  n1 -->|"cuerpo"| n3
```

**Explicación:** El cuerpo del `atomic-exp` es un `let-exp` cuya expresión `ref-exp` reserva una celda nueva dentro de la transacción. Al abortar, esa celda deja de existir. El manejador es `length(m)` sobre el mensaje `descartar`: `9`.

---

### Ejemplo 34 — Anidamiento: la hija aborta y la atrapa su propio manejador

**Expresión concreta:**

```scheme
atomic atomic abort("hija") onfail (m) 1 end onfail (m) 2 end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["atomic-exp"]
  n4["atomic-exp"]
  n5["abort-exp"]
  n6["cadena-exp"]
  n7["#quot;hija#quot;"]
  n6 -->|"cadena"| n7
  n5 -->|"exp"| n6
  n4 -->|"cuerpo"| n5
  n8["m"]
  n4 -->|"id"| n8
  n9["lit-exp"]
  n10["1"]
  n9 -->|"numero"| n10
  n4 -->|"manejador"| n9
  n3 -->|"cuerpo"| n4
  n11["m"]
  n3 -->|"id"| n11
  n12["lit-exp"]
  n13["2"]
  n12 -->|"numero"| n13
  n3 -->|"manejador"| n12
  n1 -->|"cuerpo"| n3
```

**Explicación:** El `cuerpo` del `atomic-exp` exterior es otro `atomic-exp`. El aborto lo atrapa el bloque más interno, cuyo manejador devuelve 1; el exterior termina bien con ese valor. Resultado: `1`.

---

### Ejemplo 35 — Anidamiento: un aborto en el manejador lo atrapa el padre

**Expresión concreta:**

```scheme
atomic atomic abort("a") onfail (m) abort(concat(m, "b")) end onfail (m) m end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["atomic-exp"]
  n4["atomic-exp"]
  n5["abort-exp"]
  n6["cadena-exp"]
  n7["#quot;a#quot;"]
  n6 -->|"cadena"| n7
  n5 -->|"exp"| n6
  n4 -->|"cuerpo"| n5
  n8["m"]
  n4 -->|"id"| n8
  n9["abort-exp"]
  n10["prim-exp"]
  n11["concat-prim"]
  n10 -->|"prim"| n11
  n12["var-exp"]
  n13["m"]
  n12 -->|"id"| n13
  n10 -->|"args[0]"| n12
  n14["cadena-exp"]
  n15["#quot;b#quot;"]
  n14 -->|"cadena"| n15
  n10 -->|"args[1]"| n14
  n9 -->|"exp"| n10
  n4 -->|"manejador"| n9
  n3 -->|"cuerpo"| n4
  n16["m"]
  n3 -->|"id"| n16
  n17["var-exp"]
  n18["m"]
  n17 -->|"id"| n18
  n3 -->|"manejador"| n17
  n1 -->|"cuerpo"| n3
```

**Explicación:** El `manejador` del `atomic-exp` interior es otro `abort-exp`. Ese manejador corre fuera de la transacción hija, así que su aborto lo atrapa el `atomic-exp` exterior, cuyo manejador devuelve `m`. Resultado: `ab`.

---

### Ejemplo 36 — Anidamiento: la hija confirma y el padre aborta

**Expresión concreta:**

```scheme
let x = ref(0) in begin atomic begin atomic set x := 1 onfail (m) unit end; abort("padre") end onfail (m) unit end; deref(x) end end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["x"]
  n3 -->|"ids[0]"| n4
  n5["ref-exp"]
  n6["lit-exp"]
  n7["0"]
  n6 -->|"numero"| n7
  n5 -->|"exp"| n6
  n3 -->|"exps[0]"| n5
  n8["begin-exp"]
  n9["atomic-exp"]
  n10["begin-exp"]
  n11["atomic-exp"]
  n12["set-exp"]
  n13["var-exp"]
  n14["x"]
  n13 -->|"id"| n14
  n12 -->|"referencia"| n13
  n15["lit-exp"]
  n16["1"]
  n15 -->|"numero"| n16
  n12 -->|"valor"| n15
  n11 -->|"cuerpo"| n12
  n17["m"]
  n11 -->|"id"| n17
  n18["unit-exp"]
  n11 -->|"manejador"| n18
  n10 -->|"primera"| n11
  n19["abort-exp"]
  n20["cadena-exp"]
  n21["#quot;padre#quot;"]
  n20 -->|"cadena"| n21
  n19 -->|"exp"| n20
  n10 -->|"resto[0]"| n19
  n9 -->|"cuerpo"| n10
  n22["m"]
  n9 -->|"id"| n22
  n23["unit-exp"]
  n9 -->|"manejador"| n23
  n8 -->|"primera"| n9
  n24["deref-exp"]
  n25["var-exp"]
  n26["x"]
  n25 -->|"id"| n26
  n24 -->|"exp"| n25
  n8 -->|"resto[0]"| n24
  n3 -->|"cuerpo"| n8
  n1 -->|"cuerpo"| n3
```

**Explicación:** Dentro del `begin-exp` del bloque exterior, el `atomic-exp` hijo confirma la escritura `x := 1`; luego `abort-exp` aborta el padre. Al confirmar, la hija pasó su registro al padre, y el padre revierte también esa escritura. Resultado: `0`.

---

### Ejemplo 37 — Registros: declaración y construcción

**Expresión concreta:**

```scheme
record P { x: int, y: int } new P { x = 1, y = 2 }
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["decl-reg"]
  n3["P"]
  n2 -->|"nombre"| n3
  n4["x"]
  n2 -->|"campos[0]"| n4
  n5["y"]
  n2 -->|"campos[1]"| n5
  n6["int-tipo"]
  n2 -->|"tipos[0]"| n6
  n7["int-tipo"]
  n2 -->|"tipos[1]"| n7
  n1 -->|"declaraciones[0]"| n2
  n8["new-exp"]
  n9["P"]
  n8 -->|"nombre"| n9
  n10["x"]
  n8 -->|"campos[0]"| n10
  n11["y"]
  n8 -->|"campos[1]"| n11
  n12["lit-exp"]
  n13["1"]
  n12 -->|"numero"| n13
  n8 -->|"exps[0]"| n12
  n14["lit-exp"]
  n15["2"]
  n14 -->|"numero"| n15
  n8 -->|"exps[1]"| n14
  n1 -->|"cuerpo"| n8
```

**Explicación:** `declaraciones[0]` es un `decl-reg` con sus listas paralelas de `campos` y `tipos`. El cuerpo es un `new-exp` con los nombres de los campos y sus expresiones, también en listas paralelas. Tipo `P`; valor `P {x = 1, y = 2}`.

---

### Ejemplo 38 — Registros: acceso a un campo

**Expresión concreta:**

```scheme
record P { x: int } field(new P { x = 7 }, x)
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["decl-reg"]
  n3["P"]
  n2 -->|"nombre"| n3
  n4["x"]
  n2 -->|"campos[0]"| n4
  n5["int-tipo"]
  n2 -->|"tipos[0]"| n5
  n1 -->|"declaraciones[0]"| n2
  n6["field-exp"]
  n7["new-exp"]
  n8["P"]
  n7 -->|"nombre"| n8
  n9["x"]
  n7 -->|"campos[0]"| n9
  n10["lit-exp"]
  n11["7"]
  n10 -->|"numero"| n11
  n7 -->|"exps[0]"| n10
  n6 -->|"exp"| n7
  n12["x"]
  n6 -->|"campo"| n12
  n1 -->|"cuerpo"| n6
```

**Explicación:** `field-exp` tiene la expresión del registro (aquí un `new-exp`) y el nombre del campo (`x`) como hoja. El chequeador verifica que `P` declare `x`. Resultado: `7`.

---

### Ejemplo 39 — Registros: un campo mutable

**Expresión concreta:**

```scheme
record C { saldo: ref(int) } let c = new C { saldo = ref(10) } in set field(c, saldo) := 20 end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["decl-reg"]
  n3["C"]
  n2 -->|"nombre"| n3
  n4["saldo"]
  n2 -->|"campos[0]"| n4
  n5["ref-tipo"]
  n6["int-tipo"]
  n5 -->|"contenido"| n6
  n2 -->|"tipos[0]"| n5
  n1 -->|"declaraciones[0]"| n2
  n7["let-exp"]
  n8["c"]
  n7 -->|"ids[0]"| n8
  n9["new-exp"]
  n10["C"]
  n9 -->|"nombre"| n10
  n11["saldo"]
  n9 -->|"campos[0]"| n11
  n12["ref-exp"]
  n13["lit-exp"]
  n14["10"]
  n13 -->|"numero"| n14
  n12 -->|"exp"| n13
  n9 -->|"exps[0]"| n12
  n7 -->|"exps[0]"| n9
  n15["set-exp"]
  n16["field-exp"]
  n17["var-exp"]
  n18["c"]
  n17 -->|"id"| n18
  n16 -->|"exp"| n17
  n19["saldo"]
  n16 -->|"campo"| n19
  n15 -->|"referencia"| n16
  n20["lit-exp"]
  n21["20"]
  n20 -->|"numero"| n21
  n15 -->|"valor"| n20
  n7 -->|"cuerpo"| n15
  n1 -->|"cuerpo"| n7
```

**Explicación:** El campo `saldo` es de tipo `ref-tipo(int-tipo)`. El `set-exp` tiene como `referencia` un `field-exp`: el registro es inmutable, pero la celda que guarda en su campo sí se puede escribir. Resultado: `unit`.

---

### Ejemplo 40 — Tipos: anotaciones de tipo compuestas

**Expresión concreta:**

```scheme
proc (f: (int -> bool), r: ref(string)) unit end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["proc-exp"]
  n4["f"]
  n3 -->|"ids[0]"| n4
  n5["r"]
  n3 -->|"ids[1]"| n5
  n6["proc-tipo"]
  n7["int-tipo"]
  n6 -->|"argumentos[0]"| n7
  n8["bool-tipo"]
  n6 -->|"resultado"| n8
  n3 -->|"tipos[0]"| n6
  n9["ref-tipo"]
  n10["string-tipo"]
  n9 -->|"contenido"| n10
  n3 -->|"tipos[1]"| n9
  n11["unit-exp"]
  n3 -->|"cuerpo"| n11
  n1 -->|"cuerpo"| n3
```

**Explicación:** Los tipos declarados son subárboles: `tipos[0]` es un `proc-tipo` con `argumentos[0]` = `int-tipo` y `resultado` = `bool-tipo`, y `tipos[1]` es `ref-tipo(string-tipo)`. Tipo del programa: `((int -> bool), ref(string) -> unit)`.

---

### Ejemplo 41 — Tipos: programa que el chequeador rechaza (anexo 9)

**Expresión concreta:**

```scheme
let bandera = ref(true) in set bandera := 1 end
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["let-exp"]
  n4["bandera"]
  n3 -->|"ids[0]"| n4
  n5["ref-exp"]
  n6["true-exp"]
  n5 -->|"exp"| n6
  n3 -->|"exps[0]"| n5
  n7["set-exp"]
  n8["var-exp"]
  n9["bandera"]
  n8 -->|"id"| n9
  n7 -->|"referencia"| n8
  n10["lit-exp"]
  n11["1"]
  n10 -->|"numero"| n11
  n7 -->|"valor"| n10
  n3 -->|"cuerpo"| n7
  n1 -->|"cuerpo"| n3
```

**Explicación:** El árbol se construye sin problema: el error no es sintáctico. El chequeador recorre el árbol, da a `bandera` el tipo `ref(bool)` y, en el `set-exp`, encuentra `int` donde esperaba `bool`. Reporta `set: Se esperaba tipo bool y se encontro int` y el programa no se evalúa.

---

### Ejemplo 42 — Tipos: deref de algo que no es una referencia

**Expresión concreta:**

```scheme
deref(5)
```

**AST:**

```mermaid
graph TD
  n1["un-programa"]
  n2["lista vacia"]
  n1 -->|"declaraciones"| n2
  n3["deref-exp"]
  n4["lit-exp"]
  n5["5"]
  n4 -->|"numero"| n5
  n3 -->|"exp"| n4
  n1 -->|"cuerpo"| n3
```

**Explicación:** `deref-exp` sobre un `lit-exp`. El parser acepta el árbol, pero el chequeador exige que el operando sea `ref(T)` y encuentra `int`. Reporta `deref: Se esperaba tipo ref(T) y se encontro int`.

---

## 3. Traza de evaluación (si la pide el enunciado)

> Si el enunciado incluye un ejercicio de traza de evaluación
> (típicamente en la notación $\textit{value-of}$ de EOPL), complete
> esta sección. Cada paso debe mostrar la expresión evaluada, el
> ambiente y el resultado intermedio.

**Expresión a evaluar:**

```scheme
let x = 2 in
  let f = proc (y: int) +(x, y) end in
    apply f (3)
  end
end
```

**Ambiente inicial:** $\rho_0 = [\,]$, el ambiente vacío (`amb-vacio`): el programa no tiene variables libres.

**Pasos de la traza:**

1. $\text{value-of}(\texttt{let x = 2 in } E_1 \texttt{ end},\, \rho_0)$
2. $\quad \rightarrow \text{value-of}(\texttt{2},\, \rho_0) = 2$, y se extiende el ambiente: $\rho_1 = [\,x = 2\,]\rho_0$
3. $\quad \rightarrow \text{value-of}(E_1,\, \rho_1)$, con $E_1 = \texttt{let f = proc (y: int) +(x, y) end in apply f (3) end}$
4. $\quad \rightarrow \text{value-of}(\texttt{proc (y: int) +(x, y) end},\, \rho_1) = \text{proc-val}((y),\ \texttt{+(x, y)},\ \rho_1)$
5. $\quad \rightarrow \text{value-of}(\texttt{apply f (3)},\, \rho_2)$, con $\rho_2 = [\,f = \text{proc-val}((y),\ \texttt{+(x, y)},\ \rho_1)\,]\rho_1$
6. $\quad \rightarrow \text{value-of}(\texttt{f},\, \rho_2) = \text{proc-val}((y),\ \texttt{+(x, y)},\ \rho_1)$ y $\text{value-of}(\texttt{3},\, \rho_2) = 3$
7. $\quad \rightarrow \text{value-of}(\texttt{+(x, y)},\, \rho_3)$, con $\rho_3 = [\,y = 3\,]\rho_1$: se extiende el ambiente **de la clausura**, no $\rho_2$
8. $\quad \rightarrow \text{value-of}(\texttt{x},\, \rho_3) + \text{value-of}(\texttt{y},\, \rho_3) = 2 + 3$
9. $\quad \rightarrow 5$

**Diagrama de la cadena de ambientes** (obligatorio — usar Mermaid,
incluir siempre el ambiente vacío al final, flechas del ambiente que
extiende hacia el ambiente extendido):

```mermaid
graph LR
  E3["ρ_3: y=3"] -->|extiende| E1["ρ_1: x=2"]
  E2["ρ_2: f=clausura(y, +(x, y), ρ_1)"] -->|extiende| E1
  E1 -->|extiende| V["ρ_0: amb-vacio"]
  classDef empty fill:#eee,stroke:#888,color:#555;
  class V empty;
```

El cuerpo del procedimiento se evalúa en $\rho_3$, que extiende $\rho_1$
(el ambiente donde se definió `f`) y no $\rho_2$ (el ambiente donde se
llamó). Eso es el alcance léxico: `x` se busca en el ambiente de la
definición. Los ambientes ligan identificadores directamente a valores;
la mutación pasa por las referencias del almacén, no por el ambiente.

---

## 4. Estado del almacén en una transacción (si la pide el enunciado)

> Si el lenguaje tiene almacén y bloques transaccionales, incluya al
> menos un ejemplo con el almacén dibujado en tres momentos: antes de
> entrar al bloque, dentro de él con las escrituras hechas, y después
> de revertir. Cada celda va con su posición y su contenido, y el
> registro de la transacción con el valor anterior de cada celda que
> el bloque escribió.

**Programa:**

```text
let saldo = ref(100), intentos = ref(0) in
  begin
    atomic
      begin
        set saldo := -(deref(saldo), 150);
        let temporal = ref(deref(saldo)) in
          if <(deref(temporal), 0)
            then abort("fondos insuficientes")
            else deref(temporal)
          end
        end
      end
    onfail (m) -1
    end;
    deref(saldo)
  end
end
```

Resultado: `100`. El bloque devuelve `-1` y `saldo` vuelve a su valor de entrada.

**Antes de entrar al bloque:**

```mermaid
graph LR
  subgraph almacen_0 [Almacén al entrar]
    c0["0: 100 (saldo)"]
    c1["1: 0 (intentos)"]
  end
```

Al abrir la transacción, el límite es 2 (la siguiente posición libre) y el registro está vacío.

**Dentro del bloque, con las escrituras hechas:**

```mermaid
graph LR
  subgraph almacen_1 [Almacén dentro del bloque]
    d0["0: -50 (saldo)"]
    d1["1: 0 (intentos)"]
    d2["2: -50 (temporal, creada adentro)"]
  end
  subgraph diario [Registro de la transacción]
    r0["0 → 100"]
  end
  classDef nuevo fill:#fff3cd,stroke:#b8860b;
  class d0,d2 nuevo;
```

**Después de revertir:**

```mermaid
graph LR
  subgraph almacen_2 [Almacén tras revertir]
    e0["0: 100 (saldo)"]
    e1["1: 0 (intentos)"]
  end
```

**Explicación:** el bloque escribió en la celda 0 (`saldo`) y reservó la
celda 2 (`temporal`). Antes de la primera escritura en la celda 0, el
registro guardó su valor anterior, `0 → 100`. La celda 1 no se escribió y
por eso no está en el registro. La celda 2 no se registra porque su
posición es mayor o igual que el límite de la transacción: se creó adentro.
Dentro del bloque, `deref(saldo)` ve el valor tentativo `-50`, la prueba
`<(-50, 0)` es verdadera y se ejecuta `abort`. Al revertir, la celda 0
recupera `100` desde el registro y la siguiente posición libre vuelve al
límite 2, así que la celda 2 deja de existir. El almacén queda idéntico al
de la entrada; después se evalúa el manejador con `m = "fondos insuficientes"`.

### Transacciones anidadas (anexo, ejemplo 4)

```text
let a = ref(1), b = ref(1) in
  begin
    atomic
      begin
        set a := 2;
        atomic
          begin
            set b := 99;
            abort("la hija falla")
          end
        onfail (m) print(m)
        end;
        set b := +(deref(b), 10)
      end
    onfail (m) print("aqui no deberia entrar")
    end;
    print(deref(a));
    print(deref(b))
  end
end
```

Cada `atomic` apila su propia transacción con su límite y su registro.

**Antes de los bloques:**

```mermaid
graph LR
  subgraph almacen_a0 [Almacén al entrar]
    a0["0: 1 (a)"]
    a1["1: 1 (b)"]
  end
```

**Dentro de la hija, antes del aborto:**

```mermaid
graph LR
  subgraph almacen_a1 [Almacén]
    f0["0: 2 (a)"]
    f1["1: 99 (b)"]
  end
  subgraph registro_padre [Registro del padre]
    p0["0 → 1"]
  end
  subgraph registro_hija [Registro de la hija]
    h1["1 → 1"]
  end
  classDef nuevo fill:#fff3cd,stroke:#b8860b;
  class f0,f1 nuevo;
```

**Después del aborto de la hija:**

```mermaid
graph LR
  subgraph almacen_a2 [Almacén]
    g0["0: 2 (a)"]
    g1["1: 1 (b)"]
  end
  subgraph registro_padre2 [Registro del padre]
    q0["0 → 1"]
  end
```

**Al confirmar el padre:**

```mermaid
graph LR
  subgraph almacen_a3 [Almacén final]
    k0["0: 2 (a)"]
    k1["1: 11 (b)"]
  end
```

**Traza:** el padre registra `0 → 1` al escribir `a := 2`. La hija abre su
propia transacción y registra `1 → 1` al escribir `b := 99`. El `abort` de
la hija revierte solo su registro: `b` vuelve a 1 y la escritura del padre
sobre `a` no se toca. El manejador de la hija imprime `la hija falla` y el
padre sigue: `set b := +(deref(b), 10)` parte de 1, el padre registra
`1 → 1` y escribe 11. El padre termina bien y confirma, así que su registro
se descarta y el almacén queda con `a = 2`, `b = 11`. La consola muestra
`la hija falla`, `2` y `11`; el manejador del padre nunca se ejecuta.

Si una hija confirma, su registro pasa al padre (solo las celdas que ya
existían al abrir el padre y que el padre no tenía registradas), y por eso
un aborto posterior del padre deshace también lo que la hija confirmó
(ejemplo 36). Lo que escribe `print` no forma parte del almacén y no se
revierte (anexo, ejemplo 8).

---

## 5. Referencias

- Friedman, D. P., & Wand, M. *Essentials of Programming Languages*,
  3.ª ed., MIT Press, 2008. Secciones 2.4 y 2.5 (ASTs),
  2.2 y 3.2 (ambientes), 4.2 (almacén), 7.3 (chequeo de tipos) y
  apéndice B (SLLGEN).
- Enunciado del proyecto final: *Construcción interpretador TxLang-UV*,
  C. A. Delgado S., Universidad del Valle, 2026.
- Documentación de Racket, lenguaje `#lang eopl`:
  https://docs.racket-lang.org/eopl/
- Documentación de Mermaid (diagramas de flujo):
  https://mermaid.js.org/syntax/flowchart.html
