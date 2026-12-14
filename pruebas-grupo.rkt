#lang eopl
;Autores: Oliver De Jesus Arboleda Baez 2459684, Maria Fernanda Betancourt Montoya 2459510, Kevin Andres Rosero Romo 2459554

;; Pruebas del grupo. Ejecutar con racket pruebas-grupo.rkt.

(require (only-in racket/base with-handlers exn:fail? exn-message))
(require "interprete-txlang.rkt")

(define pasadas 0)
(define fallidas 0)

;; Corre el programa y, si aborta, devuelve el mensaje precedido de ERROR.
(define intentar
  (lambda (texto)
    (with-handlers ((exn:fail? (lambda (e) (string-append "ERROR: " (exn-message e)))))
      (correr texto))))

(define empieza-con-error?
  (lambda (texto)
    (and (>= (string-length texto) 5) (string=? (substring texto 0 5) "ERROR"))))

(define verificar
  (lambda (etiqueta obtenido esperado)
    (if (string=? obtenido esperado)
        (begin (set! pasadas (+ pasadas 1))
               (eopl:printf "  ok    ~a~%" etiqueta))
        (begin (set! fallidas (+ fallidas 1))
               (eopl:printf "  FALLA ~a: se esperaba ~s y llegó ~s~%"
                            etiqueta esperado obtenido)))))

;; El programa devuelve el texto esperado.
(define prueba
  (lambda (etiqueta texto esperado)
    (verificar etiqueta (intentar texto) esperado)))

;; El chequeador asigna al programa el tipo esperado.
(define prueba-tipo
  (lambda (etiqueta texto esperado)
    (verificar etiqueta
               (intentar-tipo texto)
               esperado)))

;; Ejecuta solamente el chequeador estatico.
(define intentar-tipo
  (lambda (texto)
    (with-handlers ((exn:fail? (lambda (e) (string-append "ERROR: " (exn-message e)))))
      (tipo-del-programa texto))))

(define contiene-texto?
  (lambda (texto fragmento)
    (let ((n (string-length texto))
          (m (string-length fragmento)))
      (letrec ((buscar
                (lambda (posicion)
                  (cond
                    ((> (+ posicion m) n) #f)
                    ((string=? (substring texto posicion (+ posicion m)) fragmento) #t)
                    (else (buscar (+ posicion 1)))))))
        (buscar 0)))))

;; Un programa mal tipado debe rechazarse antes de evaluarse y reportar el
;; tipo esperado y el encontrado.
(define prueba-tipo-rechazo
  (lambda (etiqueta texto mensaje-esperado)
    (let ((resultado (intentar-tipo texto)))
      (if (and (empieza-con-error? resultado)
               (contiene-texto? resultado mensaje-esperado))
          (begin (set! pasadas (+ pasadas 1))
                 (eopl:printf "  ok    ~a  [~a]~%" etiqueta resultado))
          (begin (set! fallidas (+ fallidas 1))
                 (eopl:printf "  FALLA ~a: se esperaba el mensaje ~s y llegó ~s~%"
                              etiqueta mensaje-esperado resultado))))))

;; El programa se rechaza, por el chequeador o por el intérprete.
(define prueba-rechazo
  (lambda (etiqueta texto)
    (let ((r (intentar texto)))
      (if (empieza-con-error? r)
          (begin (set! pasadas (+ pasadas 1))
                 (eopl:printf "  ok    ~a  [~a]~%" etiqueta r))
          (begin (set! fallidas (+ fallidas 1))
                 (eopl:printf "  FALLA ~a: se esperaba un rechazo y llegó ~s~%" etiqueta r))))))

;; unparse del árbol de un texto vuelve a parsear al mismo árbol.
(define ida-y-vuelta
  (lambda (etiqueta texto)
    (let ((una (unparse (scan&parse texto))))
      (verificar etiqueta (unparse (scan&parse una)) una))))

;;; ==========================================================
;;; Primera entrega: léxico, gramática, unparse y núcleo
;;; ==========================================================

(eopl:printf "~%== Primera entrega ==~%")


;; Estas pruebas validan el alcance de sintaxis de la primera entrega. Las
;; construcciones de segunda entrega se parsean y se reconstruyen, aunque su
;; evaluación se implementa posteriormente.
(ida-y-vuelta "comentarios y let"
                "let x = 1 // comentario de linea\n in x end")
(ida-y-vuelta "literales y condicional con elif"
                "if false then \"hola\" elif true then 'a' else \"fin\" end")
(ida-y-vuelta "referencia, secuencia y ciclo"
                "let c = ref(0) in begin while <(deref(c), 2) do set c := +(deref(c), 1) end; deref(c) end end")
(ida-y-vuelta "procedimiento con tipo de referencia"
                "apply proc (r: ref(int), activo: bool) if activo then deref(r) else 0 end end (ref(7), true)")
(ida-y-vuelta "letrec con dos funciones"
                "letrec int par (n: int) = if ==(n, 0) then 1 else apply impar (-(n, 1)) end bool impar (n: int) = if ==(n, 0) then false else apply par (-(n, 1)) end in apply par (4) end")
(ida-y-vuelta "registro, atomic y abort"
                "record Cuenta { saldo: ref(int) } let c = new Cuenta { saldo = ref(10) } in atomic set field(c, saldo) := 0 onfail (m) abort(m) end end")

;; Pruebas de evaluación del núcleo de la primera entrega.
(prueba "literal flotante" "+(1.5, 2.5)" "4.0")
(prueba "literales cadena y caracter"
        "if true then \"hola\" else \"fin\" end"
        "hola")
(prueba "aritmetica entera y modulo"
        "+(+(%(17, 5), *(2, 3)), -(10, /(9, 2)))"
        "14")
(prueba "division por cero"
        "/(1, 0)"
        "ERROR: /: Division por cero")
(prueba "relacionales y booleanas"
        "if and(==(1, 1), and(>(3, 2), and(<(2, 3), and(>=(4, 4), and(<=(5, 5), !=(1, 2)))))) then true else false end"
        "true")
(prueba "cadenas y conversiones"
        "concat(to-string(+(2, 3)), to-string(to-number(\"4\")))"
        "54")
(prueba "print devuelve unit" "print(\"mensaje\")" "unit")
(prueba "let con ligaduras paralelas"
        "let x = 1 in let x = 2, y = x in y end end"
        "1")
(prueba "referencia, deref y set"
        "let c = ref(0) in begin set c := 5; deref(c) end end"
        "5")
(prueba-rechazo "deref exige referencia" "deref(5)")
(prueba "begin devuelve la ultima expresion" "begin 1; 2; 3 end" "3")
(prueba "if con elif"
        "if false then 0 elif false then 1 elif true then 2 else 3 end"
        "2")
(prueba-rechazo "if exige prueba booleana" "if 1 then 2 else 3 end")
(prueba "while y memoria mutable"
        "let c = ref(0) in begin while <(deref(c), 3) do set c := +(deref(c), 1) end; deref(c) end end"
        "3")
(prueba "procedimiento con alcance lexico"
        "let x = 10 in let f = proc (y: int) +(x, y) end in let x = 20 in apply f (1) end end end"
        "11")
(prueba-rechazo "apply verifica aridad" "apply proc (x: int) x end ()")
(prueba "letrec factorial"
        "letrec int fact (n: int) = if ==(n, 0) then 1 else *(n, apply fact (-(n, 1))) end in apply fact (5) end"
        "120")
(prueba "letrec con recursion mutua"
        "letrec bool par (n: int) = if ==(n, 0) then true else apply impar (-(n, 1)) end bool impar (n: int) = if ==(n, 0) then false else apply par (-(n, 1)) end in apply par (4) end"
        "true")

;;; ==========================================================
;;; Segunda entrega: transacciones, registros y tipos
;;; ==========================================================

(eopl:printf "~%== Segunda entrega ==~%")

;; ---------- Chequeo de tipos ----------

(prueba-tipo "tipo de un procedimiento"
             "proc (x: int) +(x, 1) end"
             "(int -> int)")
(prueba-tipo "tipo de una referencia"
             "let x = ref(1) in deref(x) end"
             "int")
(prueba-tipo "tipo de un bloque atomic"
             "atomic 1 onfail (m) 2 end"
             "int")
(prueba-tipo "tipo de un registro"
             "record Cuenta { titular: string, saldo: ref(int) } let c = new Cuenta { saldo = ref(10), titular = \"Ana\" } in field(c, saldo) end"
             "ref(int)")

(prueba-tipo-rechazo "set rechaza el tipo de contenido"
                      "let bandera = ref(true) in set bandera := 1 end"
                      "Se esperaba tipo bool y se encontro int")
(prueba-tipo-rechazo "deref exige una referencia"
                      "deref(5)"
                      "Se esperaba tipo ref(T) y se encontro int")
(prueba-tipo-rechazo "if exige una prueba booleana"
                      "if 1 then 2 else 3 end"
                      "Se esperaba tipo bool y se encontro int")
(prueba-tipo-rechazo "apply verifica el tipo del argumento"
                      "apply proc (b: bool) b end (1)"
                      "Se esperaba tipo bool y se encontro int")
(prueba-tipo-rechazo "atomic exige cuerpo y manejador del mismo tipo"
                      "atomic 1 onfail (m) \"error\" end"
                      "Se esperaba tipo int y se encontro string")

;; ---------- Transacciones: atomic y abort ----------

(prueba "atomic confirma: devuelve el valor del cuerpo"
        "let x = ref(5) in atomic begin set x := +(deref(x), 10); deref(x) end onfail (m) -1 end end"
        "15")
(prueba "atomic confirma: las escrituras quedan"
        "let x = ref(5) in begin atomic set x := 7 onfail (m) unit end; deref(x) end end"
        "7")
(prueba "abort revierte la celda a su valor de entrada"
        "let x = ref(100) in begin atomic begin set x := 1; set x := 2; abort(\"no\") end onfail (m) unit end; deref(x) end end"
        "100")
(prueba "el manejador recibe el mensaje y su valor es el del bloque"
        "atomic begin abort(\"fallo\"); \"no llega\" end onfail (m) concat(\"atrapado: \", m) end"
        "atrapado: fallo")
(prueba "dentro del bloque deref ve lo tentativo; el manejador ve lo revertido"
        "let x = ref(1) in atomic begin set x := 5; abort(to-string(deref(x))); \"\" end onfail (m) concat(m, to-string(deref(x))) end end"
        "51")
(prueba "las celdas creadas dentro del bloque se descartan"
        "let r = ref(ref(0)) in begin atomic begin set r := ref(7); set deref(r) := 8; abort(\"x\") end onfail (m) unit end; deref(deref(r)) end end"
        "0")
(prueba "anidamiento: la hija aborta y solo revierte lo suyo"
        "let a = ref(1), b = ref(1) in begin atomic begin set a := 2; atomic begin set b := 99; abort(\"hija\") end onfail (m) unit end; set b := +(deref(b), 10) end onfail (m) unit end; +(*(deref(a), 100), deref(b)) end end"
        "211")
(prueba "anidamiento: la hija confirma y el padre aborta, se revierte todo"
        "let x = ref(0) in begin atomic begin atomic set x := 5 onfail (m) unit end; abort(\"padre\") end onfail (m) unit end; deref(x) end end"
        "0")
(prueba "anidamiento: un abort en el manejador de la hija lo atrapa el padre"
        "let x = ref(0) in atomic begin set x := 1; atomic begin set x := 2; abort(\"a\"); unit end onfail (m) begin abort(concat(m, \"b\")); unit end end; \"no llega\" end onfail (m) concat(m, to-string(deref(x))) end end"
        "ab0")
(prueba "abort desde un procedimiento llamado dentro del bloque"
        "let x = ref(0), f = proc (r: ref(int)) begin set r := 9; abort(\"en proc\") end end in begin atomic apply f (x) onfail (m) unit end; deref(x) end end"
        "0")
(prueba "un bloque que aborta y otro que confirma sobre la misma celda"
        "let x = ref(0) in begin atomic begin set x := 50; abort(\"uno\") end onfail (m) unit end; atomic set x := +(deref(x), 3) onfail (m) unit end; deref(x) end end"
        "3")
(prueba "abort dentro de un while revierte todas las vueltas"
        "let i = ref(0) in begin atomic while true do if ==(deref(i), 4) then abort(\"tope\") else set i := +(deref(i), 1) end end onfail (m) unit end; deref(i) end end"
        "0")
(prueba-rechazo "abort fuera de un bloque atomic detiene el programa"
                "abort(\"suelto\")")
(prueba-rechazo "un error de ejecucion no lo atrapa onfail"
                "atomic /(1, 0) onfail (m) 0 end")

;; Division entre flotantes: es la division real, no la entera.
(prueba "division de flotantes con valores enteros"
        "/(5.0, 2.0)"
        "2.5")
(prueba "division de flotantes"
        "/(7.5, 2.5)"
        "3.0")
(prueba "division entera"
        "/(7, 2)"
        "3")

;; to-number tiene tipo (string -> int) y acepta cualquier cadena.
(prueba-tipo "tipo de to-number"
             "proc (s: string) to-number(s) end"
             "(string -> int)")
(prueba "to-number sobre un parametro"
        "let f = proc (s: string) +(to-number(s), 1) end in apply f (\"41\") end"
        "42")
(prueba "to-number sobre el contenido de una celda"
        "let r = ref(\"-7\") in to-number(deref(r)) end"
        "-7")
(prueba-rechazo "to-number rechaza un texto que no es entero"
                "to-number(\"2.5\")")
(prueba-rechazo "to-number rechaza una fraccion"
                "to-number(\"1/2\")")
(prueba-rechazo "to-number rechaza la notacion de Racket"
                "to-number(\"#x10\")")
(prueba-rechazo "to-number con un argumento que no es cadena"
                "to-number(5)")

;; El tipo de abort solo es comodin donde no se guarda un valor.
(prueba "ramas: un procedimiento normal y uno que aborta"
        "let f = if true then proc () 5 end else proc () abort(\"x\") end end in +(apply f (), 1) end"
        "6")
(prueba-rechazo "una referencia a un procedimiento que aborta no recibe otro"
                "let g = ref(proc () abort(\"x\") end) in begin set g := proc () 5 end; concat(apply deref(g) (), \"a\") end end")
(prueba "un procedimiento que aborta sirve donde se espera ( -> int)"
        "let r = ref(proc () 1 end) in begin set r := proc () abort(\"x\") end; atomic +(apply deref(r) (), 1) onfail (m) length(m) end end end"
        "1")

;;; ==========================================================
;;; Resumen
;;; ==========================================================

(eopl:printf "~%==========================================~%")
(eopl:printf "  pasadas ~s, fallidas ~s~%" pasadas fallidas)
(eopl:printf "==========================================~%")
