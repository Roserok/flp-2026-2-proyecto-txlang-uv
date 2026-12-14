#lang eopl
;Autores: Oliver De Jesus Arboleda Baez 2459684, Maria Fernanda Betancourt Montoya 2459510, Kevin Andres Rosero Romo 2459554


(require "interprete-txlang.rkt")
(require (only-in racket/base with-handlers exn:fail? exn-message))

;; Verificacion de un registro
(define verificar-registro
  (lambda (programa esperado)
    (let ((resultado (correr programa)))
      (if (string=? resultado esperado)
          (eopl:printf "ok: ~a~%" programa)
          (eopl:error 'registro "~a esperaba ~s y obtuvo ~s"
                      programa esperado resultado)))))

(define verificar-rechazo
  (lambda (programa esperado)
    (let ((mensaje (with-handlers ((exn:fail? exn-message))
                     (tipo-del-programa programa)
                     "programa aceptado")))
      (if (string=? mensaje esperado)
          (eopl:printf "rechazo correcto: ~a~%" mensaje)
          (eopl:error 'registro "~a esperaba ~s y obtuvo ~s"
                      programa esperado mensaje)))))

(define punto "record Punto {x: int, y: int} ")
(define cuenta "record Cuenta {saldo: ref(int)} ")

(verificar-registro (string-append punto "new Punto {x = 2, y = 3}")
                    "Punto {x = 2, y = 3}")
(verificar-registro (string-append punto "field(new Punto {y = 3, x = 2}, x)") "2")
(verificar-registro
 (string-append punto "==(new Punto {x = 2, y = 3}, new Punto {y = 3, x = 2})")
 "true")
(verificar-registro
 (string-append punto "!=(new Punto {x = 2, y = 3}, new Punto {x = 2, y = 4})")
 "true")
(verificar-registro
 (string-append punto "record Caja {p: Punto}
  field(field(new Caja {p = new Punto {x = 1, y = 7}}, p), y)") "7")
(verificar-registro
 (string-append punto "let f = proc (p: Punto) field(p, x) end
  in apply f (new Punto {x = 8, y = 9}) end") "8")
(verificar-registro
 (string-append cuenta "let r = ref(10) in let c = new Cuenta {saldo = r} in
  begin set field(c, saldo) := 25; deref(r) end end end") "25")
(verificar-registro
 (string-append cuenta "let c = new Cuenta {saldo = ref(10)} in
  atomic begin set field(c, saldo) := 20; abort(\"cancelar\") end
  onfail (m) deref(field(c, saldo)) end end") "10")

(verificar-rechazo (string-append punto "new Punto {x = 1}")
                   "new: Faltan campos o sobran campos en Punto")
(verificar-rechazo (string-append punto "new Punto {x = 1, y = 2, z = 3}")
                   "new: Faltan campos o sobran campos en Punto")
(verificar-rechazo (string-append punto "new Punto {x = 1, x = 2}")
                   "new: Un campo se dio mas de una vez")
(verificar-rechazo (string-append punto "new Punto {x = true, y = 2}")
                   "new: Se esperaba tipo int y se encontro bool")
(verificar-rechazo (string-append punto "field(new Punto {x = 1, y = 2}, z)")
                   "field: El campo z no existe en el registro")
(verificar-rechazo "new Ausente {x = 1}"
                   "new: El tipo de registro Ausente no esta declarado")
