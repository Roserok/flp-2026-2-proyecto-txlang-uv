#lang eopl
;Autores: Oliver De Jesus Arboleda Baez 2459684, Maria Fernanda Betancourt Montoya 2459510, Kevin Andres Rosero Romo 2459554

(require "sintaxis.rkt")

;; El marcador interno representa abort(E): la expresion no retorna y, por
;; tanto, es compatible con el tipo que su contexto espere.
;; proc-tipo exige un resultado tipo?. El nombre interno empieza por
;; un caracter que nunca puede iniciar un identificador de TxLang.
(define tipo-aborto (registro-tipo '@aborto))
(define tipo-aborto? (lambda (t) (eq? t tipo-aborto)))

;; =========================================================
;; Ambiente de tipos

(define-datatype ambiente-tipos ambiente-tipos?
  (amb-tipos-vacio)
  (amb-tipos-extendido (ids list?) (tipos list?) (cadenas list?) (amb ambiente-tipos?)))

(define posicion-tipo
  (lambda (id ids)
    (letrec ((buscar (lambda (resto n)
                       (cond ((null? resto) #f)
                             ((eqv? id (car resto)) n)
                             (else (buscar (cdr resto) (+ n 1)))))))
      (buscar ids 0))))

(define extender-amb-tipos
  (lambda (ids tipos amb)
    (if (= (length ids) (length tipos))
        (amb-tipos-extendido ids tipos (map (lambda (id) #f) ids) amb)
        (eopl:error 'extender-amb-tipos
                    "La cantidad de identificadores y tipos no coincide"))))

(define buscar-tipo
  (lambda (amb id)
    (cases ambiente-tipos amb
      (amb-tipos-vacio ()
        (eopl:error 'buscar-tipo "Identificador sin tipo: ~s" id))
      (amb-tipos-extendido (ids tipos cadenas anterior)
        (let ((p (posicion-tipo id ids)))
          (if p (list-ref tipos p) (buscar-tipo anterior id)))))))

;; =========================================================
;; Operaciones sobre tipos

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

(define tipos->texto
  (lambda (tipos)
    (cond ((null? tipos) "")
          ((null? (cdr tipos)) (tipo->texto (car tipos)))
          (else (string-append (tipo->texto (car tipos)) ", "
                               (tipos->texto (cdr tipos)))))))

(define lista-tipos-iguales?
  (lambda (unos otros)
    (cond ((and (null? unos) (null? otros)) #t)
          ((or (null? unos) (null? otros)) #f)
          ((tipo-igual? (car unos) (car otros))
           (lista-tipos-iguales? (cdr unos) (cdr otros)))
          (else #f))))

(define tipo-igual?
  (lambda (uno otro)
    (cond ((or (tipo-aborto? uno) (tipo-aborto? otro)) #t)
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

(define tipo-numerico?
  (lambda (t)
    (if (tipo-aborto? t) #t
        (cases tipo t (int-tipo () #t) (float-tipo () #t) (else #f)))))

(define exigir-tipo
  (lambda (encontrado esperado quien)
    (if (tipo-igual? encontrado esperado) esperado
        (eopl:error quien "Se esperaba tipo ~a y se encontro ~a"
                    (tipo->texto esperado) (tipo->texto encontrado)))))

(define unificar-tipos
  (lambda (uno otro quien)
    (cond ((tipo-aborto? uno) otro)
          ((tipo-aborto? otro) uno)
          ((tipo-igual? uno otro) uno)
          (else (eopl:error quien "Se esperaba tipo ~a y se encontro ~a"
                            (tipo->texto uno) (tipo->texto otro))))))

(define sin-duplicados?
  (lambda (elementos)
    (cond ((null? elementos) #t)
          ((posicion-tipo (car elementos) (cdr elementos)) #f)
          (else (sin-duplicados? (cdr elementos))))))

;; =========================================================
;; Declaraciones de registros

(define buscar-registro
  (lambda (registros nombre quien)
    (cond ((null? registros)
           (eopl:error quien "El tipo de registro ~s no esta declarado" nombre))
          (else
           (cases decl-registro (car registros)
             (decl-reg (nombre-declarado campos tipos)
               (if (eqv? nombre nombre-declarado) (car registros)
                   (buscar-registro (cdr registros) nombre quien))))))))

(define campos-y-tipos
  (lambda (registro)
    (cases decl-registro registro
      (decl-reg (nombre campos tipos) (cons campos tipos)))))

(define tipo-campo
  (lambda (registro campo quien)
    (let* ((datos (campos-y-tipos registro))
           (p (posicion-tipo campo (car datos))))
      (if p (list-ref (cdr datos) p)
          (eopl:error quien "El campo ~s no existe en el registro" campo)))))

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

(define validar-tipos-declarados!
  (lambda (tipos registros)
    (if (null? tipos) #t
        (begin (validar-tipo-declarado! (car tipos) registros)
               (validar-tipos-declarados! (cdr tipos) registros)))))

(define validar-declaraciones!
  (lambda (registros)
    (let ((nombres (map (lambda (registro)
                          (cases decl-registro registro
                            (decl-reg (nombre campos tipos) nombre)))
                        registros)))
      (if (sin-duplicados? nombres)
          (validar-campos-registros! registros registros)
          (eopl:error 'chequear-programa "Hay registros declarados mas de una vez")))))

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

;; =========================================================
;; Chequeo de expresiones

(define tipos-de-expresiones
  (lambda (exps amb registros)
    (if (null? exps) '()
        (cons (tipo-de-expresion (car exps) amb registros)
              (tipos-de-expresiones (cdr exps) amb registros)))))

(define hay-aborto?
  (lambda (tipos)
    (cond ((null? tipos) #f) ((tipo-aborto? (car tipos)) #t)
          (else (hay-aborto? (cdr tipos))))))

(define exigir-aridad
  (lambda (nombre args cantidad)
    (if (= (length args) cantidad) #t
        (eopl:error nombre "Se esperaban ~s argumentos y llegaron ~s"
                    cantidad (length args)))))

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
            ((tipo-igual? uno otro) uno)
            (else (eopl:error nombre
                              "Los operandos numericos deben tener el mismo tipo: ~a y ~a"
                              (tipo->texto uno) (tipo->texto otro)))))))

;; Solo se conserva texto conocido estaticamente. Una ligadura nueva
;; oculta la anterior incluso si su contenido no es conocido.
(define buscar-cadena
  (lambda (amb id)
    (cases ambiente-tipos amb
      (amb-tipos-vacio () #f)
      (amb-tipos-extendido (ids tipos cadenas anterior)
        (let ((p (posicion-tipo id ids)))
          (if p (list-ref cadenas p) (buscar-cadena anterior id)))))))

(define cadena-estatica
  (lambda (exp amb)
    (cases expresion exp
      (cadena-exp (s) (texto-de-cadena s))
      (var-exp (id) (buscar-cadena amb id))
      (prim-exp (op args)
        (cases primitiva op
          (concat-prim ()
            (let ((a (cadena-estatica (car args) amb))
                  (b (cadena-estatica (cadr args) amb)))
              (and a b (string-append a b))))
          (else #f)))
      (else #f))))

(define tipo-conversion
  (lambda (exp amb)
    (let* ((texto (cadena-estatica exp amb))
           (n (and texto (string->number texto))))
      (cond
        ((not texto)
         (eopl:error 'to-number
                     "Se esperaba una cadena numerica conocida y se encontro string de contenido indeterminado"))
        ((not (real? n))
         (eopl:error 'to-number "Se esperaba int o float y se encontro ~s" texto))
        ((and (integer? n) (exact? n)) (int-tipo))
        (else (float-tipo))))))

(define tipo-de-primitiva
  (lambda (prim args expresiones amb)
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
                                 (if (tipo-aborto? (car args)) tipo-aborto
                                     (tipo-conversion (car expresiones) amb))))
      (print-prim () (begin (exigir-aridad 'print args 1) (unit-tipo))))))

(define tipo-de-secuencia
  (lambda (exps amb registros)
    (let ((primero (tipo-de-expresion (car exps) amb registros)))
      (if (null? (cdr exps)) primero
          (let ((resto (tipo-de-secuencia (cdr exps) amb registros)))
            (if (tipo-aborto? primero) tipo-aborto resto))))))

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

(define verificar-argumentos!
  (lambda (args parametros)
    (if (null? args) #t
        (begin (exigir-tipo (car args) (car parametros) 'apply)
               (verificar-argumentos! (cdr args) (cdr parametros))))))

(define tipos-procedimientos
  (lambda (tipos-lista retornos registros)
    (if (null? tipos-lista) '()
        (begin (validar-tipos-declarados! (car tipos-lista) registros)
               (validar-tipo-declarado! (car retornos) registros)
               (cons (proc-tipo (car tipos-lista) (car retornos))
                     (tipos-procedimientos (cdr tipos-lista) (cdr retornos)
                                           registros))))))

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

(define tipo-de-letrec
  (lambda (retornos nombres ids-lista tipos-lista cuerpos cuerpo amb registros)
    (if (null? nombres)
        (eopl:error 'letrec "letrec requiere al menos una funcion")
        (let ((amb-rec (extender-amb-tipos
                        nombres (tipos-procedimientos tipos-lista retornos registros) amb)))
          (begin (verificar-cuerpos-rec! cuerpos ids-lista tipos-lista retornos
                                         amb-rec registros)
                 (tipo-de-expresion cuerpo amb-rec registros))))))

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

(define tipo-de-expresion
  (lambda (exp amb registros)
    (cases expresion exp
      (lit-exp (n) (int-tipo)) (flot-exp (n) (float-tipo))
      (cadena-exp (c) (string-tipo)) (car-exp (c) (char-tipo))
      (true-exp () (bool-tipo)) (false-exp () (bool-tipo))
      (unit-exp () (unit-tipo)) (var-exp (id) (buscar-tipo amb id))
      (let-exp (ids exps cuerpo)
        (let ((tipos (tipos-de-expresiones exps amb registros)))
          ;; Todas las ligaduras de let se analizan en el ambiente exterior.
          (let* ((cadenas (map (lambda (e) (cadena-estatica e amb)) exps))
                 (local (amb-tipos-extendido ids tipos cadenas amb))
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
               (resultado (tipo-de-primitiva prim tipos args amb)))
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

;; =========================================================
;; Interfaz del chequeador

(define tipo-del-arbol
  (lambda (pgm)
    (cases programa pgm
      (un-programa (declaraciones cuerpo)
        (begin (validar-declaraciones! declaraciones)
               (tipo-de-expresion cuerpo (amb-tipos-vacio) declaraciones))))))

(define chequear-programa
  (lambda (pgm) (begin (tipo-del-arbol pgm) pgm)))

(define tipo-del-programa
  (lambda (entrada)
    (let ((pgm (if (string? entrada) (scan&parse entrada) entrada)))
      (tipo->texto (tipo-del-arbol pgm)))))

(provide (all-defined-out))
