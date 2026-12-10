#lang eopl
;Autores: Oliver De Jesus Arboleda Baez 2459684, Maria Fernanda Betancourt Montoya 2459510, Kevin Andres Rosero Romo 2459554

;; =========================================================
;; MODULO: ALMACEN
;; Administra la memoria del interprete TxLang-UV.


;; Almacen inicial.
;; Cada posicion del vector representa una ubicacion de memoria.

(define almacen
  (make-vector 10 #f))


;; Indica la siguiente posicion disponible.

(define siguiente-posicion 0)


;; =========================================================
;; INICIALIZAR ALMACEN
;; Reinicia la memoria para ejecutar un nuevo programa.

(define inicializar-almacen!
  (lambda ()
    (set! almacen (make-vector 10 #f))
    (set! siguiente-posicion 0)
    (set! pila-transacciones '())))


;; =========================================================
;; AUMENTAR CAPACIDAD
;; Duplica el espacio disponible cuando se llena el vector.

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


;; =========================================================
;; CREAR REFERENCIA
;; Guarda un valor y devuelve su posicion en memoria.

(define nuevo-ref
  (lambda (valor)
    (if (= siguiente-posicion (vector-length almacen))
        (aumentar-capacidad!)
        #t)

    (let ((posicion siguiente-posicion))
      (vector-set! almacen posicion valor)
      (set! siguiente-posicion (+ siguiente-posicion 1))
      posicion)))


;; =========================================================
;; CONSULTAR REFERENCIA
;; Devuelve el valor guardado en una posicion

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


;; =========================================================
;; MODIFICAR REFERENCIA
;; Reemplaza el valor guardado en una posicion.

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


;; =========================================================
;; CONSULTAR CANTIDAD DE POSICIONES UTILIZADAS

(define cantidad-referencias
  (lambda ()
    siguiente-posicion))


;; =========================================================
;; PILA DE TRANSACCIONES
;;
;; Cada bloque atomic abre una transaccion. Una transaccion
;; guarda dos cosas:
;;   - limite: el valor de siguiente-posicion al abrirla. Las
;;     celdas con posicion >= limite se crearon dentro de ella.
;;   - bitacora: lista de pares (posicion . valor-anterior) de
;;     las celdas que ya existian y que la transaccion modifico.
;;     Solo se guarda la primera escritura de cada celda, que es
;;     la que tiene el valor de entrada. La lista se arma con
;;     cons, asi que la escritura mas reciente queda adelante.
;;
;; La transaccion mas interna esta en la cima de la pila.

(define-datatype transaccion transaccion?
  (una-transaccion
   (limite integer?)
   (bitacora list?)))

(define pila-transacciones '())


;; Indica si hay alguna transaccion abierta.

(define en-transaccion?
  (lambda ()
    (not (null? pila-transacciones))))


;; Cantidad de transacciones abiertas (profundidad de anidamiento).

(define profundidad-transacciones
  (lambda ()
    (length pila-transacciones)))


;; Busca una posicion en una bitacora.

(define posicion-registrada?
  (lambda (posicion bitacora)
    (cond
      ((null? bitacora) #f)
      ((= (car (car bitacora)) posicion) #t)
      (else (posicion-registrada? posicion (cdr bitacora))))))


;; =========================================================
;; REGISTRAR ESCRITURA
;; Se llama antes de escribir en una celda. Si hay una
;; transaccion abierta, la celda existia antes de abrirla y
;; aun no estaba en su bitacora, guarda su valor actual.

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


;; =========================================================
;; ABRIR TRANSACCION
;; Apila una transaccion nueva con la bitacora vacia.

(define abrir-transaccion!
  (lambda ()
    (set! pila-transacciones
          (cons (una-transaccion siguiente-posicion '())
                pila-transacciones))))


;; Saca la transaccion de la cima y la devuelve.

(define sacar-transaccion!
  (lambda (quien)
    (if (en-transaccion?)
        (let ((cima (car pila-transacciones)))
          (set! pila-transacciones (cdr pila-transacciones))
          cima)
        (eopl:error quien "No hay ninguna transaccion abierta"))))


;; =========================================================
;; CONFIRMAR TRANSACCION
;; Las escrituras quedan. Si hay una transaccion padre, ella
;; hereda las entradas de la bitacora de la hija que el padre
;; necesitaria para revertir: celdas que ya existian al abrir
;; el padre y que el padre aun no tenia registradas. Asi, si
;; despues el padre aborta, tambien deshace lo que la hija
;; confirmo.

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


;; Agrega a la bitacora del padre las entradas de la hija que
;; le sirven. Las entradas llegan de la mas antigua a la mas
;; reciente, para que en el padre queden en orden de escritura.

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


;; =========================================================
;; REVERTIR TRANSACCION
;; 1. Devuelve cada celda modificada a su valor de entrada,
;;    de la escritura mas reciente a la mas antigua.
;; 2. Descarta las celdas creadas dentro de la transaccion:
;;    siguiente-posicion vuelve al limite, de modo que
;;    obtener-ref y actualizar-ref! las rechazan.
;; Al terminar, el almacen es identico al que habia al abrirla.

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


(provide (all-defined-out))
