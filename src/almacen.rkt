#lang eopl
;Autores: Oliver De Jesus Arboleda Baez 2459684, Maria Fernanda Betancourt Montoya 2459510, Kevin Andres Rosero Romo 2459554

;; =========================================================
;; MODULO: ALMACEN


;; Almacen inicial.

(define almacen
  (make-vector 10 #f))


;; Siguiente posicion disponible.

(define siguiente-posicion 0)


;; =========================================================
;; INICIALIZAR ALMACEN

(define inicializar-almacen!
  (lambda ()
    (set! almacen (make-vector 10 #f))
    (set! siguiente-posicion 0)
    (set! pila-transacciones '())))


;; =========================================================
;; AUMENTAR CAPACIDAD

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

(define-datatype transaccion transaccion?
  (una-transaccion
   (limite integer?)
   (bitacora list?)))

(define pila-transacciones '())


;; Transaccion abierta.

(define en-transaccion?
  (lambda ()
    (not (null? pila-transacciones))))


;; Profundidad de anidamiento.

(define profundidad-transacciones
  (lambda ()
    (length pila-transacciones)))


;; Busqueda en la bitacora.

(define posicion-registrada?
  (lambda (posicion bitacora)
    (cond
      ((null? bitacora) #f)
      ((= (car (car bitacora)) posicion) #t)
      (else (posicion-registrada? posicion (cdr bitacora))))))


;; =========================================================
;; REGISTRAR ESCRITURA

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

(define abrir-transaccion!
  (lambda ()
    (set! pila-transacciones
          (cons (una-transaccion siguiente-posicion '())
                pila-transacciones))))


;; Salida de la transaccion de la cima.

(define sacar-transaccion!
  (lambda (quien)
    (if (en-transaccion?)
        (let ((cima (car pila-transacciones)))
          (set! pila-transacciones (cdr pila-transacciones))
          cima)
        (eopl:error quien "No hay ninguna transaccion abierta"))))


;; =========================================================
;; CONFIRMAR TRANSACCION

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


;; Herencia de la bitacora hija al padre.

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
