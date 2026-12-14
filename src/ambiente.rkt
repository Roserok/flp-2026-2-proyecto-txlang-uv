#lang eopl
;Autores: Oliver De Jesus Arboleda Baez 2459684, Maria Fernanda Betancourt Montoya 2459510, Kevin Andres Rosero Romo 2459554

(require "valores.rkt")

;; ==========================================================
;; 1. TAD Ambiente

(define-datatype ambiente ambiente?
  (amb-vacio)

  (amb-extendido
   (ids list?)
   (vals list?)
   (amb ambiente?))

  (amb-rec
   (nombres list?)
   (ids-lista list?)
   (cuerpos list?)
   (amb ambiente?)))

;; ==========================================================
;; 2. Constructor de ambientes

(define extender-amb
  (lambda (ids vals amb)
    (if (= (length ids) (length vals))
        (amb-extendido ids vals amb)
        (eopl:error 'extender-amb
                    "la cantidad de identificadores y valores no coincide"))))

(define extender-amb-rec
  (lambda (nombres ids-lista cuerpos amb)
    (if (and (= (length nombres) (length ids-lista))
             (= (length nombres) (length cuerpos)))
        (amb-rec nombres ids-lista cuerpos amb)
        (eopl:error 'extender-amb-rec
                    "las listas de funciones recursivas no coinciden"))))

;; ==========================================================
;; 3. Busqueda de identificadores

;; Posicion de un identificador en una lista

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

;; ==========================================================
;; 4. Buscar en el ambiente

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

;; ==========================================================
;; 5. Exportacion del modulo

(provide (all-defined-out))
