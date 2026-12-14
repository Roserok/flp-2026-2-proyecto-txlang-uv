#lang eopl
;Autores: Oliver De Jesus Arboleda Baez 2459684, Maria Fernanda Betancourt Montoya 2459510, Kevin Andres Rosero Romo 2459554

;; ==========================================================
;; Fachada del interprete TxLang-UV

(require "src/sintaxis.rkt"
         "src/unparse.rkt"
         "src/ambiente.rkt"
         "src/almacen.rkt"
         "src/valores.rkt"
         "src/tipos.rkt"
         "src/interprete.rkt"
         "src/interfaz.rkt")

(provide
 (all-from-out "src/sintaxis.rkt")
 (all-from-out "src/unparse.rkt")
 (all-from-out "src/ambiente.rkt")
 (all-from-out "src/almacen.rkt")
 (all-from-out "src/valores.rkt")
 (all-from-out "src/tipos.rkt")
 (all-from-out "src/interprete.rkt")
 (all-from-out "src/interfaz.rkt"))
