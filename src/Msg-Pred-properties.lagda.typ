#import "common.typ": *

#show: init-color-my-agda


= Message Predicate Properties <msg-pred-prop>

/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan
open import MLTT.List
open import UF.Subsingletons

open import PredP
open Pred
open Pred₂
open ΣPred
open import Lists
```
*/

#box-code()[
```agda
module Msg-Pred-properties (Data : 𝓤 ̇) (Secret : 𝓤 ̇) where
```
]

/*
```agda
open import Msg Data Secret
open import Msg-Pred Data Secret
```
*/

#box-code()[
```agda
sym-is-||ₚ-closed : (s e : Σ (Msg-Pred-is-Sym 𝓥))
             → Msg-Pred-is-Sym 𝓥 (< s > ||ₚ < e >)
sym-is-||ₚ-closed  =
   (λ a b ascrs scrs msg eq@(eq1 , eq2) →
       (λ { (inl v) → inl (a .pr₂ scrs ascrs msg (eq2 , eq1) .pr₂ v)
          ; (inr v) → inr (b .pr₂ ascrs scrs msg eq .pr₁ v)})
     ,  λ { (inl v) → inl (a .pr₂ scrs ascrs msg (eq2 , eq1) .pr₁ v)
          ; (inr v) → inr (b .pr₂ ascrs scrs msg eq .pr₂ v)})


sym-is-&&ₚ-closed : (s e : Σ (Msg-Pred-is-Sym 𝓥))
                    → Msg-Pred-is-Sym 𝓥 (< s > &&ₚ < e >)
sym-is-&&ₚ-closed =
   (λ a b → λ ascrs scrs x eq → (λ (z , y) →
       (a .pr₂ scrs ascrs x ((eq .pr₂) , (eq .pr₁)) .pr₂ z)
     , (b .pr₂ scrs ascrs x ((eq .pr₂) , (eq .pr₁)) .pr₂ y))
     , λ (z , y) →   (a .pr₂ ascrs scrs x eq .pr₂ z)
                   , (b .pr₂ ascrs scrs x eq .pr₂ y))


module MType₂ {𝓥} = ΣPred₂ {C = Msg-Pred-is-Sym 𝓥} sym-is-||ₚ-closed sym-is-&&ₚ-closed
open MType₂ public renaming (_||_ to _∨_ ; _&&_ to _∧_)
```
]
